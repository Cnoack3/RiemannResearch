/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunWeightedHalf
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Interval decomposition of the positive drop

Source: user-provided superlevel-set argument. Remove the minimum on
the whole interval, split the residual at a zero and recurse. This groups
together the heights for which a superlevel component persists.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

namespace JumpWindow

structure Slice where
  first : ℕ
  size : ℕ
  pos : 0 < size
  height : ℝ
  nn : 0 ≤ height

namespace Slice

def weight (I : Slice) := I.height * (I.size : ℝ)

def mean (I : Slice) (f : ℕ → ℝ) :=
  (∑ i ∈ Finset.range I.size, f (I.first+i)) / I.size

def cost (I : Slice) : ℝ := 1 / (I.size : ℝ)

theorem weight_nonneg (I : Slice) : 0 ≤ I.weight := mul_nonneg I.nn (Nat.cast_nonneg _)

theorem weight_mean (I : Slice) (f : ℕ → ℝ) :
    I.weight * I.mean f = I.height * ∑ i ∈ Finset.range I.size, f (I.first+i) := by
  have hp := I.pos
  unfold weight mean
  field_simp

theorem weight_cost (I : Slice) : I.weight * I.cost = I.height := by
  have hp := I.pos
  unfold weight cost
  field_simp

end Slice

private def drops (w : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, max (w i - w (i+1)) 0

private def total (a n : ℕ) (w f : ℕ → ℝ) :=
  ∑ i ∈ Finset.range n, w i * f (a+i)

private theorem split_zero (a t m : ℕ) (w f : ℕ → ℝ)
    (hz : w t = 0) (hn : 0 ≤ w (t + 1)) :
    drops w (t+1+m) = drops w t + drops (fun i => w (t+1+i)) m ∧
    total a (t+1+m) w f = total a t w f + total (a+(t+1)) m (fun i => w (t+1+i)) f := by
  have h : max (w t - w (t+1)) 0 = 0 := max_eq_right (by linarith)
  constructor
  · unfold drops
    rw [Finset.sum_range_add,Finset.sum_range_succ,h,add_zero]
    simp only [Nat.add_assoc]
  · unfold total
    rw [Finset.sum_range_add,Finset.sum_range_succ,hz,zero_mul,add_zero]
    simp only [Nat.add_assoc]

private theorem peel (n : ℕ) (w : ℕ → ℝ) (he : w n = 0)
    (hw : ∀ i, 0 ≤ w i) (a : ℕ) :
    ∃ L : List Slice, drops w n = (L.map Slice.height).sum ∧
      ∀ f, total a n w f = (L.map fun I => I.height *
        ∑ i ∈ Finset.range I.size, f (I.first+i)).sum := by
  induction n using Nat.strong_induction_on generalizing w a with
  | h n ih =>
    cases n with
    | zero => exact ⟨[],by simp [drops],by simp [total]⟩
    | succ n =>
      obtain ⟨t,ht,hmin⟩ := (Finset.range (n+1)).exists_min_image w
        ⟨0,Finset.mem_range.mpr (by omega)⟩
      have ht' := Finset.mem_range.mp ht
      let v := fun i => if i < n+1 then w i - w t else 0
      have hv : ∀ i, 0 ≤ v i := by
        intro i
        unfold v
        split
        · exact sub_nonneg.mpr (hmin i (Finset.mem_range.mpr ‹_›))
        · exact le_rfl
      have hz : v t = 0 := by simp [v]
      let m := n-t
      have hlen : t+1+m = n+1 := by unfold m; omega
      obtain ⟨L,hL,eL⟩ := ih t ht' v hz hv a
      obtain ⟨R,hR,eR⟩ := ih m (by omega) (fun i => v (t+1+i))
        (by simp [hlen,v]) (fun i => hv _) (a+(t+1))
      let I : Slice := ⟨a,n+1,by omega,w t,hw t⟩
      have hd : drops w (n+1) = w t + drops v (n+1) := by
        have hd' : drops w n = drops v n := by
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          simp [v,hi',hi'.le]
        have hw' := hmin n (Finset.mem_range.mpr (by omega))
        unfold drops at *
        rw [Finset.sum_range_succ,Finset.sum_range_succ,hd',he,sub_zero,
          max_eq_left (hw n),show v (n+1) = 0 by simp [v],sub_zero,max_eq_left (hv n)]
        rw [show v n = w n - w t by simp [v]]
        ring
      refine ⟨I :: (L ++ R),?_,?_⟩
      · have hs := (split_zero a t m v w hz (hv _)).1
        rw [hlen] at hs
        rw [hd,hs,hL,hR]
        simp [I]
      · intro f
        have hs := (split_zero a t m v f hz (hv _)).2
        rw [hlen] at hs
        have htotal : total a (n+1) w f =
            w t * (∑ i ∈ Finset.range (n+1), f (a+i)) + total a (n+1) v f := by
          unfold total
          rw [Finset.mul_sum,← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          rw [show v i = w i - w t from if_pos (Finset.mem_range.mp hi)]
          ring
        rw [htotal,hs,eL,eR]
        simp [I]

/-- The same list represents the loss and all tests simultaneously. -/
theorem interval_decomposition (W : JumpWindow) :
    ∃ L : List Slice, (L.map Slice.weight).sum = 1 ∧
      (L.map fun I => I.weight * I.cost).sum = W.loss ∧
      ∀ f, (L.map fun I => I.weight * I.mean f).sum = W.avg f := by
  obtain ⟨L,hl,ha⟩ := peel W.len W.w W.edge W.nonneg W.start
  refine ⟨L,?_,?_,?_⟩
  · change (L.map (fun I => I.height * (I.size : ℝ))).sum = 1
    simpa [total, W.mass] using (ha (fun _ => 1)).symm
  · simpa only [Slice.weight_cost] using
      (show (L.map Slice.height).sum = W.loss from hl.symm)
  · intro f
    simpa only [Slice.weight_mean,total,avg] using (ha f).symm

/-- The exact total weight in intervals shorter than H. -/
def shortMass (L : List Slice) (H : ℕ) :=
  (L.map fun I => if I.size < H then I.weight else 0).sum

theorem shortMass_le (L : List Slice) (H : ℕ) :
    shortMass L H ≤ (H:ℝ) * (L.map fun I => I.weight * I.cost).sum := by
  induction L with
  | nil => simp [shortMass]
  | cons I L ih =>
    simp only [shortMass,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    apply add_le_add _ ih
    rw [I.weight_cost]
    split
    · rw [Slice.weight,mul_comm]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) I.nn
    · exact mul_nonneg (Nat.cast_nonneg _) I.nn

end JumpWindow

#print axioms JumpWindow.interval_decomposition
#print axioms JumpWindow.shortMass_le

end RiemannResearch.Analysis.PrimeRuns
