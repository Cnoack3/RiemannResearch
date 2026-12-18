/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunWeightedHalf
import RiemannResearch.Analysis.RunBanachDensity
import RiemannResearch.Analysis.RunWindowLayers
import RiemannResearch.Analysis.RunWindowPairs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The optimal loss coefficient at a given integer block minimum

If p is the minimum n-block mean, a shorter remainder r has at least
max 0 (n*p - (n-r)) hits. Its shortage from r*p is thus at most n*p*(1-p).
Full blocks have no shortage. The two-interval reduction transfers this
bound, and a single initial gap shows equality is possible.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

namespace JumpWindow

variable {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)

include hg in
private theorem shortage {n : ℕ} (hn : 0 < n) (m a : ℕ) :
    minFreq g n * m ≤ (∑ i ∈ Finset.range m, g (a+i)) +
      n * minFreq g n * (1 - minFreq g n) := by
  let p := minFreq g n
  have hp : 0 ≤ p := minFreq_nonneg hg n
  have hu : p ≤ 1 := minFreq_le_one hg n
  have hl (b : ℕ) : p * n ≤ ∑ i ∈ Finset.range n, g (b+i) := by
    have he : p * n = blockMin g n := div_mul_cancel₀ _ (by positivity)
    exact he.trans_le (blockMin_le hg b n)
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih =>
    change p * m ≤ _ + n * p * (1-p)
    by_cases h : m < n
    · have h0 : (0:ℝ) ≤ ∑ i ∈ Finset.range m, g (a+i) :=
        Finset.sum_nonneg fun _ _ => (hg _).1
      by_cases hm : (m:ℝ) ≤ n*(1-p)
      · linarith only [h0,mul_le_mul_of_nonneg_left hm hp]
      have ht := hl a
      conv_rhs at ht => rw [← Nat.add_sub_of_le h.le,Finset.sum_range_add]
      have htail : (∑ i ∈ Finset.range (n-m), g (a+(m+i))) ≤ (n:ℝ) - m := by
        calc
          _ ≤ ∑ _i ∈ Finset.range (n-m), (1:ℝ) := Finset.sum_le_sum fun _ _ => (hg _).2
          _ = _ := by simp [Nat.cast_sub h.le]
      linarith only [ht,htail,mul_le_mul_of_nonneg_right
        (le_of_not_ge hm) (sub_nonneg.mpr hu)]
    · have hstep := ih (m-n) (by omega) (a+n)
      rw [Nat.cast_sub (by omega : n ≤ m)] at hstep
      conv_rhs => lhs; rw [← Nat.add_sub_of_le (by omega : n ≤ m),Finset.sum_range_add]
      simp only [Nat.add_assoc] at hstep ⊢
      linarith only [hl a,hstep]

include hg in
theorem transfer_quadratic (W : JumpWindow) {n : ℕ} (hn : 0 < n) :
    minFreq g n ≤ W.avg g + n * minFreq g n * (1 - minFreq g n) * W.loss := by
  let p := minFreq g n
  let C := n * p * (1-p)
  have hc : 0 ≤ C := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (minFreq_nonneg hg n))
    (sub_nonneg.mpr (minFreq_le_one hg n))
  have hb (I : Slice) : p ≤ I.mean g + C * I.cost := by
    have hp := I.pos
    rw [Slice.mean,Slice.cost,← mul_div_assoc,mul_one,← add_div]
    exact (le_div_iff₀ (by positivity : 0 < (I.size:ℝ))).mpr (shortage hg hn _ _)
  obtain ⟨I,J,t,ht,hu,hl,ha⟩ := two_intervals W g
  change p ≤ W.avg g + C * W.loss
  linarith only [mul_le_mul_of_nonneg_left (hb I) ht,
    mul_le_mul_of_nonneg_left (hb J) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hl hc,ha]

include hg in
theorem transfer_quarter (W : JumpWindow) {n : ℕ} (hn : 0 < n) :
    minFreq g n ≤ W.avg g + (n:ℝ)/4 * W.loss := by
  have hl : 0 ≤ W.loss := Finset.sum_nonneg fun _ _ => le_max_right _ _
  apply (transfer_quadratic hg W hn).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ hl
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (sq_nonneg (minFreq g n - 1/2))]


include hg in
/-- For indicator tests the integer count gives the exact odd-length
correction. The floor is taken in the naturals before casting. -/
theorem transfer_integer (W : JumpWindow) {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : blockMin g n = k) :
    minFreq g n ≤ W.avg g + (((n*n/4 : ℕ) : ℝ) / n) * W.loss := by
  have hp : 0 < (n : ℝ) := by positivity
  have hu : (k:ℝ) ≤ n := by
    have h := minFreq_le_one hg n
    rw [minFreq,hk,div_le_iff₀ hp,one_mul] at h
    exact h
  have hkn : k ≤ n := by exact_mod_cast hu
  have hq : k*(n-k) ≤ n*n/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    have hc : (k:ℝ) * (n-k) * 4 ≤ (n:ℝ)*n := by
      linarith only [sq_nonneg ((n:ℝ)-2*k)]
    rw [← Nat.cast_sub hkn] at hc
    exact_mod_cast hc
  have hl : 0 ≤ W.loss := Finset.sum_nonneg fun _ _ => le_max_right _ _
  apply (transfer_quadratic hg W hn).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ hl
  calc
    _ = ((k*(n-k):ℕ):ℝ) / n := by
      rw [minFreq,hk,Nat.cast_mul,Nat.cast_sub hkn]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hq) hp.le

/-- Every nontrivial integer block minimum r occurs with equality.
The initial gap has length q, with n = q+r. -/
theorem transfer_equality {q : ℕ} (hq : 0 < q) (r : ℕ) :
    ∃ g : ℕ → ℝ, (∀ i, g i = 0 ∨ g i = 1) ∧
      blockMin g (q+r) = r ∧
      minFreq g (q+r) = (uniform 0 q hq).avg g +
        ((q+r:ℕ):ℝ) * minFreq g (q+r) * (1 - minFreq g (q+r)) *
          (uniform 0 q hq).loss := by
  let g (i : ℕ) : ℝ := if i < q then 0 else 1
  have hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1 := by intro i; unfold g; split <;> norm_num
  have h0 : (∑ i ∈ Finset.range q, g (0+i)) = 0 := by
    exact Finset.sum_eq_zero fun i hi => by simp [g,Finset.mem_range.mp hi]
  have hr (a : ℕ) : (∑ i ∈ Finset.range r, g (a+(q+i))) = r := by
    calc
      _ = ∑ _i ∈ Finset.range r, (1:ℝ) := Finset.sum_congr rfl fun i _ => if_neg (by omega)
      _ = _ := by simp
  have he : blockMin g (q+r) = r := by
    apply le_antisymm
    · apply (blockMin_le hg 0 _).trans
      rw [Finset.sum_range_add,h0,hr,zero_add]
    · apply le_ciInf
      intro a
      rw [Finset.sum_range_add,hr]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => (hg _).1)
  refine ⟨g,by intro i; unfold g; split <;> simp,he,?_⟩
  rw [uniform_loss,uniform_avg,h0,minFreq,he,Nat.cast_add]
  field_simp
  ring

end JumpWindow

#print axioms JumpWindow.transfer_quadratic
#print axioms JumpWindow.transfer_quarter
#print axioms JumpWindow.transfer_integer
#print axioms JumpWindow.transfer_equality

end RiemannResearch.Analysis.PrimeRuns
