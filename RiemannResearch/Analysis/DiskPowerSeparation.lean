/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DiskPowerBlocks
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Separating two finite power sums on a short block

Source: The Critical Line, local Fourier coefficients of the prime measure.
One trace comes from retained zeros and the other from discarded Fourier
modes. Only cross distances enter the estimate. The separation allowed
at a step can depend on how many discarded modes are still present.
-/

noncomputable section
namespace RiemannResearch.Analysis.DiskPowerDetection

variable {ι κ : Type*}

/-- A first difference with an arbitrary complex multiplier. -/
theorem trace_filter (S : Finset ι) (z c : ι → ℂ) (a : ℂ) (j : ℕ) :
    traceAt S z c (j+1) - a * traceAt S z c j =
      traceAt S z (fun i => c i * (z i - a)) j := by
  simp only [traceAt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Recover the first trace without using any within-family separation.
The two recursive bounds pay once for removing a root in either family. -/
theorem separate_traces (S : Finset ι) (U : Finset κ)
    (z c : ι → ℂ) (w d : κ → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1)
    (sep : ℕ → ℝ) (C : ℕ → ℕ → ℝ)
    (hs : ∀ r, 0 < sep (r+1)) (hc : ∀ n r, 1 ≤ C n r)
    (hcost : ∀ n r, 2 * (C n (r+1) + C (n+1) r) ≤ sep (r+1) * C (n+1) (r+1))
    (hd : ∀ i ∈ S, ∀ V : Finset κ, V ⊆ U → V.Nonempty →
      ∃ j ∈ V, sep V.card ≤ ‖w j - z i‖)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ k < S.card + U.card, ‖traceAt S z c k + traceAt U w d k‖ ≤ B) :
    ‖traceAt S z c 0‖ ≤ C S.card U.card * B := by
  classical
  suffices aux : ∀ N : ℕ, S.card + U.card ≤ N →
      ‖traceAt S z c 0‖ ≤ C S.card U.card * B from aux _ le_rfl
  intro N
  induction N generalizing S U c d B with
  | zero =>
    intro hn
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hS]
    simpa [traceAt] using mul_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans
      (hc 0 U.card)) hb
  | succ N ih =>
    intro hn
    have hcb : B ≤ C S.card U.card * B := le_mul_of_one_le_left hb (hc _ _)
    obtain hS | ⟨i, hi⟩ := S.eq_empty_or_nonempty
    · rw [hS] at hcb ⊢
      simpa [traceAt] using hb.trans hcb
    obtain hU | hU := U.eq_empty_or_nonempty
    · have h0 := h 0 (by have := Finset.card_pos.mpr ⟨i,hi⟩; omega)
      rw [hU] at h0
      exact (show ‖traceAt S z c 0‖ ≤ B by simpa [traceAt] using h0).trans hcb
    obtain ⟨j,hj,hij⟩ := hd i hi U (Finset.Subset.refl _) hU
    let A := S.erase i
    let D := U.erase j
    have eS : insert i A = S := Finset.insert_erase hi
    have eU : insert j D = U := Finset.insert_erase hj
    have ni : i ∉ A := Finset.notMem_erase _ _
    have nj : j ∉ D := Finset.notMem_erase _ _
    have ca : S.card = A.card + 1 := by
      calc S.card = (insert i A).card := congrArg Finset.card eS.symm
           _ = _ := Finset.card_insert_of_notMem ni
    have cd : U.card = D.card + 1 := by
      calc U.card = (insert j D).card := congrArg Finset.card eU.symm
           _ = _ := Finset.card_insert_of_notMem nj
    let f := traceAt S z c
    let g := traceAt U w d
    have step (a : ℂ) (ha : ‖a‖ ≤ 1) (k : ℕ) (hk : k+1 < S.card + U.card) :
        ‖(f (k+1) - a*f k) + (g (k+1) - a*g k)‖ ≤ 2*B := by
      rw [show (f (k+1) - a*f k) + (g (k+1) - a*g k) =
        (f (k+1) + g (k+1)) - a*(f k + g k) by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, two_mul]
      exact add_le_add (h _ hk) ((mul_le_of_le_one_left (norm_nonneg _) ha).trans
        (h k (by omega)))
    have fi (k : ℕ) : f (k+1) - z i*f k =
        traceAt A z (fun t => c t * (z t - z i)) k := by
      have t := trace_step ni z c k
      rw [eS] at t
      exact t
    have gj (k : ℕ) : g (k+1) - w j*g k =
        traceAt D w (fun t => d t * (w t - w j)) k := by
      have t := trace_step nj w d k
      rw [eU] at t
      exact t
    have h2 : 0 ≤ 2*B := by linarith
    have b₁ : ‖f 1 - z i*f 0‖ ≤ C A.card U.card * (2*B) := by
      rw [fi 0]
      apply ih (S := A) (U := U) (c := fun t => c t * (z t - z i)) (d := fun t => d t * (w t - z i))
        (fun t ht => hd t (Finset.mem_of_mem_erase ht)) h2
      · intro k hk
        rw [← fi, ← trace_filter]
        exact step _ (hz i) k (by omega)
      · omega
    have b₂ : ‖f 1 - w j*f 0‖ ≤ C S.card D.card * (2*B) := by
      change ‖traceAt S z c (0+1) - w j * traceAt S z c 0‖ ≤ _
      rw [trace_filter]
      apply ih (S := S) (U := D) (c := fun t => c t * (z t - w j)) (d := fun t => d t * (w t - w j))
        (fun t ht V hv => hd t ht V (hv.trans (Finset.erase_subset _ _))) h2
      · intro k hk
        rw [← trace_filter, ← gj]
        exact step _ (hw j) k (by omega)
      · omega
    rw [cd] at hij
    apply le_of_mul_le_mul_left _ (hs D.card)
    calc
      _ ≤ ‖w j - z i‖ * ‖f 0‖ := mul_le_mul_of_nonneg_right hij (norm_nonneg _)
      _ = ‖(f 1 - z i*f 0) - (f 1 - w j*f 0)‖ := by rw [← norm_mul]; congr 1; ring
      _ ≤ C A.card U.card * (2*B) + C S.card D.card * (2*B) :=
        (norm_sub_le _ _).trans (add_le_add b₁ b₂)
      _ ≤ _ := by
        rw [ca, cd]
        linarith only [mul_le_mul_of_nonneg_right (hcost A.card D.card) hb]

end RiemannResearch.Analysis.DiskPowerDetection
