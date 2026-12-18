/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.Analysis.FactorialPrimeMomentTail
import RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
import RiemannResearch.Analysis.PurePrimeFactorialHeads
import RiemannResearch.Analysis.PrimeMomentBlocks

/-!
# The empty test disk, signed deficit and the adapted cutoff

For The Critical Line, https://critical-line-kpz.dreamymeter1.chatgpt.site/deficit.html#stride.
These estimates use the repository’s multiplicity conventions for the signed expansion.
-/

noncomputable section
open RiemannResearch.Analysis.PrimeMomentBlocks
open RiemannResearch.Analysis.FactorialPrimeMomentTail
open RiemannResearch.Analysis.PurePrimeFactorialHeads
open RiemannResearch.Analysis.ScaledFactorialPrimeCutoff
open RiemannResearch.RH.Burnol.PrimeMomentCapacity

namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

theorem airy_radius_bounds {s : ℕ} (hs : 3 ≤ s) :
    0 < testRadius s ∧ testRadius s < (s : ℝ) - 1 / 2 := by
  have h : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have hp : 0 < (s : ℝ) ^ 2 - s := by nlinarith
  exact ⟨Real.sqrt_pos.mpr hp, (Real.sqrt_lt hp.le (by linarith)).mpr (by nlinarith)⟩

/-- The closed test disk misses every nontrivial zero under RH. -/
theorem airy_poles_empty (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) :
    poles s (testRadius s) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hz', hd⟩ := (mem_poles _ _ _).mp hz
  have hc := Zeta23.RH_implies_on_line hRH hz'
  rw [dist_eq_norm] at hd
  have hlo := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).1
  rw [Complex.sub_re, Complex.natCast_re] at hlo
  linarith only [hc, hlo, (airy_radius_bounds hs).2]

/-- The signed expansion leaves just the regular part at the test radius. -/
theorem airy_deficit_eq_error (hRH : RiemannHypothesis) {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    deficit s (testRadius s) k = error s (testRadius s) k := by
  rw [deficit_identity hs, airy_poles_empty hRH hs, Finset.sum_empty, add_zero]

/-- The tail beyond the adapted cutoff costs at most R/(s−2), including
all prime powers. This bound is independent of the order and of RH. -/
theorem airy_tail_bound {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    |headCoefficient s k (ratioCutoff s k) - fullCoefficient s k| *
      testRadius s ^ (k+1) ≤ testRadius s / ((s:ℝ)-2) := by
  obtain ⟨hR, hlt⟩ := airy_radius_bounds hs
  have hs' : 3 ≤ (s:ℝ) := by exact_mod_cast hs
  have hp : 0 < (s:ℝ) := by linarith
  have hd : 0 < (s:ℝ)-2 := by linarith
  have h := ratioCutoff_error hs k
  rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat] at h
  rw [pow_succ, ← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h (pow_le_pow_left₀ hR.le (by linarith : testRadius s ≤ (s:ℝ)) k)
      (pow_nonneg hR.le _) (by positivity)) hR.le)
  exact le_of_eq (by field_simp)

/-- Separate the two corrections to the full Taylor coefficient. The first
is a finite, nonnegative higher-power sum and the second is the cutoff tail. -/
theorem airy_deficit_bound {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    |deficit s (testRadius s) k| ≤
      |fullCoefficient s k| * testRadius s ^ (k+1) +
      |pureCoefficient s k (ratioCutoff s k) - headCoefficient s k (ratioCutoff s k)| *
        testRadius s ^ (k+1) + testRadius s / ((s:ℝ)-2) := by
  have hR := (airy_radius_bounds hs).1
  let P := pureCoefficient s k (ratioCutoff s k)
  let H := headCoefficient s k (ratioCutoff s k)
  let F := fullCoefficient s k
  have h : |P| ≤ |F| + |P-H| + |H-F| := by
    calc
      _ = |F + (P-H) + (H-F)| := by ring_nf
      _ ≤ |F + (P-H)| + |H-F| := abs_add_le _ _
      _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
  rw [deficit, abs_mul, abs_of_pos (pow_pos hR _)]
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hR.le (k+1))).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add le_rfl (airy_tail_bound hs k)

/-- The prime-power and tail estimates can also be made uniform in k. -/
theorem airy_deficit_summable_bound {s : ℕ} (hs : 3 ≤ s) (k : ℕ) :
    |deficit s (testRadius s) k| ≤
      |fullCoefficient s k| * testRadius s ^ (k+1) +
      (∑' n : ℕ, nonprimeWeight ((s:ℝ)-testRadius s) n) * testRadius s +
        testRadius s / ((s:ℝ)-2) := by
  obtain ⟨hR, hlt⟩ := airy_radius_bounds hs
  refine (airy_deficit_bound hs k).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (head_difference_bound hR.le s k (ratioCutoff s k) hlt) hR.le

end RiemannResearch.RH.Burnol.PrimeAiryGrid
