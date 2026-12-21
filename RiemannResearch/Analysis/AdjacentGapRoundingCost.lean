/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Tactic.Ring

/-! # Signed residuals for two adjacent gaps

Source: the Compact Orbit finite-height reconstruction question. Combine
the signed phase displacements before taking absolute values. Cap the
chord cost by two, and retain the actual initial ordinate in the bound.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate ZeroOrdinate

/-- Cost of the signed phase error, including the exact valid-start range. -/
def gapPairResidualCost (T d e : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (Ncount 0 T - 2),
    min 2 |d * cutoffGap T j + e * cutoffGap T (j+1)|) / (Ncount 0 T : ℝ)

private theorem phase_pair_linear (u v x y : ℝ) :
    phase u x * phase v y = OrdinateLagPhase.phase 1 (u*x + v*y) := by
  unfold phase OrdinateLagPhase.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_pair_chord (u v U V x y : ℝ) :
    ‖phase u x * phase v y - phase U x * phase V y‖ ≤
      min 2 |(u-U)*x + (v-V)*y| := by
  rw [phase_pair_linear, phase_pair_linear]
  apply le_min
  · exact (norm_sub_le _ _).trans (by norm_num)
  · have h := OrdinateLagPhase.phase_norm_sub_le 1 (u*x + v*y) (U*x + V*y)
    rw [abs_one, one_mul, show u*x + v*y - (U*x + V*y) = (u-U)*x + (v-V)*y by ring] at h
    exact h

/-- All base modulations, with cancellations within each pair retained. -/
theorem markedAdjacentGapMean_residual (T h u v U V : ℝ) :
    ‖markedAdjacentGapMean T h u v - markedAdjacentGapMean T h U V‖ ≤
      gapPairResidualCost T (u-U) (v-V) := by
  unfold markedAdjacentGapMean gapPairResidualCost
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [← mul_sub, norm_mul, phase_norm, one_mul]
  exact phase_pair_chord _ _ _ _ _ _

/-- Each of the two telescoping sums only spans the observed ordinates. -/
theorem gapPairResidualCost_le (T d e : ℝ) :
    gapPairResidualCost T d e ≤ (|d| + |e|) *
      ((T - cutoffOrdinate T 0) / (Ncount 0 T : ℝ)) := by
  let J := Ncount 0 T - 2
  have hs (k : ℕ) : (∑ j ∈ Finset.range J, cutoffGap T (j+k)) ≤ T - cutoffOrdinate T 0 := by
    have he : (∑ j ∈ Finset.range J, cutoffGap T (j+k)) =
        cutoffOrdinate T (J+k) - cutoffOrdinate T k := by
      simpa only [cutoffGap, Nat.add_right_comm _ k 1, zero_add] using
        Finset.sum_range_sub (fun j => cutoffOrdinate T (j+k)) J
    rw [he]
    exact sub_le_sub (cutoffOrdinate_le T _) (cutoffOrdinate_monotone T (Nat.zero_le _))
  unfold gapPairResidualCost
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range J, (|d| * cutoffGap T j + |e| * cutoffGap T (j+1)) := by
      apply Finset.sum_le_sum
      intro j _
      refine (min_le_right _ _).trans ((abs_add_le _ _).trans_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (cutoffGap_nonneg T j),
        abs_of_nonneg (cutoffGap_nonneg T (j+1))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hs 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hs 1) (abs_nonneg _))

/-- The signed displacement, in ordinate frequency units. -/
def gapOrderResidual (T step ξ : ℝ) : ℝ :=
  let x := ξ * (Real.log T / (2 * Real.pi))
  (roundedOrder step x : ℝ) * step - x

/-- Original sample, with both the data-dependent and the uniform bound.
No consecutiveness of the three primes is needed. -/
theorem roundedThreePrimeSample_signed_cost (T : ℝ) {p q r : Nat.Primes}
    (hp : (p : ℕ) < q) (hq : (q : ℕ) < r) (ξ η : ℝ) :
    let D := gapPairResidualCost T (gapOrderResidual T (logPrimeStep p q) ξ)
      (gapOrderResidual T (logPrimeStep q r) η)
    ‖roundedThreePrimeSample T p q r ξ η - unfoldedAdjacentGapTransform T ξ η‖ ≤ D ∧
      D ≤ (logPrimeStep p q + logPrimeStep q r) / 2 *
        ((T - cutoffOrdinate T 0) / (Ncount 0 T : ℝ)) := by
  intro D
  constructor
  · unfold roundedThreePrimeSample unfoldedAdjacentGapTransform
    rw [resonantThreePrimeSample_eq]
    exact markedAdjacentGapMean_residual _ _ _ _ _ _
  · refine (gapPairResidualCost_le _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (div_nonneg
      (sub_nonneg.mpr (cutoffOrdinate_le T 0)) (Nat.cast_nonneg _))
    exact (add_le_add (roundedOrder_error (logPrimeStep_pos hp) _)
      (roundedOrder_error (logPrimeStep_pos hq) _)).trans_eq (by ring)

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.roundedThreePrimeSample_signed_cost'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms roundedThreePrimeSample_signed_cost

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
