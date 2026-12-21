import RiemannResearch.Analysis.MontgomeryFejerGapMass
import RiemannResearch.Analysis.MontgomeryFejerSubinterval
import RiemannResearch.Analysis.MontgomeryFejerNeighbor
import RiemannResearch.Analysis.ActualZeroAnalyticDiagonal
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.FejerBandwidthAverage
import RiemannResearch.Analysis.MontgomeryFejerArithmeticGrid
import RiemannResearch.Analysis.MontgomeryFejerAliasGrid
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.MontgomeryFejerRecovery
import RiemannResearch.Analysis.MontgomeryFejerRationalMinimum
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear denominators for recovery on the finite rational Fejér grid

Source: RH_MELLIN_FEJER_GRID.md §8. Restrict the selected bandwidth to the
middle three fifths, exploiting the improved continuous gap estimate there.
The upper cost is strictly below 25/72 + 5/12 + 25/108 = 215/216.
-/

noncomputable section
open Zeta23

namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroCollisionCertificate FejerBandwidthAverage

private theorem bandwidth_lower {T R : ℝ} (hT : 9 ≤ T)
    (hr : Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R) : 5 / 2 ≤ R * Real.log T := by
  have hn := fejerGapBudget_nonneg T
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (fejerGapBudget T + 1) by linarith)
  have h0 := Real.sqrt_nonneg (2 * (fejerGapBudget T + 1))
  have hR : 5 / 4 ≤ R := by
    refine le_trans ?_ hr
    nlinarith only [hs, hn, h0]
  have hl : 2 ≤ Real.log T := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3) (show (2 : ℝ) ^ 3 ≤ T by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_gt_d9]
  nlinarith only [mul_le_mul hR hl (by norm_num) (by linarith : 0 ≤ R)]

private theorem interior_gap_bound {T R r : ℝ} (hT : 1 < T)
    (hr : Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R) (hv : 6 * R / 5 ≤ r) :
    fejerNonzeroGapRemainder T r < 25 / 72 := by
  have hn := fejerGapBudget_nonneg T
  have hp : 0 < R := (Real.sqrt_pos.mpr (by linarith : 0 < 2 * (fejerGapBudget T + 1))).trans_le hr
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (fejerGapBudget T + 1) by linarith)
  have hsq : 2 * (fejerGapBudget T + 1) ≤ R ^ 2 := by
    nlinarith only [hs, mul_self_le_mul_self (Real.sqrt_nonneg _) hr]
  have hv' : 0 < r := by linarith
  refine (fejerNonzeroGapRemainder_le_gapBudget hT hv').trans_lt ?_
  rw [div_lt_iff₀ (by positivity : 0 < r ^ 2)]
  nlinarith only [hsq, mul_self_le_mul_self (by positivity) hv]

/-- At an admissible numerator the error above the cross count is strictly
less than 55/72 plus the weighted interpolation allowance. -/
theorem exists_grid_linear_error :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      (2 ≤ Ncount 0 T → 2 ≤ q) →
      ∃ k ∈ rationalBandwidthGrid (R * Real.log T) q,
        fejerArithmeticGridEnergy T (((k : ℝ) / (q : ℝ)) / Real.log T) M -
          (analyticPairCount T : ℝ) <
          (distinctZeroCollision T : ℝ) + 55 / 72 + fejerGapMass T / (12 * (q : ℝ) ^ 2) := by
  obtain ⟨C, hC, hsel⟩ := exists_fejer_subinterval_mesh
  refine ⟨C, hC, ?_⟩
  intro T R M q hT hM hq hr hsize hden
  let W := R * Real.log T
  have ht : 1 < T := by linarith
  have hl := Real.log_pos ht
  have hw : 5 / 2 ≤ W := bandwidth_lower hT hr
  have hw1 : 1 ≤ W := by linarith
  by_cases hsmall : Ncount 0 T < 2
  · obtain ⟨k, hk, _⟩ := exists_mem_rationalBandwidthGrid_near hw1
      (show W ∈ Set.Icc W (2 * W) from ⟨le_rfl, by linarith⟩) hq
    have hk' := (mem_rationalBandwidthGrid_iff hq k).mp hk
    let r := ((k : ℝ) / (q : ℝ)) / Real.log T
    have hrr : R ≤ r := (le_div_iff₀ hl).mpr hk'.1
    have hp : 0 < r := div_pos ((zero_lt_one.trans_le hw1).trans_le hk'.1) hl
    have hg := fejerNonzeroGapRemainder_lt_half_of_double_resolving_radius ht (hr.trans hrr)
    have hs := (fejerArithmeticGridEnergy_surplus ht hp hM).2
    rw [show Ncount 0 T - 1 = 0 by omega, Nat.cast_zero, mul_zero, zero_mul, zero_div] at hs
    have hn := div_nonneg (fejerGapMass_nonneg T) (by positivity : (0 : ℝ) ≤ 12 * (q : ℝ) ^ 2)
    refine ⟨k, hk, ?_⟩
    change fejerArithmeticGridEnergy T r M - _ < _
    linarith only [hs, hg, hn, normalized_fejer_sub_analytic_eq ht hp]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hden (le_of_not_gt hsmall)
  have hi : 1 / (q : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hq)]
    linarith
  obtain ⟨v, hv, _, hs⟩ := hsel T W (1 / 4) M hT hw1 (by norm_num) hM
    (by dsimp [W]; convert hsize using 2; ring)
    (6 * W / 5) (9 * W / 5) (by linarith) (by linarith) (by linarith)
  have hsur : fejerPhysicalBandwidthSurplus T M v ≤ 5 / 12 := by
    apply le_of_mul_le_mul_right _ (show 0 < W by linarith)
    linarith only [hs]
  obtain ⟨k, hk, hy⟩ := exists_grid_neighbor (W := W) (v := v) ht hM hq
    (by linarith only [hi, hw, hv.1]) (by linarith only [hi, hw, hv.2])
  have hvp : 0 < v / Real.log T := div_pos (by linarith only [hw, hv.1]) hl
  have hvr : 6 * R / 5 ≤ v / Real.log T := by
    apply (le_div_iff₀ hl).mpr
    dsimp [W] at hv
    linarith only [hv.1]
  refine ⟨k, hk, ?_⟩
  unfold fejerPhysicalBandwidthSurplus at hsur
  linarith only [hy, hsur, normalized_fejer_sub_analytic_eq ht hvp, interior_gap_bound ht hr hvr]

/-- Linear denominator with uniform slack, plus exact integer recovery. -/
theorem rationalGridMinimum_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      3 * Ncount 0 T ≤ 5 * q →
      ∃ hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        let V := rationalGridMinimum T R M q hne
        (distinctZeroCollision T : ℝ) ≤ V ∧ V < (distinctZeroCollision T : ℝ) + 215 / 216 ∧
        ⌊V⌋ = (distinctZeroCollision T : ℤ) := by
  obtain ⟨C, hC, hsel⟩ := exists_grid_linear_error
  refine ⟨C, hC, ?_⟩
  intro T R M q hT hM hq hr hsize hden
  obtain ⟨k, hk, hu⟩ := hsel T R M q hT hM hq hr hsize (by omega)
  have ht : 1 < T := by linarith
  have hw := one_le_fejer_bandwidth_of_double_resolving_radius hT hr
  have hn : (rationalBandwidthGrid (R * Real.log T) q).Nonempty := ⟨k, hk⟩
  let V := rationalGridMinimum T R M q hn
  have hlow : (distinctZeroCollision T : ℝ) ≤ V := by
    unfold V rationalGridMinimum
    apply Finset.le_inf'
    intro j hj
    have hjw := ((mem_rationalBandwidthGrid_iff hq j).mp hj).1
    exact cross_le_grid_sub_analytic ht
      (div_pos ((zero_lt_one.trans_le hw).trans_le hjw) (Real.log_pos ht)) hM
  have hbudget : fejerGapMass T / (12 * (q : ℝ) ^ 2) ≤ 25 / 108 := by
    have hd : 3 * (Ncount 0 T : ℝ) ≤ 5 * (q : ℝ) := by exact_mod_cast hden
    have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    rw [div_le_iff₀ (by positivity : 0 < 12 * (q : ℝ) ^ 2)]
    nlinarith only [fejerGapMass_le T, Nat.cast_nonneg (α := ℝ) (actualCollision T),
      mul_self_le_mul_self (by positivity) hd]
  have hhigh : V < (distinctZeroCollision T : ℝ) + 215 / 216 := by
    unfold V rationalGridMinimum
    refine lt_of_lt_of_le (lt_of_le_of_lt (Finset.inf'_le _ hk) hu) ?_
    linarith only [hbudget]
  refine ⟨hn, hlow, hhigh, Int.floor_eq_iff.mpr ?_⟩
  simp only [Int.cast_natCast]
  exact ⟨hlow, hhigh.trans (by linarith)⟩

/-- Under RH the minimum lies in a fixed subinterval of [0,1). -/
theorem rationalGridMinimum_linear_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      3 * Ncount 0 T ≤ 5 * q →
      ∃ hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        let V := rationalGridMinimum T R M q hne
        0 ≤ V ∧ V < 215 / 216 ∧ ⌊V⌋ = 0 := by
  simpa only [distinctZeroCollision_zero_of_RH hRH, Nat.cast_zero, zero_add]
    using rationalGridMinimum_linear

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.rationalGridMinimum_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalGridMinimum_linear

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.rationalGridMinimum_linear_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rationalGridMinimum_linear_of_RH

end RiemannResearch.Analysis.MontgomeryFormFactor
