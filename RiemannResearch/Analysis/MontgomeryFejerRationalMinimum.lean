import RiemannResearch.Analysis.ActualZeroAnalyticDiagonal
import RiemannResearch.Analysis.FejerBandwidthAverage
import RiemannResearch.Analysis.MontgomeryFejerArithmeticGrid
import RiemannResearch.Analysis.MontgomeryFejerAliasGrid
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.MontgomeryFejerRecovery
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Exact collision recovery by minimizing over the rational bandwidth grid

Source: user-provided finite rational search. No knowledge of the selected
numerator is required. Every candidate gives an upper bound on the collision
count after subtracting the analytic diagonal, and one misses by less than one.
-/
noncomputable section
open Zeta23

namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroCollisionCertificate FejerBandwidthAverage

/-- Every positive mesh majorizes the cross count at every positive radius. -/
theorem cross_le_grid_sub_analytic {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    {M : ℕ} (hM : 0 < M) :
    (distinctZeroCollision T : ℝ) ≤ fejerArithmeticGridEnergy T R M - (analyticPairCount T : ℝ) := by
  have hs := (fejerArithmeticGridEnergy_surplus hT hR hM).1
  have he := normalized_fejer_sub_analytic_eq hT hR
  linarith only [hs, he, fejerNonzeroGapRemainder_nonneg T R]

/-- Minimum of the analytic-subtracted grid values on a nonempty finite grid. -/
def rationalGridMinimum (T R : ℝ) (M q : ℕ)
    (hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty) : ℝ :=
  (rationalBandwidthGrid (R * Real.log T) q).inf' hne fun k =>
    fejerArithmeticGridEnergy T (((k : ℝ) / (q : ℝ)) / Real.log T) M - (analyticPairCount T : ℝ)

/-- An exact integer identity, including when the cutoff has no zeros. -/
theorem floor_rationalGridMinimum :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      8 * (Ncount 0 T : ℝ) ^ 2 ≤ (q : ℝ) →
      ∃ hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        ⌊rationalGridMinimum T R M q hne⌋ = (distinctZeroCollision T : ℤ) := by
  obtain ⟨C, hC, hwit⟩ := exists_fejerArithmeticGridEnergy_rational_collision_unit_interval
  refine ⟨C, hC, ?_⟩
  intro T R M q hT hM hq hr hm hd
  obtain ⟨k, hk, _, hu⟩ := hwit T R M q hT hM hq hr hm hd
  have ht : 1 < T := by linarith
  have hw := one_le_fejer_bandwidth_of_double_resolving_radius hT hr
  refine ⟨⟨k, hk⟩, Int.floor_eq_iff.mpr ?_⟩
  simp only [Int.cast_natCast, rationalGridMinimum]
  constructor
  · apply Finset.le_inf'
    intro j hj
    have hjw := ((mem_rationalBandwidthGrid_iff hq j).mp hj).1
    exact cross_le_grid_sub_analytic ht
      (div_pos ((zero_lt_one.trans_le hw).trans_le hjw) (Real.log_pos ht)) hM
  · exact lt_of_le_of_lt (Finset.inf'_le _ hk) hu

/-- Specializing the same search under RH returns zero without assuming simplicity. -/
theorem floor_rationalGridMinimum_zero_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T R : ℝ, ∀ M q : ℕ, 9 ≤ T → 0 < M → 0 < q →
      Real.sqrt (2 * (fejerGapBudget T + 1)) ≤ R →
      Real.sqrt (4 * C * (Ncount 0 T : ℝ) * Real.log T * (R * Real.log T)) ≤ (M : ℝ) →
      8 * (Ncount 0 T : ℝ) ^ 2 ≤ (q : ℝ) →
      ∃ hne : (rationalBandwidthGrid (R * Real.log T) q).Nonempty,
        ⌊rationalGridMinimum T R M q hne⌋ = 0 := by
  simpa only [distinctZeroCollision_zero_of_RH hRH, Nat.cast_zero] using floor_rationalGridMinimum

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.floor_rationalGridMinimum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms floor_rationalGridMinimum

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.floor_rationalGridMinimum_zero_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms floor_rationalGridMinimum_zero_of_RH


end RiemannResearch.Analysis.MontgomeryFormFactor
