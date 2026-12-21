import RiemannResearch.Analysis.MultiplicityResidual
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.FZGridCollisionBound
import RiemannResearch.Analysis.MontgomerySublogPrimitive
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import Mathlib.Tactic

/-! # RH bounds with the actual number of zero occurrences as denominator -/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroCollisionCertificate AnnularPairs MontgomeryPrimeTrace

theorem collision_per_copy_of_RH (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, (actualCollision T : ℝ) / (Ncount 0 T : ℝ) < 13206937677 / 10000000000 := by
  have hi : Tendsto copyIntensity atTop (𝓝 1) := tendsto_count_div_mainTerm
  have hp := (hi.const_mul (13206937677 / 10000000000)).eventually_const_lt
    (by norm_num : (13206937676 : ℝ) / 10000000000 < 13206937677 / 10000000000 * 1)
  filter_upwards [grid_collision_of_RH hRH, hp, eventually_count_pos,
    eventually_gt_atTop (1 : ℝ)] with T ht hm hn hT
  have h := ht.trans hm
  change (actualCollision T : ℝ) / unfoldedLength T <
    13206937677 / 10000000000 * ((Ncount 0 T : ℝ) / unfoldedLength T) at h
  rw [← mul_div_assoc] at h
  exact (div_lt_iff₀ (by exact_mod_cast hn : 0 < (Ncount 0 T : ℝ))).mpr
    ((div_lt_div_iff_of_pos_right (unfoldedLength_pos hT)).mp h)

/-- Strict positive gaps only, with the original multiplicities. -/
theorem cubeRoot_primitive_of_RH (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop,
      (cubeRootRadius T ^ 2 - (13206937677 / 10000000000) * cubeRootRadius T) / 2 <
        strictGapPrimitive T (cubeRootRadius T) :=
  sublog_primitive_lower (by norm_num : (13206937676 : ℝ) / 10000000000 < 13206937677 / 10000000000)
    (cubeRootRadius_rates.1.eventually (eventually_gt_atTop (0 : ℝ)))
    cubeRootRadius_rates.2 (grid_collision_of_RH hRH)

open MultiplicityResidual

/-- Conditional reduction retaining the exact window variance. A residual
certificate at all multiple ordinates bounds the full deficit. -/
theorem primitive_residual_bound {T r : ℝ} (ht : 1 < T) (hn : 0 < Ncount 0 T)
    (hr : 0 ≤ r) (hw : ∀ i : Copies T, r / unfoldingScale T ≤ i.1.1.im)
    (x y : Copies T → ℂ) {e : ℝ} (he : 0 ≤ e) (he' : stretch * e ≤ 1)
    (h : ∀ i,
      let m := actualOrdinateMultiplicity T (copyOrdinate T i)
      2 ≤ m → y i = 1 ∧ 1 + witness * ((m : ℝ) - 2) / 2 - e ≤ (x i).re) :
    (r ^ 2 * copyIntensity T - r - 2 * strictGapPrimitive T r +
        unfoldedWindowVariance T r / copyIntensity T) *
        (Ncount 0 T : ℝ) * (1 - stretch * e) ^ 2 ≤
      r * ∑ i, Complex.normSq (mix stretch (x i) (y i)) := by
  have hn' : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hn
  have hi : normalizedOrdinateCollision T / copyIntensity T =
      (actualCollision T : ℝ) / (Ncount 0 T : ℝ) := by
    change (actualCollision T : ℝ) / unfoldedLength T /
      ((Ncount 0 T : ℝ) / unfoldedLength T) = _
    rw [div_div_div_cancel_right₀ (unfoldedLength_pos ht).ne']
  rw [strictGapPrimitive_identity ht hn hr hw, hi]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sharp_charge T x y he he' h) hr)
  field_simp
  <;> ring

/--
info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.primitive_residual_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primitive_residual_bound

/--
info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.collision_per_copy_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_per_copy_of_RH

/--
info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.cubeRoot_primitive_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cubeRoot_primitive_of_RH

end RiemannResearch.Analysis.MontgomeryPositiveGap
