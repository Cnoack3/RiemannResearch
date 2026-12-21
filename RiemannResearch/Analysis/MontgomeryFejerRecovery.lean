import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroAnalyticDiagonal
import RiemannResearch.Analysis.MontgomeryFejerDensity
import RiemannResearch.Analysis.MontgomeryFejerCertificate
import RiemannResearch.Analysis.MontgomeryFejerResolution
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.SplitXiPrimeHeightBudget
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Resolving Fejér values and horizontal energy

Source: user-provided analytic diagonal and resolving-radius criteria.
An integer floor recovers all cross pairs. The analytic diagonal is retained,
except in the separate finite window with a proof of simplicity.
-/
noncomputable section
open Zeta23

namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate
open ActualZeroOrdinate

/-- Horizontal energy and the distinct-zero count have the same zero set. -/
theorem cross_zero_iff_energy_zero (T : ℝ) :
    distinctZeroCollision T = 0 ↔ horizontalEnergy T = 0 := by
  rw [horizontalEnergy_eq_zero_iff, ← collision_eq_analyticPairCount_iff,
    collision_eq_analytic_add_distinctZeroCollision]
  omega

theorem distinctZeroCollision_zero_of_RH (hRH : RiemannHypothesis) (T : ℝ) :
    distinctZeroCollision T = 0 := by
  rw [cross_zero_iff_energy_zero, horizontalEnergy_eq_zero_iff]
  intro ρ hρ
  obtain ⟨⟨hζ, h0, h1⟩, _, _⟩ := mem_cutoff.mp hρ
  exact RH.riemannHypothesis_iff_strip_zeros_on_line.mp hRH ρ hζ h0 h1

end RiemannResearch.Analysis.ActualZeroCollisionCertificate

namespace RiemannResearch.Analysis.MontgomeryFormFactor
open ActualZeroOrdinate ActualZeroCollisionCertificate

/-- The floor identity is unconditional at each resolving radius. -/
theorem floor_fejer_sub_analytic {T R : ℝ} (hT : 1 < T) (hr : fejerResolvingRadius T ≤ R) :
    ⌊(T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T : ℝ)⌋ =
      (distinctZeroCollision T : ℤ) := by
  apply Int.floor_eq_iff.mpr
  simpa only [Int.cast_natCast] using
    normalized_fejer_sub_analytic_in_collision_unit_interval hT hr

/-- At every positive radius the only remaining term under RH is the gap sum. -/
theorem fejer_sub_analytic_eq_gap_of_RH (hRH : RiemannHypothesis)
    {T R : ℝ} (hT : 1 < T) (hR : 0 < R) :
    (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T : ℝ) =
      fejerNonzeroGapRemainder T R := by
  rw [normalized_fejer_sub_analytic_eq hT hR, distinctZeroCollision_zero_of_RH hRH,
    Nat.cast_zero, zero_add]

/-- All heights, including heights at zeros. No simplicity assumption. -/
theorem fejer_resolving_bounds_of_RH (hRH : RiemannHypothesis)
    {T R : ℝ} (hT : 1 < T) (hr : fejerResolvingRadius T ≤ R) :
    let v := (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (analyticPairCount T : ℝ)
    0 ≤ v ∧ v ≤ fejerGapBudget T / R ^ 2 ∧ v < 1 := by
  have hR := (fejerResolvingRadius_pos T).trans_le hr
  dsimp only
  rw [fejer_sub_analytic_eq_gap_of_RH hRH hT hR]
  exact ⟨fejerNonzeroGapRemainder_nonneg T R,
    fejerNonzeroGapRemainder_le_gapBudget hT hR,
    fejerNonzeroGapRemainder_lt_one_of_resolving_radius hT hr⟩

/-- Through 15 every positive radius is exact, even below the resolving radius.
The single point of the larger cutoff forces all smaller-cutoff gaps to vanish. -/
theorem fejer_exact_through_fifteen {T R : ℝ} (hT : 1 < T) (ht : T ≤ 15) (hR : 0 < R) :
    (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R = (analyticPairCount T : ℝ) := by
  classical
  obtain ⟨ρ, hs, _, _, hline, _⟩ := XiFirstOrdinateCertificate.unique_first_ordinate
  have he (z : ℂ) (hz : z ∈ cutoff T) : z = ρ := by
    have hm := ActualZeroCoshMass.cutoff_subset_of_le ht hz
    rwa [hs, Finset.mem_singleton] at hm
  have hc := (collision_eq_analyticPairCount_iff T).mpr
    (fun z hz => by rw [he z hz]; exact hline)
  have hg : fejerNonzeroGapRemainder T R = 0 := by
    unfold fejerNonzeroGapRemainder
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hij : copyOrdinate T i = copyOrdinate T j := by
      unfold copyOrdinate
      rw [he i.1.1 i.1.2, he j.1.1 j.1.2]
    exact if_pos hij
  rw [normalized_fejer_eq_collision_add_nonzeroGap hT hR, hc, hg, add_zero]

/-- Unconditionally, through 451/25 even the occurrence diagonal suffices. -/
theorem fejer_resolving_through_451_div_25 {T R : ℝ} (hT : 1 < T)
    (ht : T ≤ 451 / 25) (hr : fejerResolvingRadius T ≤ R) :
    analyticPairCount T = Ncount 0 T ∧
    let v := (T * Real.log T / (2 * Real.pi)) * fejerFormFactor T R - (Ncount 0 T : ℝ)
    0 ≤ v ∧ v < 1 := by
  have hfirst : 0 < Ncount 0 15 := by
    rw [XiFirstOrdinateCertificate.count_through_fifteen_eq_one]
    decide
  have hall := fun (ρ : ℂ) (hρ : ρ ∈ cutoff T) =>
    SplitXiPrimeHeightBudget.simple_on_line_through_451_div_25_of_count_pos hfirst
      (ActualZeroCoshMass.cutoff_subset_of_le ht hρ)
  have hc := (actualCollision_eq_count_iff T).mpr (fun ρ hρ => ⟨(hall ρ hρ).2, (hall ρ hρ).1⟩)
  have ha := (collision_eq_analyticPairCount_iff T).mpr (fun ρ hρ => (hall ρ hρ).2)
  refine ⟨ha.symm.trans hc, ?_⟩
  dsimp only
  rw [normalized_fejer_eq_collision_add_nonzeroGap hT ((fejerResolvingRadius_pos T).trans_le hr),
    hc, add_sub_cancel_left]
  exact ⟨fejerNonzeroGapRemainder_nonneg T R,
    fejerNonzeroGapRemainder_lt_one_of_resolving_radius hT hr⟩

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejer_exact_through_fifteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejer_exact_through_fifteen

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.floor_fejer_sub_analytic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms floor_fejer_sub_analytic

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejer_resolving_bounds_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejer_resolving_bounds_of_RH

/--
info: 'RiemannResearch.Analysis.MontgomeryFormFactor.fejer_resolving_through_451_div_25' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fejer_resolving_through_451_div_25


end RiemannResearch.Analysis.MontgomeryFormFactor
