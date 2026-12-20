import RiemannResearch.Analysis.FZEdgeSharp
import RiemannResearch.Analysis.FZCappedFejer
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.FZCappedResonance
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.BandGamma
import Mathlib.Tactic

/-!
# Translated triangular tests of the actual spectrum

The signed cosine factor in the exact identity matters. Dropping its
oscillation gives a uniform bound for arbitrary translates under RH.
Coincident copies are included in both pair sums.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open ActualZeroCollisionCertificate OrdinateCollisionCertificate DyadicAnchoredSinePairs

def shiftedPairs (T R c : ℝ) :=
  pairMean T (fun x y =>
    Real.cos (Real.log T * (x-y) * c) * sincSquared R (Real.log T * (x-y)))

def highTriangle (T R c : ℝ) :=
  (1/R) * ∫ u in (-R)..R, (1-|u|/R) * foldedZeroPower T (u+c)

private theorem translate_cos {R : ℝ} (hr : 0 < R) (v c : ℝ) :
    (1 / R) * (∫ u in (-R)..R, (1 - |u| / R) * Real.cos (v * (u + c))) =
      Real.cos (v * c) * sincSquared R v := by
  let f := fun u : ℝ => (1-|u|/R) * Real.cos (v*(u+c))
  let g := fun u : ℝ => (1-|u|/R) * Real.cos (v*u)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  change (1/R) * (∫ u in (-R)..R, f u) = _
  rw [← triangular_cos_transform hr v,fold_spectral_integral R f hf]
  change _ = Real.cos (v*c) * ((1/R) * (∫ u in (-R)..R, g u))
  rw [fold_spectral_integral R g hg,mul_left_comm (Real.cos _) (1/R),
    ← intervalIntegral.integral_const_mul (Real.cos (v*c))]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  simp only [f,g,abs_neg,mul_add,mul_neg,Real.cos_add,Real.sin_neg,Real.cos_neg]
  ring

theorem highTriangle_exact (T c : ℝ) {R : ℝ} (hr : 0 < R) :
    highTriangle T R c = 2 * shiftedPairs T R c := by
  let t := fun i : Copies T => Real.log T * copyOrdinate T i
  have hA (x : ℝ) : occurrenceAmplitude t x = ordinateSum T (x * Real.log T) := by
    rw [ordinateSum,sum_eq_copies]
    simp only [occurrenceAmplitude,occurrencePhase,ZeroOrdinate.phase,t,copyOrdinate,mul_assoc]
  let f := fun (i j : Copies T) (u : ℝ) =>
    (1-|u|/R) * Real.cos ((t i-t j)*(u+c))
  have hi (i j : Copies T) : IntervalIntegrable (f i j) volume (-R) R :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  have hpt (u : ℝ) : (1-|u|/R)*foldedZeroPower T (u+c) =
      2 * (∑ i, ∑ j, f i j u) / flatBandMass T := by
    rw [fold_power,← hA,← Complex.normSq_eq_norm_sq,occurrenceAmplitude_normSq]
    simp only [f,← Finset.mul_sum]
    ring
  have hs : (∫ u in (-R)..R, ∑ i, ∑ j, f i j u) =
      ∑ i, ∑ j, ∫ u in (-R)..R, f i j u := by
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum (fun j _ => hi i j)
    · intro i _
      exact intervalIntegrable_iff.mpr (integrable_finsetSum Finset.univ (fun j _ => (hi i j).def'))
  unfold highTriangle
  simp_rw [hpt]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,hs,
    ← mul_div_assoc,mul_left_comm (1/R) 2]
  simp only [Finset.mul_sum,f,translate_cos hr,t,← mul_sub,shiftedPairs,pairMean,
    flatBandMass,unfoldingScale,mul_div_assoc]
  rw [← mul_div_assoc (2:ℝ)]
  simp only [Finset.mul_sum]

theorem shiftedPairs_le {T : ℝ} (ht : 1 < T) (R c : ℝ) :
    shiftedPairs T R c ≤ fejerPairs T R := by
  unfold shiftedPairs fejerPairs pairMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (sincSquared_nonneg _ _) (Real.cos_le_one _))
    (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le

theorem translated_upper (hRH : RiemannHypothesis) {R ε : ℝ}
    (hr : 0 < R) (hr' : R ≤ 1) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ c : ℝ, highTriangle T R c ≤ 2 * (1 / R + R / 3) + ε := by
  have hs : SpectralIntervalUpper 0 R (fun x => 2*x) := fun a b ha hab hb =>
    lowZeroPowerUpper_of_RH hRH a b ha hab (hb.trans hr')
  filter_upwards [fejer_upper_of_interval hr hs (half_pos he),
    eventually_gt_atTop (1:ℝ)] with T h ht
  intro c
  rw [highTriangle_exact _ _ hr]
  linarith only [h,shiftedPairs_le ht R c]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.highTriangle_exact' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms highTriangle_exact

/-- info: 'RiemannResearch.Analysis.AnnularPairs.translated_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms translated_upper

end RiemannResearch.Analysis.AnnularPairs
