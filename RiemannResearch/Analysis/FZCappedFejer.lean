import RiemannResearch.Analysis.FZCappedSubunit
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.BandGamma
import RiemannResearch.Analysis.BandSpectral
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import RiemannResearch.Analysis.SineGaussianMoment
import Mathlib.Tactic

/-!
# A joint bound for coincidences and nearby positive gaps under RH

Use the classical triangular test with bandwidth strictly below one,
as in Montgomery's pair correlation method (1973). Pass to bandwidth
one only in the scalar bound, after obtaining the eventual estimate.
The power here is unweighted and counts every occurrence.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open MontgomeryPrimeTrace MontgomeryPositiveGap ZeroOrdinate DyadicAnchoredSinePairs

def fejerPairs (T R : ℝ) :=
  pairMean T (fun x y => sincSquared R (Real.log T * (x-y)))

def fejerWeight (R x : ℝ) := (1/R) * max 0 (1-|x|/R)

theorem fejerPairs_eq (T : ℝ) {R : ℝ} (hr : 0 < R) :
    fejerPairs T R = ∫ x in (0:ℝ)..R, fejerWeight R x * foldedZeroPower T x := by
  let t := fun i : Copies T => Real.log T * copyOrdinate T i
  have he : fejerPairs T R = triangularBandEnergy t R / flatBandMass T := by
    rw [triangularBandEnergy_eq_sincEnergy t hr]
    simp only [sincEnergy,kernelEnergy,t,← mul_sub,fejerPairs,pairMean,unfoldingScale,
      flatBandMass,mul_div_assoc]
  have hA (x : ℝ) : occurrenceAmplitude t x = ordinateSum T (x * Real.log T) := by
    rw [ordinateSum,sum_eq_copies]
    simp only [occurrenceAmplitude,occurrencePhase,ZeroOrdinate.phase,t,copyOrdinate,mul_assoc]
  let g := fun x => (1-|x|/R)*projectedZeroPower T x
  have hg : Continuous g := by
    unfold g projectedZeroPower
    simp_rw [bandContour_amplitude_eq_ordinateSum]
    exact Continuous.mul (by fun_prop) ((flatProjected_continuous T).norm.pow 2)
  have he' : triangularBandEnergy t R = (1/R) * ∫ x in (-R)..R, g x := by
    simp only [triangularBandEnergy,hA,Complex.normSq_eq_norm_sq,g,projectedZeroPower,
      bandContour_amplitude_eq_ordinateSum]
  rw [he,he',fold_spectral_integral R g hg,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hr.le] at hx
  have hw := sub_nonneg.mpr ((div_le_one hr).mpr hx.2)
  simp only [g,fejerWeight,foldedZeroPower,flatBandMass,abs_neg,abs_of_nonneg hx.1,
    max_eq_right hw]
  ring

private theorem ramp_mass {R : ℝ} (hr : 0 < R) :
    (∫ x in (0:ℝ)..R, fejerWeight R x * (2*x)) = R/3 := by
  let p := fun x : ℝ => x^2/R - 2*x^3/(3*R^2)
  have hp (x : ℝ) : HasDerivAt p ((1/R)*(1-x/R)*(2*x)) x := by
    have h := (((hasDerivAt_id x).pow 2).div_const R).sub
      ((((hasDerivAt_id x).pow 3).const_mul 2).div_const (3*R^2))
    convert h using 1 <;> first | rfl | (simp only [id_eq]; field_simp; ring)
  have h : (∫ x in (0:ℝ)..R, fejerWeight R x * (2*x)) =
      ∫ x in (0:ℝ)..R, (1/R)*(1-x/R)*(2*x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr.le] at hx
    have hx' := sub_nonneg.mpr ((div_le_one hr).mpr hx.2)
    simp only [fejerWeight,abs_of_nonneg hx.1,max_eq_right hx']
  rw [h,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold p
  field_simp
  ring

theorem fejer_upper_of_interval {R ε : ℝ} (hr : 0 < R)
    (h : SpectralIntervalUpper 0 R (fun x => 2 * x)) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, fejerPairs T R ≤ 1/R + R/3 + ε := by
  have hf : Continuous (fejerWeight R) := by unfold fejerWeight; fun_prop
  have hh := weighted_spectral_upper (le_refl (0:ℝ)) hr.le hf (g:=fun x => 2*x)
    (by fun_prop) (fun x => by unfold fejerWeight; positivity)
    (fun x hx => mul_nonneg (by norm_num) hx.1) h he
  filter_upwards [hh] with T ht
  rw [fejerPairs_eq T hr]
  rw [ramp_mass hr] at ht
  simpa [initialSpectralAtom,show fejerWeight R 0 = 1/R by simp [fejerWeight]] using ht

theorem fejer_upper (hRH : RiemannHypothesis) {R ε : ℝ} (hr : 0 < R) (hr' : R < 1)
    (he : 0 < ε) : ∀ᶠ T : ℝ in atTop, fejerPairs T R ≤ 1/R + R/3 + ε :=
  fejer_upper_of_interval hr (subunit_of_RH hRH hr') he

def gapCredit (q : ℝ) := 1 - (Real.pi*q)^2/3

private theorem credit_pos {T R x y q : ℝ} (hr : 0 < R) (hr' : R < 1)
    (h : 0 < unfoldingScale T * (y - x) ∧ unfoldingScale T * (y - x) ≤ q) :
    gapCredit q ≤ sincSquared R (Real.log T * (y - x)) := by
  let z := unfoldingScale T * (y - x)
  have hz : 0 < z := h.1
  have h' : R*z ≤ q := (mul_le_of_le_one_left hz.le hr'.le).trans h.2
  have he : R * (Real.log T * (y - x)) / 2 = Real.pi*(R*z) := by
    have hπ := Real.pi_pos
    unfold z unfoldingScale
    field_simp
  rw [sincSquared,he,gapCredit]
  have hle := pow_le_pow_left₀ (show 0 ≤ Real.pi*(R*z) by positivity)
    (mul_le_mul_of_nonneg_left h' Real.pi_pos.le) 2
  linarith only [hle,GaussianGapTests.one_sub_sinc_sq_le (Real.pi*(R*z))]

private theorem credit_pair {R : ℝ} (hr : 0 < R) (hr' : R < 1) (T q x y : ℝ) :
    (if x = y then (1:ℝ) else 0) + gapCredit q * strictHit T q x y +
      gapCredit q * strictHit T q y x ≤ sincSquared R (Real.log T * (x-y)) := by
  by_cases hxy : x = y
  · simp [hxy,strictHit]
  rw [if_neg hxy,zero_add,strictHit,strictHit]
  have hneg : unfoldingScale T * (x-y) = -(unfoldingScale T * (y - x)) := by ring
  split
  · rename_i h
    rw [if_neg (fun h' => by linarith only [hneg,h.1,h'.1]),mul_one,mul_zero,add_zero]
    have hv := credit_pos hr hr' h
    rw [sincSquared,← neg_sub y x,mul_neg,mul_neg,neg_div,Real.sinc_neg]
    exact hv
  · rw [mul_zero,zero_add]
    split
    · rename_i h
      rw [mul_one]
      exact credit_pos hr hr' h
    · rw [mul_zero]
      exact sincSquared_nonneg _ _

theorem collision_gap_le_fejer {T R : ℝ} (ht : 1 < T) (hr : 0 < R) (hr' : R < 1)
    (q : ℝ) : (actualCollision T : ℝ) / flatBandMass T +
      2 * gapCredit q * positiveGapMass T q ≤ fejerPairs T R := by
  have hswap : positiveGapMass T q = pairMean T (fun x y => strictHit T q y x) := by
    rw [← strict_mean,pairMean,pairMean,Finset.sum_comm]
  have hat : (actualCollision T : ℝ) / flatBandMass T =
      pairMean T (fun x y => if x = y then 1 else 0) := by
    simp only [actualCollision,occurrenceCollision,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,
      Nat.cast_zero,flatBandMass,pairMean,unfoldingScale,mul_div_assoc]
  rw [hat,show 2 * gapCredit q * positiveGapMass T q =
    gapCredit q * pairMean T (strictHit T q) +
    gapCredit q * pairMean T (fun x y => strictHit T q y x) by rw [strict_mean,← hswap]; ring,
    ← add_assoc]
  unfold fejerPairs pairMean
  simp only [← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => credit_pair hr hr' T q _ _)
    (mul_pos (zero_lt_one.trans ht) (scale_pos ht)).le

/-- Every coincidence is charged once and both orientations of a small
positive gap are charged. The estimate uses no collision asymptotic. -/
theorem collision_gap_of_RH (hRH : RiemannHypothesis) (q : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (actualCollision T : ℝ) / flatBandMass T +
      2 * gapCredit q * positiveGapMass T q ≤ 4/3 + ε := by
  let f := fun R : ℝ => 1/R + R/3
  have hc : ContinuousAt f 1 := by unfold f; fun_prop (disch := norm_num)
  have hu : Tendsto f (𝓝[<] 1) (𝓝 (4/3)) := by
    rw [← show f 1 = 4/3 by unfold f; norm_num]
    exact hc.continuousWithinAt
  obtain ⟨R,hr',hr,hf⟩ := ((show ∀ᶠ R : ℝ in 𝓝[<] 1, R < 1 from self_mem_nhdsWithin).and
    (((show ∀ᶠ R : ℝ in 𝓝 1, 0 < R from Ioi_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds).and
    (hu.eventually_lt_const (lt_add_of_pos_right _ (half_pos he))))).exists
  filter_upwards [fejer_upper hRH hr hr' (half_pos he),eventually_gt_atTop (1:ℝ)] with T hh ht
  unfold f at hf
  linarith only [hh,hf,collision_gap_le_fejer ht hr hr' q]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.fejerPairs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fejerPairs_eq

/-- info: 'RiemannResearch.Analysis.AnnularPairs.collision_gap_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collision_gap_of_RH

end RiemannResearch.Analysis.AnnularPairs
