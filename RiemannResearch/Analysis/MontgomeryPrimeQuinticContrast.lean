import RiemannResearch.Analysis.MontgomeryPrimeFourthResponse
import RiemannResearch.Analysis.MontgomerySignedDyadicBounds
import RiemannResearch.Analysis.MontgomeryPrimePairDeterminant
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.MontgomeryCofinalPrimeProbeTrace
import Mathlib.Tactic

/-!
# A quintic prime-power correction and a signed shell test

After subtraction of the actual finite mass the arithmetic contrast
is quintic uniformly down to zero. The three shells below are computed
on all ordered pairs of occurrences with strictly positive gap. A
separate arithmetic comparison of these counts remains necessary.
-/
noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter MeasureTheory MontgomeryPositiveGap SignedDyadicComparison
open scoped Topology

def quinticCorrection (T r : ℝ) :=
  third primeProbeEnergy T r - 12*r*(probeDiagonalMass T)^2

theorem quinticCorrection_eq (T r : ℝ) :
    quinticCorrection T r = ∫ u in (0:ℝ)..r, fourthDensity T u := by
  have hc : Continuous (primePairDeterminant T) := by
    unfold primePairDeterminant primeFourierProbe
    fun_prop
  have h (a : ℝ) : IntervalIntegrable (fun u => primePairDeterminant T (a*u)) volume 0 r :=
    (hc.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have h1 := (hc.intervalIntegrable 0 r (μ := volume)).const_mul (-32)
  have h2 := (h 2).const_mul 24
  have h4 := (h 4).const_mul 4
  unfold fourthDensity
  rw [intervalIntegral.integral_sub (h1.add h2) h4,intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (primePairDeterminant T) (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left (primePairDeterminant T) (by norm_num : (4:ℝ) ≠ 0)]
  simp only [mul_zero,smul_eq_mul,integral_primePairDeterminant]
  unfold quinticCorrection third
  ring

theorem quinticCorrection_nonneg {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r)
    (hb : 2 * Real.pi * r ≤ 1) : 0 ≤ quinticCorrection T r := by
  rw [quinticCorrection_eq]
  exact intervalIntegral.integral_nonneg hr fun u hu =>
    fourthDensity_nonneg ht hu.1 ((mul_le_mul_of_nonneg_left hu.2 (by positivity)).trans hb)

theorem quinticCorrection_abs {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    |quinticCorrection T r| ≤ (28/5)*(2*Real.pi)^4 * (probeDiagonalMass T)^2 * r^5 := by
  let c := probeDiagonalMass T ^ 2 * (28*(2*Real.pi)^4)
  have hc : Continuous (fun u : ℝ => c * u^4) := by fun_prop
  rw [quinticCorrection_eq,← Real.norm_eq_abs]
  apply le_trans (b := ∫ u in (0:ℝ)..r, c * u^4)
  · apply intervalIntegral.norm_integral_le_of_norm_le hr _ (hc.intervalIntegrable _ _)
    refine ae_of_all _ fun u hu => ?_
    rw [Real.norm_eq_abs]
    exact (fourthDensity_abs ht hu.1.le).trans_eq (by unfold c; ring)
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  unfold c
  apply le_of_eq
  ring

theorem quinticCorrection_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => quinticCorrection T r) atTop
      (𝓝 (12*sineGapMass (2*r) - 32*sineGapMass r - sineGapMass (4*r))) := by
  have h := (((primeProbeEnergy_tendsto hr.le).const_mul 32).sub
    ((primeProbeEnergy_tendsto (show 0 ≤ 2*r by positivity)).const_mul 12)).add
    (primeProbeEnergy_tendsto (show 0 ≤ 4*r by positivity))
  have hl := h.sub ((probeDiagonalMass_tendsto_one.pow 2).const_mul (12*r))
  rw [show 32*(r-sineGapMass r) - 12*(2*r-sineGapMass (2*r)) + (4*r-sineGapMass (4*r)) -
    12*r*1^2 = 12*sineGapMass (2*r) - 32*sineGapMass r - sineGapMass (4*r) by ring] at hl
  exact hl

/-- Mass at a zero gap never enters these shells. -/
def shellShortfall (T r : ℝ) :=
  21 * positiveGapMass T r - 11 * (positiveGapMass T (2*r) - positiveGapMass T r) +
    (positiveGapMass T (4*r) - positiveGapMass T (2*r)) + quinticCorrection T r

theorem shellShortfall_transfer {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => shellShortfall T r - third sharpSignedTrace T r) atTop (𝓝 0) := by
  have h (u : ℝ) (hu : 0 < u) := fixed_gap_error_sub_primeProbeTrace hu
  have h1 := (((h r hr).const_mul 32).sub ((h (2*r) (by positivity)).const_mul 12)).add
    (h (4*r) (by positivity))
  have h2 := h1.add (quinticCorrection_limit hr)
  have h3 := h2.sub_const (12*sineGapMass (2*r) - 32*sineGapMass r - sineGapMass (4*r))
  simp only [mul_zero,add_zero,zero_add,sub_self] at h3
  apply h3.congr
  intro T
  unfold shellShortfall third sharpSignedTrace
  ring

theorem positiveGapPCC_iff_shellShortfall : PositiveGapPCC ↔ Upper shellShortfall :=
  positiveGapPCC_iff_sharpThird.trans (upper_congr fun _ hr => shellShortfall_transfer hr).symm

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.quinticCorrection_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quinticCorrection_abs
/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.positiveGapPCC_iff_shellShortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_shellShortfall

end RiemannResearch.Analysis.MontgomeryPrimeTrace
