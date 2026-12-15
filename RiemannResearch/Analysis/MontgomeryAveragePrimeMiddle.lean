import RiemannResearch.Analysis.MontgomeryPrimeMiddleComparison
import RiemannResearch.Analysis.MontgomeryPrimePairDeterminant
import RiemannResearch.Analysis.MontgomeryPrimeFourthResponse
import RiemannResearch.Analysis.MontgomeryPrimeProbeCesaro
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.MontgomeryPrimeLogFourier
import RiemannResearch.Analysis.MontgomeryMiddleAverage
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# Integrating the signed prime comparison

A compact integral of the actual finite determinant tends to the middle
integral. The near-zero comparison is uniform even for arbitrarily small
widths. Every estimate uses the actual height-dependent intensity.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap ActualZeroOrdinate

def averagePrimeMiddle (T r : ℝ) := ∫ u in (0:ℝ)..r, middlePrime T u

theorem middlePrime_continuous (T : ℝ) : Continuous (middlePrime T) := by
  rw [funext (middlePrime_eq T)]
  have hc := continuous_primeProbeEnergy_width T
  fun_prop

theorem averagePrimeMiddle_tendsto {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => averagePrimeMiddle T r) atTop (𝓝 (modelIntegral r)) := by
  have hv : Tendsto (fun T => copyIntensity T) atTop (𝓝 1) := tendsto_count_div_mainTerm
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2*r)
  · exact Eventually.of_forall fun T => (middlePrime_continuous T).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (1:ℝ),
      (hv.pow 2).eventually_le_const (by norm_num : (1:ℝ)^2 < 2)] with T ht hν
    apply Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hr.le] at hu
    obtain ⟨hl,hh⟩ := middlePrime_bounds ht hu.1.le
    rw [Real.norm_eq_abs,abs_of_nonneg hl]
    exact hh.trans (mul_le_mul hν hu.2 hu.1.le (by norm_num))
  · exact intervalIntegrable_const
  · apply Eventually.of_forall
    intro u hu
    rw [uIoc_of_le hr.le] at hu
    exact middlePrime_tendsto hu.1

theorem primePairDeterminant_quadratic {T u : ℝ} (ht : 1 < T) (hu : 0 ≤ u) :
    primePairDeterminant T u ≤ probeDiagonalMass T^2 * (2*Real.pi^2*u^2) := by
  rw [primePairDeterminant_eq_sum,← logAtom_sum,pow_two,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (logAtom_nonneg ht n) (logAtom_nonneg ht m))
  have h := pow_le_pow_left₀ (abs_nonneg _) (logAngle_phase ht hu hn hm) 2
  rw [sq_abs] at h
  change 1-Real.cos (u*(logAngle T n-logAngle T m)) ≤ _
  linarith only [h,Real.one_sub_sq_div_two_le_cos (x := u*(logAngle T n-logAngle T m))]

theorem middlePrime_cubic {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    middlePrime T r ≤ copyIntensity T^2 * (8*Real.pi^2*r^3) := by
  have hc : Continuous (primePairDeterminant T) := by
    unfold primePairDeterminant primeFourierProbe
    fun_prop
  unfold middlePrime
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  by_cases h : probeDiagonalMass T = 0
  · rw [h,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero]
    positivity
  apply (div_le_iff₀ (sq_pos_of_ne_zero h)).mpr
  have hi := intervalIntegral.integral_mono_on (μ := volume) (show r ≤ 2*r by linarith)
    (hc.intervalIntegrable r (2*r)) (g := fun _ => probeDiagonalMass T^2 * (2*Real.pi^2*(2*r)^2))
    intervalIntegrable_const (fun u hu =>
      (primePairDeterminant_quadratic ht (hr.trans hu.1)).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hr.trans hu.1) hu.2 2) (by positivity)) (sq_nonneg _)))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  exact hi.trans_eq (by ring)

theorem averagePrimeMiddle_square {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    averagePrimeMiddle T r ≤ copyIntensity T^2*r^2/2 := by
  have hc : Continuous (fun u : ℝ => copyIntensity T^2*u) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hr
    ((middlePrime_continuous T).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) fun u hu => (middlePrime_bounds ht hu.1).2
  rw [intervalIntegral.integral_const_mul,integral_id] at hi
  exact hi.trans_eq (by ring)

theorem averagePrimeMiddle_quartic {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    averagePrimeMiddle T r ≤ 2*Real.pi^2*copyIntensity T^2*r^4 := by
  have hc : Continuous (fun u : ℝ => copyIntensity T^2*(8*Real.pi^2*u^3)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hr
    ((middlePrime_continuous T).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) fun u hu => middlePrime_cubic ht hu.1
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow] at hi
  norm_num at hi
  exact hi.trans_eq (by ring)

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.averagePrimeMiddle_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms averagePrimeMiddle_tendsto

end RiemannResearch.Analysis.MontgomeryPrimeTrace
