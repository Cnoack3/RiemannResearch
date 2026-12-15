import RiemannResearch.Analysis.MontgomeryFourthTaylor
import RiemannResearch.Analysis.MontgomeryPrimeQuinticContrast
import RiemannResearch.Analysis.MontgomeryPrimeLogMoments
import RiemannResearch.Analysis.MontgomeryPrimePairDeterminant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The leading coefficient at arbitrary shrinking widths

The normalization by r^5 is applied after subtracting the exact
finite prime mass. No lower bound for r in terms of T is required.
-/
noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter MeasureTheory
open scoped Topology

theorem quinticCorrection_taylor {T r : ℝ} (ht : 1 < T) (hr : 0 ≤ r) :
    |(28/5)*fourthLogMoment T*r^5 - quinticCorrection T r| ≤
      3 * probeDiagonalMass T ^ 2 * (2*Real.pi)^6 * r^7 := by
  have hD : Continuous (primePairDeterminant T) := by
    unfold primePairDeterminant primeFourierProbe
    fun_prop
  have hc : Continuous (fourthDensity T) := by unfold fourthDensity; fun_prop
  have hv : Continuous (fun u : ℝ => 28*fourthLogMoment T*u^4) := by fun_prop
  have hi : (28/5)*fourthLogMoment T*r^5 =
      ∫ u in (0:ℝ)..r, 28*fourthLogMoment T*u^4 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  let M := probeDiagonalMass T ^ 2 * (21*(2*Real.pi)^6)
  have hm : Continuous (fun u : ℝ => M*u^6) := by fun_prop
  rw [quinticCorrection_eq,hi,
    ← intervalIntegral.integral_sub (hv.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  apply le_trans (b := ∫ u in (0:ℝ)..r, M*u^6)
  · apply intervalIntegral.norm_integral_le_of_norm_le hr _ (hm.intervalIntegrable _ _)
    refine ae_of_all _ fun u hu => ?_
    rw [Real.norm_eq_abs]
    exact (fourthDensity_taylor ht hu.1.le).trans_eq (by unfold M; ring)
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  unfold M
  apply le_of_eq
  ring

theorem quinticCorrection_div_fifth {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    |quinticCorrection T r / r^5 - (28/5)*fourthLogMoment T| ≤
      3 * probeDiagonalMass T ^ 2 * (2*Real.pi)^6 * r^2 := by
  rw [abs_sub_comm,← mul_div_cancel_right₀ ((28/5)*fourthLogMoment T)
    (show r^5 ≠ 0 by positivity),← sub_div,abs_div,abs_of_pos (pow_pos hr 5)]
  apply (div_le_iff₀ (pow_pos hr 5)).mpr
  exact (quinticCorrection_taylor ht hr.le).trans_eq (by ring)

/-- This holds on every positive path to zero, even below the inverse
height. Only the arithmetic correction is evaluated here. -/
theorem shrinking_quintic_limit {r : ℝ → ℝ}
    (hr : ∀ᶠ T in atTop, 0 < r T) (hz : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun T => quinticCorrection T (r T) / (r T)^5) atTop
      (𝓝 (448 * Real.pi^4 / 75)) := by
  have hm := (((probeDiagonalMass_tendsto_one.pow 2).const_mul 3).mul_const
    ((2*Real.pi)^6)).mul (hz.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at hm
  have he : Tendsto (fun T => quinticCorrection T (r T) / (r T)^5 -
      (28/5)*fourthLogMoment T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hm
    filter_upwards [hr,eventually_gt_atTop (1:ℝ)] with T hp ht
    rw [Real.norm_eq_abs]
    exact quinticCorrection_div_fifth ht hp
  have hh := he.add (fourthLogMoment_limit.const_mul (28/5))
  rw [zero_add,show 28/5*((2*Real.pi)^4/15) = 448*Real.pi^4 / 75 by ring] at hh
  simpa only [sub_add_cancel] using hh

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.shrinking_quintic_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shrinking_quintic_limit

end RiemannResearch.Analysis.MontgomeryPrimeTrace
