import RiemannResearch.Analysis.MellinSampleArch
import RiemannResearch.Analysis.MellinSampleFormula
import RiemannResearch.Analysis.MellinSampleWeil
import RiemannResearch.Analysis.MellinSampleNormalization
import RiemannResearch.Analysis.MellinSampleGaussian
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.RH.WeilCutoffArchimedeanConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential error in the Gaussian signed average

Source: *Mellin sampling at zeta ordinates*, page 5. A finite rectangular
shift removes all poles from the contour. Discarding the two tails incurs
an exponential loss in the rate, sufficient for the signed estimate.
-/
noncomputable section
open Filter Set MeasureTheory Complex Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MellinSampleGaussian

def tailCost (t : ℝ) := (1 / (1 + t ^ 2)) * |EF.gammaBracket t|

theorem cost_integrable : Integrable tailCost :=
  RH.WeilExplicitFormula.integrable_gammaBracket_majorant 1 one_pos.le

theorem norm_real_integrand (R x t : ℝ) :
    ‖integrand R x t‖ = Real.exp (-((t-R)^2)/(2*R)) * |EF.gammaBracket t| := by
  have h : I * (t:ℂ) * (x:ℂ) - ((t:ℂ)-R)^2 / (2*R) =
      ((-((t-R)^2)/(2*R):ℝ):ℂ) + ((t*x:ℝ):ℂ)*I := by push_cast; ring
  rw [integrand, arch_real, norm_mul, norm_exp, Complex.norm_real, Real.norm_eq_abs, h]
  simp only [Complex.add_re, ofReal_re, Complex.mul_re, ofReal_im, I_re,
    mul_zero, zero_mul, sub_zero, add_zero]

theorem poly_cost {R t : ℝ} (hR : 1 ≤ R) :
    (1+t^2) * Real.exp (-((t-R)^2)/(2*R)) ≤
      10 * R^2 * Real.exp (-((t-R)^2)/(4*R)) := by
  have hp : 0 < R := by linarith
  have hh := Real.add_one_le_exp ((t-R)^2/(4*R))
  have hu : 1+t^2 ≤ 10 * R^2 * Real.exp ((t-R)^2/(4*R)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 10*R^2))
    field_simp
    nlinarith [sq_nonneg (t - 2*R), mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (t-R))]
  apply (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add]
  exact le_of_eq (by congr 2; ring)


theorem norm_majorant {R : ℝ} (hR : 1 ≤ R) (x t : ℝ) :
    ‖integrand R x t‖ ≤
      (10 * R^2 * Real.exp (-((t-R)^2)/(4*R))) * tailCost t := by
  rw [norm_real_integrand, tailCost, ← mul_assoc, mul_one_div]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact poly_cost hR)) (abs_nonneg _)

theorem integral_split {R : ℝ} (hR : 1 ≤ R) (x : ℝ)
    (hf : Integrable (fun t : ℝ => integrand R x t)) :
    ‖(∫ t : ℝ, integrand R x t) - middle R x‖ ≤
      10 * R^2 * Real.exp (-R/16) * ∫ t, tailCost t := by
  have hp : 0 < R := by linarith
  let f (t : ℝ) := integrand R x t
  let E := Ioc (R/2) (3*R/2)
  have hn (t : ℝ) : 0 ≤ tailCost t := by unfold tailCost; positivity
  have hi := hf.indicator (show MeasurableSet E from measurableSet_Ioc)
  have hmid : middle R x = ∫ t, E.indicator f t := by
    rw [middle, intervalIntegral.integral_of_le (by linarith : R/2 ≤ 3*R/2),
      integral_indicator measurableSet_Ioc]
  rw [hmid, ← integral_sub hf hi, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (cost_integrable.const_mul _)
  apply ae_of_all
  intro t
  by_cases he : t ∈ E
  · rw [indicator_of_mem he, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (hn t)
  · rw [indicator_of_notMem he, sub_zero]
    have hb : R/2 ≤ |t-R| := by
      by_contra! hl
      rw [abs_lt] at hl
      exact he ⟨by linarith,by linarith⟩
    have hq := pow_le_pow_left₀ (by positivity) hb 2
    rw [sq_abs] at hq
    apply (norm_majorant hR x t).trans
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by positivity)) (hn t)
    field_simp
    nlinarith

theorem integral_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 4 ≤ R → ∀ x : ℝ, 12 ≤ x →
      ‖∫ t : ℝ, integrand R x t‖ ≤ K * Real.exp (-R/32) := by
  obtain ⟨C,hC,h⟩ := middle_bound
  let M := ∫ t, tailCost t
  have hm : 0 ≤ M := integral_nonneg (fun t => by unfold tailCost; positivity)
  refine ⟨(10*M+C)*4096, by positivity, ?_⟩
  intro R hR x hx
  have hp : 0 < R := by linarith
  by_cases hf : Integrable (fun t : ℝ => integrand R x t)
  case neg =>
    rw [integral_undef hf, norm_zero]
    positivity
  have hs := integral_split (by linarith : 1 ≤ R) x hf
  have hd : R^2 * Real.exp (-R/16) ≤ 4096 * Real.exp (-R/32) := by
    have he : R^2 ≤ 4096 * Real.exp (R/32) := by
      rw [show R/32 = R/64 + R/64 by ring, Real.exp_add]
      nlinarith [Real.add_one_le_exp (R/64)]
    apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
    rw [mul_assoc, ← Real.exp_add, show R/32 + -R/16 = -R/32 by ring]
  have hu := (h R hR x hx).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith : -R/8 ≤ -R/16)) (by positivity))
  have ht := norm_sub_norm_le (∫ t : ℝ, integrand R x t) (middle R x)
  change _ ≤ 10 * R^2 * Real.exp (-R/16) * M at hs
  linarith only [ht, hs, hu, mul_le_mul_of_nonneg_left hd (show 0 ≤ 10*M+C by positivity)]


theorem gamma_decay :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 4 ≤ R → ∀ y : Reading,
      |gammaPacket R y| ≤ K * (prefactor R * Real.exp (-R/32)) := by
  obtain ⟨K,hK,h⟩ := integral_bound
  refine ⟨K,hK,?_⟩
  intro R hR y
  have hp : 0 < R := by linarith
  have hf := prefactor_pos hp
  have hz (t : ℝ) : paperFT (packet R (phase y)) t * (EF.gammaBracket t : ℂ) =
      (prefactor R : ℂ) * integrand R (phase y) t := by
    rw [packet_transform hp, integrand, arch_real, mul_assoc]
  have hu : ‖(1/(2*Real.pi):ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  unfold gammaPacket
  simp_rw [hz]
  rw [integral_const_mul]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf]
  apply (mul_le_of_le_one_left (by positivity) hu).trans
  exact (mul_le_mul_of_nonneg_left (h R hR _ (phase_lower y)) hf.le).trans_eq (by ring)

theorem paired_decay (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 4 ≤ R → ∀ y : Reading,
      |pairedSeries R y| ≤ K * Real.exp (-R/32) +
        2 * Real.sqrt R * ∑' n, primeTerm R y n := by
  obtain ⟨K,hK,hg⟩ := gamma_decay
  have hp : 0 < poleConstant := Real.exp_pos _
  refine ⟨2 * poleConstant + K, by positivity, ?_⟩
  intro R hR y
  have hr : 0 < R := by linarith
  have hf := prefactor_pos hr
  have hu := abs_sub_le (prefactor R * pairedSeries R y) (gammaPacket R y) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_pos hf] at hu
  have hpr : 0 ≤ ∑' n, primeTerm R y n := tsum_nonneg (term_pos R y)
  have he := Real.exp_le_exp.mpr (by linarith : -R/2 ≤ -R/32)
  apply le_of_mul_le_mul_left _ hf
  linarith only [hu, archimedean_remainder rh (by linarith : 1 ≤ R) y, hg R hR y,
    mul_le_mul_of_nonneg_right (prefactor_sqrt hr) hpr,
    mul_le_mul_of_nonneg_left he (show 0 ≤ prefactor R * poleConstant by positivity)]


open ArithmeticFunction

/-- A single prime power suffices to absorb a contour error with rate 1/32
into the *absolute* prime sum. The term is still exponentially small. -/
theorem prime_witness :
    ∃ a : ℝ, 0 < a ∧ ∀ R : ℝ, 1 ≤ R → ∀ y : Reading,
      a * Real.exp (-R/32) ≤ ∑' n, primeTerm R y n := by
  have hn : IsPrimePow (262144:ℕ) :=
    (isPrimePow_nat_iff _).mpr ⟨2,18,Nat.prime_two,by decide,by decide⟩
  have hΛ : 0 < vonMangoldt 262144 :=
    lt_of_le_of_ne vonMangoldt_nonneg (Ne.symm (vonMangoldt_ne_zero_iff.mpr hn))
  refine ⟨vonMangoldt 262144 / Real.sqrt (262144:ℕ), by positivity, ?_⟩
  intro R hR y
  have hs := (series_bound hR y.property).1.le_tsum 262144 (fun n _ => term_pos R y n)
  apply le_trans _ hs
  rw [primeTerm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  obtain ⟨hl,hu⟩ := shift_bounds
  have hm : (262144:ℝ) ≤ shift + y := by linarith [y.property.1]
  have hp := Real.log_le_log (show (0:ℝ) < 262144 by norm_num) hm
  have he := Real.log_le_sub_one_of_pos
    (show (0:ℝ) < (shift + y) / 262144 by exact div_pos (by linarith) (by norm_num))
  rw [Real.log_div (by linarith : shift+(y:ℝ) ≠ 0) (by norm_num)] at he
  have hd : (Real.log 262144 - phase y)^2 ≤ 1/16 := by
    unfold phase
    have hb : Real.log (shift + y) - Real.log 262144 ≤ 1/4 := by linarith [y.property.2]
    nlinarith
  norm_num only [Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ R by linarith)]

theorem envelope_of_rh (rh : RiemannHypothesis) : GuinandWeilEnvelope := by
  obtain ⟨K,hK,h⟩ := paired_decay rh
  obtain ⟨a,ha,hm⟩ := prime_witness
  have hc := div_nonneg hK ha.le
  refine ⟨K/a + 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ)] with R hR y
  refine ⟨R/2,∅,le_rfl,by linarith,by simp,?_⟩
  apply (h R hR y).trans
  rw [Finset.sum_empty, add_zero]
  have hr : 1 ≤ R := by linarith
  have hp := Real.log_nonneg hr
  have hq : 0 < R := by linarith
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  have hpr : 0 ≤ ∑' n, primeTerm R y n := tsum_nonneg (term_pos R y)
  have hsr : 1 ≤ Real.sqrt R := by nlinarith [Real.sq_sqrt hq.le, Real.sqrt_nonneg R]
  have ht := mul_le_mul_of_nonneg_left (hm R hr y) hc
  rw [← mul_assoc,div_mul_cancel₀ _ ha.ne'] at ht
  linarith only [ht, mul_le_mul_of_nonneg_right hsr (mul_nonneg hc hpr)]


open ThreePrimeFirstGap

/-- The positive-ordinate packet estimate follows under RH without an
explicit-formula, contour-shift, simplicity or correlation hypothesis. -/
theorem actual_formula_bound (rh : RiemannHypothesis) : ActualGaussianFormulaBound :=
  bound_of_envelope MellinSamplePositive.label_positive MellinSamplePositive.exp_label_sum
    (envelope_of_rh rh)

theorem actual_comparison_of_rh (rh : RiemannHypothesis) :
    GaussianComparison ordinate :=
  actual_comparison (actual_formula_bound rh)

theorem actual_signed_of_rh (rh : RiemannHypothesis) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧
      ∀ᶠ R : ℝ in atTop, ∀ (μ ν : Measure Reading),
        IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        |average ordinate R (fun t => readingMean μ t - readingMean ν t)| ≤
          K * Real.exp (-c * R) :=
  actual_signed_average_decay (actual_formula_bound rh)

end RiemannResearch.Analysis.MellinSampleGaussian
