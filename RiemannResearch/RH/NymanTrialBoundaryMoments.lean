import RiemannResearch.RH.NymanFiniteTrialResidual
import RiemannResearch.RH.BurnolNymanHardyRange
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Physical moments of a finite Nyman trial

Every logarithmic moment below the analytic order at a critical zero vanishes.
The finite fractional-part sum supplies exponential domination for
differentiation even on the critical line.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman

/-- A finite dictionary, its coefficients and its legal parameters. -/
structure CostTrial (ι : Type*) where
  support : Finset ι
  coeff : ι → ℂ
  param : ι → ℝ
  legal : ∀ i ∈ support, param i ∈ Ioo (0 : ℝ) 1

namespace CostTrial
variable {ι : Type*} (x : CostTrial ι)

def vector : Hilbert := ∑ i ∈ x.support, x.coeff i • generator (x.param i)
def mass : ℝ := 1 + ∑ i ∈ x.support, ‖x.coeff i‖
def excess : ℝ := ‖closedSpace.starProjection unitVector - x.vector‖^2
def amplitude (t : ℝ) : ℂ :=
  ∑ i ∈ x.support, x.coeff i * generatorFunction (x.param i) (Real.exp (-t))

theorem one_le_mass : 1 ≤ x.mass := by simp only [mass, le_add_iff_nonneg_right]; positivity

theorem amplitude_measurable : Measurable x.amplitude := by
  unfold amplitude
  exact Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul ((generatorFunction_measurable _).comp (by fun_prop))

theorem amplitude_bound (t : ℝ) : ‖x.amplitude t‖ ≤ x.mass := by
  calc
    _ ≤ ∑ i ∈ x.support, ‖x.coeff i * generatorFunction (x.param i) (Real.exp (-t))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ x.support, ‖x.coeff i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (generatorFunction_norm_le_one_of_mem_Icc
        ⟨(x.legal i hi).1.le, (x.legal i hi).2.le⟩ _)
    _ ≤ _ := by simp [mass]

theorem lift_ae :
    ⇑(logImage x.vector) =ᵐ[halfLineMeasure] fun t => (Real.exp (-t / 2) : ℂ) * x.amplitude t := by
  simpa only [← logIsometry_apply, amplitude] using log_rep x.vector (finiteTrial_sum_ae _ _ _)

end CostTrial

private def momentIntegrand (g : ℝ → ℂ) (j : ℕ) (s : ℂ) (t : ℝ) :=
  (-(t : ℂ))^j * Complex.exp (-(s * t)) * g t

private def moment (g : ℝ → ℂ) (j : ℕ) (s : ℂ) :=
  ∫ t, momentIntegrand g j s t ∂halfLineMeasure

private theorem moment_norm {g : ℝ → ℂ} {A : ℝ} (hg : ∀ t, ‖g t‖ ≤ A)
    (j : ℕ) {b : ℝ} {s : ℂ} (hs : b ≤ s.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖momentIntegrand g j s t‖ ≤ t ^ j * Real.exp (-b*t) * A := by
  simp only [momentIntegrand, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht, Complex.norm_exp, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  gcongr
  · nlinarith [mul_le_mul_of_nonneg_right hs ht]
  · exact hg t

private theorem majorant_integrable (A : ℝ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ => t^j * Real.exp (-b*t) * A) halfLineMeasure := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) one_pos hb
  simpa only [Real.rpow_natCast, Real.rpow_one] using h.mul_const A

private theorem moment_integrable {g : ℝ → ℂ} (hm : Measurable g) {A : ℝ} (hg : ∀ t, ‖g t‖ ≤ A)
    (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (momentIntegrand g j s) halfLineMeasure := by
  apply (majorant_integrable A j hs).mono' (by unfold momentIntegrand; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact moment_norm hg j le_rfl (le_of_lt ht)

theorem CostTrial.power_integrable {ι : Type*} (x : CostTrial ι) (j : ℕ)
    {ρ : ℂ} (hr : 0 < ρ.re) (W : ℝ) :
    Integrable (fun t : ℝ => ((t/W : ℝ) : ℂ)^j * Complex.exp (-(ρ*t)) * x.amplitude t)
      halfLineMeasure := by
  apply ((moment_integrable x.amplitude_measurable x.amplitude_bound j hr).const_mul
    (((-1:ℂ)/(W : ℂ))^j)).congr
  exact .of_forall fun t => by
    change ((-1:ℂ)/(W:ℂ))^j * ((-(t:ℂ))^j * Complex.exp (-(ρ*t)) * x.amplitude t) = _
    calc
      _ = (((-1:ℂ)/(W:ℂ)) * (-(t:ℂ)))^j * Complex.exp (-(ρ*t)) * x.amplitude t := by
        rw [mul_pow]
        ring
      _ = _ := by rw [show ((-1:ℂ)/(W:ℂ)) * (-(t:ℂ)) = ((t/W:ℝ):ℂ) by push_cast; ring]

private theorem derivative_moment {g : ℝ → ℂ} (hm : Measurable g) {A : ℝ}
    (hg : ∀ t, ‖g t‖ ≤ A) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (moment g j) (moment g (j+1) s) s := by
  let b := s.re / 2
  let U : Set ℂ := {z | b < z.re}
  have hb : 0 < b := by dsimp [b]; positivity
  have hU : U ∈ 𝓝 s := Complex.continuous_re.continuousAt (Ioi_mem_nhds (by dsimp [b]; linarith))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := momentIntegrand g j)
    (F' := momentIntegrand g (j+1)) hU _ (moment_integrable hm hg j hs)
    (moment_integrable hm hg (j+1) hs).1 _ (majorant_integrable A (j+1) hb) _).2
  · exact .of_forall fun z => by unfold momentIntegrand; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    exact moment_norm hg (j+1) (le_of_lt hz) (le_of_lt ht)
  · exact .of_forall fun t z _ => by
      convert (((((hasDerivAt_id' z).mul_const (t : ℂ)).neg.cexp).const_mul
        ((-(t : ℂ))^j)).mul_const (g t)) using 1 <;>
        first | rfl | (simp only [momentIntegrand, pow_succ, Pi.neg_apply, Pi.mul_apply, id_eq]; ring)

private theorem iterated_moment {g : ℝ → ℂ} (hm : Measurable g) {A : ℝ}
    (hg : ∀ t, ‖g t‖ ≤ A) (j : ℕ) {s : ℂ} (hs : 0 < s.re) :
    iteratedDeriv j (moment g 0) s = moment g j s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv j (moment g 0) =ᶠ[𝓝 s] moment g j := by
      filter_upwards [Complex.continuous_re.continuousAt (Ioi_mem_nhds hs)] with z hz
      exact ih hz
    exact he.deriv_eq.trans (derivative_moment hm hg j hs).deriv

private def genAmplitude (a t : ℝ) := generatorFunction a (Real.exp (-t))

private theorem generator_moment_base (a : ℝ) (s : ℂ) :
    moment (genAmplitude a) 0 s = intervalMellin (generator a) s := by
  conv_rhs => rw [← sub_add_cancel s (1/2 : ℂ), ← logImage_laplace]
  have ha := log_rep (generator a) (generator_ae a)
  rw [logIsometry_apply] at ha
  unfold moment laplaceTransform
  apply integral_congr_ae
  filter_upwards [ha] with t ht
  rw [ht]
  simp only [momentIntegrand, genAmplitude, pow_zero, one_mul, ← mul_assoc, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem gen_moment_zero {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {ρ : ℂ} (hr : ρ.re = 1/2) {j m : ℕ} (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ)
    (hj : j < m) : moment (genAmplitude a) j ρ = 0 := by
  have hp : 0 < ρ.re := by rw [hr]; norm_num
  have hu : ρ.re < 1 := by rw [hr]; norm_num
  have hg : ∀ t, ‖genAmplitude a t‖ ≤ 1 :=
    fun t => generatorFunction_norm_le_one_of_mem_Icc ⟨ha.1.le,ha.2.le⟩ _
  rw [← iterated_moment (g := genAmplitude a) ((generatorFunction_measurable a).comp (by fun_prop)) hg j hp,
    funext (generator_moment_base a)]
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (generator_mellin_analytic ha hp)).mp _ j hj
  rwa [generator_mellin_order_strip ha hp hu]

/-- The full polynomial moments of a finite legal trial vanish to the
actual analytic order. No interior evaluation at the boundary is used. -/
theorem CostTrial.vanishing_moment {ι : Type*} (x : CostTrial ι) {ρ : ℂ} (hr : ρ.re = 1/2)
    {j m : ℕ} (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ) (hj : j < m) :
    (∫ t : ℝ, (t : ℂ)^j * Complex.exp (-(ρ*t)) * x.amplitude t ∂halfLineMeasure) = 0 := by
  have hp : 0 < ρ.re := by rw [hr]; norm_num
  have h (i) (hi : i ∈ x.support) := moment_integrable
    ((generatorFunction_measurable (x.param i)).comp (by fun_prop))
    (g := genAmplitude (x.param i))
    (fun t => generatorFunction_norm_le_one_of_mem_Icc ⟨(x.legal i hi).1.le,(x.legal i hi).2.le⟩ _) j hp
  have he (t : ℝ) : (t : ℂ)^j * Complex.exp (-(ρ*t)) * x.amplitude t =
      ∑ i ∈ x.support, ((-1 : ℂ)^j * x.coeff i) * momentIntegrand (genAmplitude (x.param i)) j ρ t := by
    simp only [CostTrial.amplitude, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [momentIntegrand, genAmplitude, neg_eq_neg_one_mul (t : ℂ), mul_pow]
    have hu : (-1 : ℂ)^j * (-1)^j = 1 := by rw [← mul_pow]; simp
    linear_combination (t : ℂ)^j * Complex.exp (-(ρ*t)) * x.coeff i *
      generatorFunction (x.param i) (Real.exp (-t)) * (-hu)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i hi => (h i hi).const_mul _)]
  apply Finset.sum_eq_zero
  intro i hi
  rw [integral_const_mul, ← moment, gen_moment_zero (x.legal i hi) hr hm hj, mul_zero]

end RiemannResearch.RH.Burnol.Volterra.NymanRange
