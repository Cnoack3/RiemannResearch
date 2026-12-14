import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Real

/-!
# Elementary reciprocal Gaussian integral

Source: user-provided argument for (6) of PRIME_RISE_GENERATING_FUNCTIONS.md.
We use t = x² and B = b². In these variables the integrating factor is
exp(2√A b) and the substitution in the derivative is x ↦ b/(√A x).
-/

namespace ReciprocalGaussian

private def g (A b x : ℝ) := Real.exp (-A*x^2 - (b/x)^2)

private def J (A b : ℝ) := ∫ x in Ioi (0:ℝ), g A b x

private theorem g_bound (A b x : ℝ) :
    ‖g A b x‖ ≤ Real.exp (-A*x^2) := by
  rw [g,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact sub_le_self _ (sq_nonneg _)

private theorem g_meas (A b : ℝ) :
    AEStronglyMeasurable (g A b) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro x hx
  have hx' : x ≠ 0 := ne_of_gt hx
  unfold g
  fun_prop

private theorem g_int {A : ℝ} (hA : 0 < A) (b : ℝ) :
    IntegrableOn (g A b) (Ioi 0) :=
  (integrable_exp_neg_mul_sq hA).integrableOn.mono' (g_meas A b)
    (Eventually.of_forall (g_bound A b))

private theorem g_deriv (A b x : ℝ) :
    HasDerivAt (fun y => g A y x) ((-2*b/x^2)*g A b x) b := by
  unfold g
  convert! (((((hasDerivAt_id' b).div_const x).pow 2).const_sub (-A*x^2)).exp) using 1
  simp only [Pi.pow_apply]
  ring

private theorem g_majorant {b y x : ℝ} (A : ℝ) (hb : 0 < b) (hy : b / 2 < y)
    (hx : 0 < x) :
    ‖(-2*y/x^2)*g A y x‖ ≤ 4/b * Real.exp (-A*x^2) := by
  have hy' : 0 < y := by linarith
  rw [norm_mul,Real.norm_eq_abs,abs_of_neg (by
    exact div_neg_of_neg_of_pos (by linarith) (by positivity) : -2*y/x^2 < 0),
    g,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_sub]
  have he : (y/x)^2 ≤ Real.exp ((y/x)^2) :=
    le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)
  calc
    _ = (2/y * Real.exp (-A*x^2)) * ((y/x)^2 / Real.exp ((y/x)^2)) := by
      field_simp
    _ ≤ 2/y * Real.exp (-A*x^2) :=
      mul_le_of_le_one_right (by positivity) ((div_le_one (Real.exp_pos _)).mpr he)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ hy' hb).mpr (by linarith)) (Real.exp_pos _).le

private theorem reciprocal {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    (∫ x in Ioi (0:ℝ), (-2*b/x^2)*g A b x) = -2*√A*J A b := by
  have ha := Real.sqrt_pos.mpr hA
  have ht := integral_comp_rpow_Ioi (fun x => g A b (b / √A * x))
    (show (-1:ℝ) ≠ 0 by norm_num)
  rw [integral_comp_mul_left_Ioi _ _ (div_pos hb ha),mul_zero,smul_eq_mul] at ht
  calc
    _ = (-2*b) * ∫ x in Ioi (0:ℝ),
        (|(-1:ℝ)| * x^((-1:ℝ)-1)) • g A b (b / √A * x^(-1:ℝ)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := hx
      dsimp only
      rw [smul_eq_mul,show (-1:ℝ)-1 = -(2:ℝ) by norm_num,
        Real.rpow_neg hx'.le,Real.rpow_neg_one,Real.rpow_two,abs_neg,abs_one]
      have hg : g A b (b / √A * x⁻¹) = g A b x := by
        unfold g
        congr 1
        conv_lhs => lhs; rw [mul_pow,div_pow,Real.sq_sqrt hA.le]
        rw [show b / (b / √A * x⁻¹) = √A*x by field_simp,
          mul_pow (√A),Real.sq_sqrt hA.le]
        field_simp
        ring
      rw [hg]
      ring
    _ = _ := by rw [ht]; unfold J; field_simp

private theorem J_deriv {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    HasDerivAt (J A) (-2*√A*J A b) b := by
  rw [← reciprocal hA hb]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := g A) (F' := fun y x => (-2*y/x^2)*g A y x)
    (Ioi_mem_nhds (show b / 2 < b by linarith))
    (Eventually.of_forall (g_meas A)) (g_int hA b) ?_ ?_
    ((integrable_exp_neg_mul_sq hA).integrableOn.const_mul (4/b))
    (Eventually.of_forall (fun x y _ => g_deriv A y x))).2
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    have : x ^ 2 ≠ 0 := pow_ne_zero _ hx'
    unfold g
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact fun y hy => g_majorant A hb hy hx

private theorem J_eval {A b : ℝ} (hA : 0 < A) (hb : 0 ≤ b) :
    J A b = √(π/A)/2 * Real.exp (-(2*√A*b)) := by
  rcases eq_or_lt_of_le hb with rfl | hb
  · simpa [J, g] using integral_gaussian_Ioi A
  · let F := fun y => Real.exp (2*√A*y) * J A y
    have hc : Continuous (J A) := by
      refine continuous_of_dominated (g_meas A)
        (fun y => Eventually.of_forall (g_bound A y))
        (integrable_exp_neg_mul_sq hA).integrableOn ?_
      exact Eventually.of_forall fun x => continuous_iff_continuousAt.mpr
        fun y => (g_deriv A y x).continuousAt
    have hd (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : HasDerivAt F 0 y := by
      convert! (((hasDerivAt_id' y).const_mul (2*√A)).exp.mul (J_deriv hA hy)) using 1
      ring
    have he : EqOn F (fun _ => F b) (Ioi (0:ℝ)) := by
      intro x hx
      refine (convex_Ioi (0:ℝ)).is_const_of_fderivWithin_eq_zero
        (𝕜 := ℝ) (f := F) (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => ?_) hx hb
      rw [fderivWithin_of_isOpen isOpen_Ioi hy,(hd y hy).hasFDerivAt.fderiv]
      simp
    have hz : F 0 = F b := he.closure (by unfold F; fun_prop) continuous_const
      (by simp [closure_Ioi])
    have h0 : F 0 = √(π/A)/2 := by
      simpa [F,J,g] using integral_gaussian_Ioi A
    rw [← h0,hz,Real.exp_neg]
    unfold F
    field_simp


private def q (b : ℝ) (A : ℂ) (x : ℝ) :=
  Complex.exp (-A * ((x^2 : ℝ) : ℂ) - (((b/x)^2 : ℝ) : ℂ))

private theorem q_norm (b : ℝ) (A : ℂ) (x : ℝ) :
    ‖q b A x‖ = g A.re b x := by
  simp only [q,g,Complex.norm_exp,Complex.sub_re,Complex.mul_re,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

private theorem q_meas (b : ℝ) (A : ℂ) :
    AEStronglyMeasurable (q b A) (volume.restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro x hx
  have hx' : x ≠ 0 := ne_of_gt hx
  unfold q
  fun_prop

private theorem q_analytic (b : ℝ) :
    AnalyticOnNhd ℂ (fun A => ∫ x in Ioi 0, q b A x) {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro A hA
  change 0 < A.re at hA
  have hI : IntegrableOn (q b A) (Ioi 0) :=
    (g_int hA b).mono' (q_meas b A) (Eventually.of_forall fun x => (q_norm b A x).le)
  have hdom : IntegrableOn (fun x : ℝ => x^2 * Real.exp (-(A.re/2)*x^2)) (Ioi 0) := by
    simpa only [Real.rpow_two] using integrableOn_rpow_mul_exp_neg_mul_sq
      (half_pos hA) (show (-1:ℝ) < 2 by norm_num)
  have hU : {z : ℂ | A.re/2 < z.re} ∈ 𝓝 A :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hA)
  apply DifferentiableAt.differentiableWithinAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := q b) (F' := fun z x => q b z x * -((x^2 : ℝ) : ℂ))
    hU (Eventually.of_forall (q_meas b)) hI ?_ ?_ hdom ?_).2.differentiableAt
  · have hc : Continuous (fun x : ℝ => -((x^2 : ℝ) : ℂ)) := by fun_prop
    exact (q_meas b A).mul hc.aestronglyMeasurable
  · filter_upwards with x z hz
    change A.re / 2 < z.re at hz
    rw [norm_mul,q_norm,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    exact (sub_le_self _ (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg hz.le) (sq_nonneg _))
  · filter_upwards with x z _
    unfold q
    simpa only [Pi.neg_apply,neg_mul,one_mul] using
      ((((hasDerivAt_id' z).neg.mul_const ((x^2 : ℝ) : ℂ)).sub_const
      (((b/x)^2 : ℝ) : ℂ)).cexp)

theorem positive_root {A : ℂ} (hA : 0 < A.re) : 0 < A.sqrt.re := by
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simp only [Complex.add_re,Complex.ofReal_re,one_mul,neg_mul,Complex.mul_re,
    Complex.ofReal_im,Complex.neg_re,Complex.I_re,mul_zero,neg_zero,zero_mul,sub_zero,
    add_zero,Real.sqrt_pos] <;> positivity

private theorem q_eval {A : ℂ} {b : ℝ} (hA : 0 < A.re) (hb : 0 ≤ b) :
    (∫ x in Ioi 0, q b A x) =
      (↑(√π) / A.sqrt / 2) * Complex.exp (-(2*A.sqrt*b)) := by
  let U := {z : ℂ | 0 < z.re}
  let H := fun z : ℂ => (↑(√π) / z.sqrt / 2) * Complex.exp (-(2*z.sqrt*b))
  have hh : AnalyticOnNhd ℂ H U := by
    intro z hz
    have hs : AnalyticAt ℂ Complex.sqrt z :=
      Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ (Or.inl hz)
    have hn : z.sqrt ≠ 0 := fun h => by
      have ht := positive_root (A := z) hz
      rw [h,Complex.zero_re] at ht
      exact lt_irrefl _ ht
    exact ((analyticAt_const.div hs hn).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).mul
      (((analyticAt_const.mul hs).mul analyticAt_const).neg.cexp)
  have hl : IsLinearMap ℝ Complex.re := ⟨Complex.reLm.map_add, Complex.reLm.map_smul⟩
  have hp : IsPreconnected U := (convex_halfSpace_gt hl 0).isPreconnected
  refine (q_analytic b).eqOn_of_preconnected_of_frequently_eq hh hp
    (z₀ := (1:ℂ)) (by simp) ?_ hA
  have ht : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    refine ⟨by simpa using hc, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact show (x:ℂ) ≠ 1 by exact_mod_cast (show (1:ℝ) < x from hx).ne'
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := lt_trans zero_lt_one hx
  have he : (x:ℂ).sqrt = ↑(√x) := by
    rw [Complex.sqrt_eq_real_add_ite]
    simp [Real.norm_of_nonneg hx'.le,add_self_div_two]
  have he' : q b x = fun y => (g x b y : ℂ) := by
    funext y
    simp only [q,g,Complex.ofReal_exp,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg]
  dsimp only [H]
  rw [he',integral_complex_ofReal,show (∫ y in Ioi 0, g x b y) = J x b from rfl,
    J_eval hx' hb,Real.sqrt_div Real.pi_pos.le,he]
  push_cast
  rfl


/-- Laplace integral on the right half-plane, in the variable b = √B. -/
theorem integral_sq {A : ℂ} {b : ℝ} (hA : 0 < A.re) (hb : 0 ≤ b) :
    (∫ t in Ioi (0:ℝ), Complex.exp (-A*t - ((b^2/t : ℝ) : ℂ)) / ↑(√t)) =
      (↑(√π) / A.sqrt) * Complex.exp (-(2*A.sqrt*b)) := by
  rw [← integral_comp_rpow_Ioi_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ = (2:ℂ) * ∫ x in Ioi 0, q b A x := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := hx
      dsimp only
      rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,Real.rpow_two,
        Real.sqrt_sq hx'.le,Complex.real_smul,q,div_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]
      have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx'.ne'
      field_simp
    _ = _ := by rw [q_eval hA hb]; ring

theorem scalar_transform {A : ℂ} {B : ℝ} (hA : 0 < A.re) (hB : 0 ≤ B) :
    (∫ t in Ioi (0:ℝ), Complex.exp (-A*t - ((B/t : ℝ) : ℂ)) / ↑(√t)) =
      (↑(√π) / A.sqrt) * Complex.exp (-(2*A.sqrt*↑(√B))) := by
  simpa only [Real.sq_sqrt hB] using integral_sq hA (Real.sqrt_nonneg B)

/-- Absolute integrability of the original scalar kernel, including B = 0. -/
theorem scalar_integrable {A : ℂ} {B : ℝ} (hA : 0 < A.re) (hB : 0 ≤ B) :
    IntegrableOn (fun t : ℝ => Complex.exp (-A*t - ((B/t : ℝ) : ℂ)) / ↑(√t))
      (Ioi 0) := by
  have hs : A.sqrt ≠ 0 := fun h => by
    have ht := positive_root hA
    rw [h, Complex.zero_re] at ht
    exact lt_irrefl _ ht
  have hp : (↑(√π) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hn := mul_ne_zero (div_ne_zero hp hs)
    (Complex.exp_ne_zero (-(2*A.sqrt*↑(√B))))
  by_contra h
  exact hn ((scalar_transform hA hB).symm.trans (integral_undef h))

private theorem real_integral_sq (A b : ℝ) :
    (∫ t in Ioi (0:ℝ), Real.exp (-A*t - b^2/t) / √t) = 2 * J A b := by
  rw [← integral_comp_rpow_Ioi_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [J, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  have hx0 : x ≠ 0 := hx'.ne'
  dsimp only
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    Real.sqrt_sq hx'.le, smul_eq_mul, g, div_pow]
  field_simp

/-- The original real scalar integral, including its Gaussian endpoint. -/
theorem real_scalar_transform {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    (∫ t in Ioi (0:ℝ), Real.exp (-A*t - B/t) / √t) =
      √(π/A) * Real.exp (-(2*√A*√B)) := by
  have he := real_integral_sq A (√B)
  rw [Real.sq_sqrt hB, J_eval hA (Real.sqrt_nonneg B)] at he
  calc
    _ = _ := he
    _ = _ := by ring

/-- The original B derivative. This composes the under-integral ODE J_deriv
with b = √B, and rewrites the actual integral by t = x². -/
theorem scalar_deriv_B {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (fun C : ℝ => ∫ t in Ioi (0:ℝ),
      Real.exp (-A*t - C/t) / √t)
      (-√(A/B) * (∫ t in Ioi (0:ℝ), Real.exp (-A*t - B/t) / √t)) B := by
  have hb : 0 < √B := Real.sqrt_pos.mpr hB
  have hb0 : √B ≠ 0 := hb.ne'
  have he : (fun C : ℝ => ∫ t in Ioi (0:ℝ),
      Real.exp (-A*t - C/t) / √t) =ᶠ[𝓝 B] (fun C => 2 * J A (√C)) := by
    filter_upwards [Ioi_mem_nhds hB] with C hC
    simpa only [Real.sq_sqrt hC.le] using real_integral_sq A (√C)
  have hi : (∫ t in Ioi (0:ℝ), Real.exp (-A*t - B/t) / √t) =
      2 * J A (√B) := by
    simpa only [Real.sq_sqrt hB.le] using real_integral_sq A (√B)
  have hd := ((J_deriv hA hb).comp B (Real.hasDerivAt_sqrt hB.ne')).const_mul 2
  rw [hi, Real.sqrt_div hA.le]
  convert! hd.congr_of_eventuallyEq he using 1 <;> ring

/-- The Gaussian normalization at B = 0 in the complex right half-plane. -/
theorem scalar_transform_zero {A : ℂ} (hA : 0 < A.re) :
    (∫ t in Ioi (0:ℝ), Complex.exp (-A*t) / ↑(√t)) = ↑(√π) / A.sqrt := by
  simpa using scalar_transform (B := 0) hA (le_refl 0)

/-- Holomorphic dependence on A for every nonnegative B. -/
theorem scalar_analytic_A {B : ℝ} (hB : 0 ≤ B) :
    AnalyticOnNhd ℂ (fun A : ℂ => ∫ t in Ioi (0:ℝ),
      Complex.exp (-A*t - ((B/t : ℝ) : ℂ)) / ↑(√t)) {A : ℂ | 0 < A.re} := by
  apply AnalyticOnNhd.congr (f := fun z : ℂ => (↑(√π) / z.sqrt) *
    Complex.exp (-(2*z.sqrt*↑(√B))))
    (isOpen_lt continuous_const Complex.continuous_re)
  · intro A hA
    have hs : AnalyticAt ℂ Complex.sqrt A :=
      Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ (Or.inl hA)
    have hn : A.sqrt ≠ 0 := fun h => by
      have ht := positive_root hA
      rw [h, Complex.zero_re] at ht
      exact lt_irrefl _ ht
    exact (analyticAt_const.div hs hn).mul
      (((analyticAt_const.mul hs).mul analyticAt_const).neg.cexp)
  · intro A hA
    exact (scalar_transform hA hB).symm

/-- Continuity through the Gaussian endpoint on the natural closed B domain. -/
theorem scalar_continuous_B {A : ℂ} (hA : 0 < A.re) :
    ContinuousOn (fun B : ℝ => ∫ t in Ioi (0:ℝ),
      Complex.exp (-A*t - ((B/t : ℝ) : ℂ)) / ↑(√t)) (Ici 0) := by
  have hc : Continuous (fun B : ℝ => (↑(√π) / A.sqrt) *
      Complex.exp (-(2*A.sqrt*↑(√B)))) := by fun_prop
  exact hc.continuousOn.congr (fun B hB => scalar_transform hA hB)

/-- Exact derivative integral in the original variable, obtained by the
same reciprocal substitution. -/
theorem derivative_integral {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∫ t in Ioi (0:ℝ), -Real.exp (-A*t - B/t) / (t * √t)) =
      -√(A/B) * (∫ t in Ioi (0:ℝ), Real.exp (-A*t - B/t) / √t) := by
  have hb : 0 < √B := Real.sqrt_pos.mpr hB
  have hb0 : √B ≠ 0 := hb.ne'
  have he : (∫ t in Ioi (0:ℝ), -Real.exp (-A*t - B/t) / (t * √t)) =
      (√B)⁻¹ * (∫ x in Ioi (0:ℝ), (-2*√B/x^2) * g A (√B) x) := by
    rw [← integral_comp_rpow_Ioi_of_pos (show (0:ℝ) < 2 by norm_num)]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    have hx0 : x ≠ 0 := hx'.ne'
    dsimp only
    rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      Real.sqrt_sq hx'.le, smul_eq_mul, g, div_pow, Real.sq_sqrt hB.le]
    field_simp
  have hi : (∫ t in Ioi (0:ℝ), Real.exp (-A*t - B/t) / √t) =
      2 * J A (√B) := by
    simpa only [Real.sq_sqrt hB.le] using real_integral_sq A (√B)
  rw [he, reciprocal hA hb, hi, Real.sqrt_div hA.le]
  ring

/-- Differentiation under the original t integral, including the exact
integrand derivative. -/
theorem scalar_deriv_under_integral {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    HasDerivAt (fun C : ℝ => ∫ t in Ioi (0:ℝ),
      Real.exp (-A*t - C/t) / √t)
      (∫ t in Ioi (0:ℝ), -Real.exp (-A*t - B/t) / (t * √t)) B := by
  rw [derivative_integral hA hB]
  exact scalar_deriv_B hA hB


#print axioms scalar_transform
#print axioms scalar_deriv_B
#print axioms scalar_deriv_under_integral
#print axioms scalar_analytic_A
end ReciprocalGaussian
