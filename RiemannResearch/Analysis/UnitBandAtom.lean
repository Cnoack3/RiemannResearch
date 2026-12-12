import RiemannResearch.Analysis.MontgomeryEvenFourierTests
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# A diagonal perturbation invisible on the unit frequency band

An obstruction for positive *pair measures*. No realization by a point
process, or by zeta zeros, is asserted. The motivating frequency interval
is that of Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh,
arXiv:2306.04799, Theorem 1.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap RealInnerProductSpace

namespace RiemannResearch.Analysis.UnitBandAtom
open MontgomeryEvenFourierTests

def hole (x : ℝ) := 1 - Real.sinc (Real.pi*x)^2

def correction (x : ℝ) :=
  4 * (Real.sinc (2*(Real.pi*x)) - Real.sinc (4*(Real.pi*x)))

def density (x : ℝ) := hole x - correction x / 32

private theorem sinc_double (u : ℝ) :
    Real.sinc (2*u) = Real.sinc u * Real.cos u := by
  by_cases hu : u = 0
  · simp [hu]
  rw [Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) hu), Real.sinc_of_ne_zero hu,
    Real.sin_two_mul]
  field_simp

theorem correction_eq (x : ℝ) :
    correction x = 8 * Real.sinc (2*(Real.pi*x)) * Real.sin (Real.pi*x)^2 := by
  unfold correction
  rw [show 4*(Real.pi*x) = 2*(2*(Real.pi*x)) by ring, sinc_double (2*(Real.pi*x)),
    Real.cos_two_mul_eq_one_sub]
  ring

theorem density_nonneg (x : ℝ) : 0 ≤ density x := by
  let u := Real.pi*x
  have h : Real.sinc u ^ 2 ≤ Real.cos (u/2) ^ 2 := by
    have he : Real.sinc u = Real.sinc (u/2) * Real.cos (u/2) := by
      simpa only [show 2*(u/2) = u by ring] using sinc_double (u/2)
    rw [he, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))
  have hs : Real.sin u ^ 2 ≤ 4 * Real.sin (u/2)^2 := by
    have he : Real.sin u = 2*Real.sin (u/2)*Real.cos (u/2) := by
      simpa only [show 2*(u/2) = u by ring] using Real.sin_two_mul (u/2)
    rw [he, mul_pow]
    have hv : Real.cos (u/2)^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (u/2)]
    exact (mul_le_of_le_one_right (sq_nonneg _) hv).trans_eq (by ring)
  rw [density, hole, correction_eq]
  change 0 ≤ 1 - Real.sinc u ^ 2 - 8 * Real.sinc (2*u) * Real.sin u ^ 2 / 32
  have hr := mul_le_of_le_one_left (sq_nonneg (Real.sin u))
    ((le_abs_self _).trans (Real.abs_sinc_le_one (2*u)))
  linarith only [h,hs,hr,Real.sin_sq_add_cos_sq (u/2)]

private theorem cos_box (x : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ v in Ioc (-a) a, Real.cos (v * (2*(Real.pi*x)))) =
      2*a * Real.sinc (a * (2*(Real.pi*x))) := by
  rw [← intervalIntegral.integral_of_le (neg_le_self ha.le)]
  by_cases hx : x = 0
  · simp [hx]; ring
  have hh : 2*(Real.pi*x) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero Real.pi_ne_zero hx)
  rw [intervalIntegral.integral_comp_mul_right Real.cos hh, integral_cos,
    smul_eq_mul, neg_mul, Real.sin_neg, Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hh)]
  field_simp
  ring

variable (f : 𝓢(ℝ, ℂ))

private theorem fourier_real (hr : ∀ x, (f x).im = 0) (v : ℝ) :
    (∫ x : ℝ, (f x).re * Real.cos (v * (2*(Real.pi*x)))) = ((𝓕 f) v).re := by
  have ht := congrFun (SchwartzMap.fourier_coe f) v
  rw [Real.fourier_eq] at ht
  rw [ht]
  refine Eq.trans ?_ (integral_re ((Real.fourierIntegral_convergent_iff v).mpr f.integrable))
  apply integral_congr_ae
  filter_upwards with x
  change _ = ((Real.fourierChar (-@inner ℝ ℝ _ x v)) • f x : ℂ).re
  simp only [Real.inner_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, hr, mul_zero, sub_zero, mul_neg, Real.cos_neg]
  ring_nf

private theorem test_sinc (u : ℝ) :
    Integrable (fun x : ℝ => (f x).re * Real.sinc (u*(2*(Real.pi*x)))) :=
  f.integrable.re.mul_bdd (c := 1) (by fun_prop)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sinc_le_one _)

private theorem box_test (hr : ∀ x, (f x).im = 0)
    (hev : ∀ x, (f (-x)).re = (f x).re)
    (hband : ∀ v, 1 ≤ |v| → ((𝓕 f) v).re = 0) {a : ℝ} (ha : 1 ≤ a) :
    2*a * (∫ x : ℝ, (f x).re * Real.sinc (a*(2*(Real.pi*x)))) = (f 0).re := by
  have hp : 0 < a := by linarith
  let ν : Measure ℝ := volume.restrict (Ioc (-a) a)
  have hi : Integrable (fun y : ℝ × ℝ => (f y.1).re * Real.cos (y.2 * (2*(Real.pi*y.1))))
      (volume.prod ν) := by
    have h1 : Integrable (fun _ : ℝ => (1:ℝ)) ν :=
      integrableOn_const (by simp)
    have h2 : Integrable (fun y : ℝ × ℝ => (f y.1).re) (volume.prod ν) := by
      simpa only [mul_one] using! f.integrable.re.mul_prod h1
    exact h2.mul_bdd (c := 1) (by fun_prop)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have e := integral_integral_swap (f := fun x v : ℝ =>
    (f x).re * Real.cos (v * (2*(Real.pi*x)))) hi
  unfold ν at e
  simp_rw [fourier_real f hr, integral_const_mul, cos_box _ hp,
    mul_left_comm _ (2*a), integral_const_mul] at e
  rw [e, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa using (even_schwartz_cosine_inversion f hev 0).symm
  intro v hv
  apply hband
  by_contra! hv'
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hv'
  exact hv ⟨by linarith, by linarith⟩

theorem correction_reproduces (hr : ∀ x, (f x).im = 0)
    (hev : ∀ x, (f (-x)).re = (f x).re)
    (hband : ∀ v, 1 ≤ |v| → ((𝓕 f) v).re = 0) :
    (∫ x, (f x).re * correction x) = (f 0).re := by
  have e1 := box_test f hr hev hband (a := 1) le_rfl
  have e2 := box_test f hr hev hband (a := 2) (by norm_num)
  have he (x : ℝ) : (f x).re * correction x =
      4 * ((f x).re * Real.sinc (1*(2*(Real.pi*x))) -
        (f x).re * Real.sinc (2*(2*(Real.pi*x)))) := by
    rw [correction, one_mul, show 2*(2*(Real.pi*x)) = 4*(Real.pi*x) by ring]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub (test_sinc f 1) (test_sinc f 2)]
  linarith

private theorem test_hole :
    Integrable (fun x : ℝ => (f x).re * hole x) := by
  have hc : Continuous hole := by unfold hole; fun_prop
  refine f.integrable.re.mul_bdd (c := 1) hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, hole, abs_le]
  have hh : Real.sinc (Real.pi*x)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  constructor <;> nlinarith [sq_nonneg (Real.sinc (Real.pi*x))]

private theorem test_correction :
    Integrable (fun x : ℝ => (f x).re * correction x) := by
  have hc : Continuous correction := by unfold correction; fun_prop
  refine f.integrable.re.mul_bdd (c := 8) hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, correction, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [abs_sub (Real.sinc (2*(Real.pi*x))) (Real.sinc (4*(Real.pi*x))),
    Real.abs_sinc_le_one (2*(Real.pi*x)), Real.abs_sinc_le_one (4*(Real.pi*x))]

/-- The same answers to *every* even real Schwartz test in the open
unit frequency band, with the atom increased from 1 to 33/32. -/
theorem band_indistinguishable (hr : ∀ x, (f x).im = 0)
    (hev : ∀ x, (f (-x)).re = (f x).re)
    (hband : ∀ v, 1 ≤ |v| → ((𝓕 f) v).re = 0) :
    33/32*(f 0).re + (∫ x, (f x).re * density x) =
      (f 0).re + (∫ x, (f x).re * hole x) := by
  have he (x : ℝ) : (f x).re * density x =
      (f x).re * hole x - (f x).re * correction x / 32 := by
    rw [density]; ring
  simp_rw [he]
  rw [integral_sub (test_hole f) ((test_correction f).div_const 32), integral_div,
    correction_reproduces f hr hev hband]
  ring

theorem small_box_excess {q : ℝ} (_hq : 0 < q) :
    1/32 ≤ (33/32 + ∫ x in Icc (-q) q, density x) - 1 := by
  linarith [show 0 ≤ ∫ x in Icc (-q) q, density x from integral_nonneg density_nonneg]

/-- info: 'RiemannResearch.Analysis.UnitBandAtom.density_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms density_nonneg

/-- info: 'RiemannResearch.Analysis.UnitBandAtom.band_indistinguishable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms band_indistinguishable

/-- info: 'RiemannResearch.Analysis.UnitBandAtom.small_box_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms small_box_excess

end RiemannResearch.Analysis.UnitBandAtom
