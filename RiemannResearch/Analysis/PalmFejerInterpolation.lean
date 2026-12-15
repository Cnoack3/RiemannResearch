import RiemannResearch.Analysis.PalmDilation
import RiemannResearch.Analysis.FejerFrequencyGrid
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive adjacent-order Fejér interpolation

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §4. Here x is the angular increment λh. The grid kernel
takes the half-angle. Every bound includes ties and exact resonances.
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.PalmFejer
open FejerFrequencyGrid PalmDilation

theorem cos_interpolate (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(1-t)*Real.cos a + t*Real.cos (a+x) - Real.cos (a+t*x)| ≤ x^2/8 := by
  let c := a+t*x
  let f (s : ℝ) := (1-t)*Real.cos (c+s*(-t*x)) + t*Real.cos (c+s*((1-t)*x))
  let g (s : ℝ) := t*(1-t)*x*(Real.sin (c+s*(-t*x)) - Real.sin (c+s*((1-t)*x)))
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have hh (b : ℝ) : HasDerivAt (fun s => Real.cos (c+s*b))
        (-Real.sin (c+s*b)*b) s := by
      have hlin : HasDerivAt (fun s : ℝ => c+s*b) b s := by
        simpa using ((hasDerivAt_id s).mul_const b).const_add c
      exact hlin.cos
    unfold f g
    convert ((hh (-t*x)).const_mul (1-t)).add ((hh ((1-t)*x)).const_mul t) using 1 <;>
      first | rfl | ring
  have hb (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : ‖g s‖ ≤ x^2/4*s := by
    have hn := sub_nonneg.mpr ht'
    unfold g
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg ht hn)]
    apply (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by positivity)).trans
    rw [show c+s*(-t*x) - (c+s*((1-t)*x)) = -(s*x) by ring,
      abs_neg,abs_mul,abs_of_pos hs.1]
    calc
      _ = t*(1-t)*(x^2*s) := by rw [← sq_abs x]; ring
      _ ≤ 1/4*(x^2*s) := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (t-1/2)])
        (mul_nonneg (sq_nonneg _) hs.1.le)
      _ = _ := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := g) (g := fun s => x^2/4*s) zero_le_one (ae_of_all _ hb)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun s _ => hd s)
    (Continuous.intervalIntegrable (by unfold g; fun_prop) _ _),
    intervalIntegral.integral_const_mul,integral_id,Real.norm_eq_abs] at h
  have h1 : f 1 = (1-t)*Real.cos a + t*Real.cos (a+x) := by
    unfold f c; ring_nf
  have h0 : f 0 = Real.cos (a+t*x) := by unfold f c; ring_nf
  rw [h1,h0] at h
  exact h.trans_eq (by ring)

def wave (a : ℝ) := Complex.exp ((a:ℂ)*Complex.I)

/-- Pointwise phase interpolation cost before any spatial averaging. -/
theorem phase_interpolate (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖((1-t : ℝ):ℂ)*wave a + (t:ℂ)*wave (a+x) - wave (a+t*x)‖ ≤ x^2/8 := by
  let z := ((1-t : ℝ):ℂ)*wave a + (t:ℂ)*wave (a+x) - wave (a+t*x)
  have hr : (wave (-z.arg)*z).re = ‖z‖ := by
    have he : wave (-z.arg)*z = (‖z‖:ℂ) := by
      calc
        _ = wave (-z.arg) * ((‖z‖:ℂ)*wave z.arg) := by
          rw [show (‖z‖:ℂ)*wave z.arg = z from Complex.norm_mul_exp_arg_mul_I z]
        _ = _ := by
          rw [mul_left_comm]
          unfold wave
          rw [← Complex.exp_add,Complex.ofReal_neg,neg_mul,neg_add_cancel,
            Complex.exp_zero,mul_one]
    rw [he,Complex.ofReal_re]
  have hm (b : ℝ) : wave (-z.arg)*wave b = wave (b-z.arg) := by
    unfold wave; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hre (b : ℝ) : (wave b).re = Real.cos b := Complex.exp_ofReal_mul_I_re _
  change ‖z‖ ≤ _
  rw [← hr]
  conv_lhs =>
    arg 1
    rhs
    unfold z
  rw [mul_sub,mul_add,mul_left_comm (wave _) _ (wave a),
    mul_left_comm (wave _) (t:ℂ), hm,hm,hm,Complex.sub_re,Complex.add_re,
    Complex.mul_re,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_im,Complex.ofReal_im,zero_mul,zero_mul,sub_zero,sub_zero,hre,hre,hre,
    show a+x-z.arg = a-z.arg+x by ring,show a+t*x-z.arg = a-z.arg+t*x by ring]
  exact (le_abs_self _).trans (cos_interpolate _ _ ht ht')

private theorem triangle_second (x : ℝ) :
    (∫ u in Ioc (0:ℝ) 1, 2*(1-u)*((x*u)^2/8)) = x^2/48 := by
  have he (u : ℝ) : 2*(1-u)*((x*u)^2/8) = x^2/4*(u^2-u^3) := by ring
  simp_rw [he]
  rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),integral_pow,integral_pow]
  norm_num
  ring

theorem sinc_interpolate (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(1-t)*Real.sinc (a/2)^2 + t*Real.sinc ((a+x)/2)^2 -
      Real.sinc ((a+t*x)/2)^2| ≤ x^2/48 := by
  let f (z u : ℝ) := 2*(1-u)*Real.cos (z*u)
  have hi (z : ℝ) : IntegrableOn (f z) (Ioc 0 1) :=
    (Continuous.integrableOn_Icc (by unfold f; fun_prop)).mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun u => (1-t)*f a u + t*f (a+x) u) (Ioc 0 1) :=
    ((hi a).const_mul _).add ((hi (a+x)).const_mul _)
  rw [triangle,triangle,triangle,← integral_const_mul,← integral_const_mul t,
    ← integral_add ((hi a).const_mul (1-t)) ((hi (a+x)).const_mul t),
    ← integral_sub hj (hi _), ← Real.norm_eq_abs,← triangle_second]
  apply norm_integral_le_of_norm_le
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hp := sub_nonneg.mpr hu.2
  rw [Real.norm_eq_abs]
  unfold f
  rw [show (a+x)*u = a*u+x*u by ring,show (a+t*x)*u = a*u+t*(x*u) by ring,
    mul_left_comm (1-t), mul_left_comm t (2*(1-u)), ← mul_add, ← mul_sub, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*(1-u) by positivity)]
  exact mul_le_mul_of_nonneg_left (cos_interpolate _ _ ht ht') (by positivity)

/-- Adjacent orders, with no use of their quotients at resonances. -/
def interpolant (n : ℕ) (t x : ℝ) :=
  (1-t)*gridKernel n (x/2) + t*gridKernel (n+1) (x/2)

/-- The signed defect decomposes into subdivision and interpolation. -/
theorem split (n : ℕ) (hn : 0 < n) (t x : ℝ) :
    interpolant n t x - Real.sinc (((n:ℝ)+t)*x/2)^2 =
    interpolant n t x * (1-Real.sinc (x/2)^2) +
      ((1-t)*Real.sinc (n*x/2)^2 + t*Real.sinc ((n*x+x)/2)^2 -
        Real.sinc (((n:ℝ)+t)*x/2)^2) := by
  rw [show n*x/2 = (n:ℝ)*(x/2) by ring, sinc_sq_factor n hn,
    show (n*x+x)/2 = ((n+1:ℕ):ℝ)*(x/2) by push_cast; ring,
    sinc_sq_factor (n+1) (by omega)]
  unfold interpolant
  ring

theorem interpolant_bounds {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    interpolant n t x ∈ Icc (0:ℝ) 1 := by
  have h₁ := gridKernel_mem_unit n hn (x/2)
  have h₂ := gridKernel_mem_unit (n+1) (by omega) (x/2)
  have h₃ := sub_nonneg.mpr ht'
  unfold interpolant
  exact ⟨add_nonneg (mul_nonneg h₃ h₁.1) (mul_nonneg ht h₂.1),
    by linarith [mul_le_mul_of_nonneg_left h₁.2 h₃, mul_le_mul_of_nonneg_left h₂.2 ht]⟩

/-- A stronger asymmetric version of (12). The negative error does not
pay for the subdivision defect. -/
theorem fejer_signed {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    interpolant n t x - Real.sinc (((n:ℝ)+t)*x/2)^2 ∈
      Icc (-(x^2/48)) (5*x^2/48) := by
  have hi := abs_le.mp (sinc_interpolate ((n:ℝ)*x) x ht ht')
  rw [← add_mul (n:ℝ) t x] at hi
  have h0 : 0 ≤ 1 - Real.sinc (x/2)^2 := by
    rw [← sq_abs]
    exact sub_nonneg.mpr (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))
  have hb := interpolant_bounds hn ht ht' x
  have h1 := (mul_le_of_le_one_left h0 hb.2).trans (sinc_sq_complement_le (x/2))
  rw [split n hn]
  constructor <;> linarith [mul_nonneg hb.1 h0]

theorem fejer_error {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    |interpolant n t x - Real.sinc (((n:ℝ)+t)*x/2)^2| ≤ min (5*x^2/48) |x| := by
  obtain ⟨ha,hb⟩ := fejer_signed hn ht ht' x
  have he := abs_le.mpr (And.intro (by nlinarith only [ha, sq_nonneg x] :
    -(5*x^2/48) ≤ interpolant n t x - Real.sinc (((n:ℝ)+t)*x/2)^2) hb)
  refine le_min he ?_
  rcases le_total |x| 1 with h|h
  · apply he.trans
    nlinarith [sq_abs x,abs_nonneg x]
  · apply le_trans _ h
    have hp := interpolant_bounds hn ht ht' x
    have hs (z : ℝ) : Real.sinc z ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    rw [abs_le]
    constructor <;> linarith [hp.1,hp.2,hs (((n:ℝ)+t)*x/2),sq_nonneg (Real.sinc (((n:ℝ)+t)*x/2))]

end RiemannResearch.Analysis.PalmFejer
