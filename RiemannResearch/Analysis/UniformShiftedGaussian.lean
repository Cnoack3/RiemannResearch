import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A Gaussian estimate uniform in the center and absolute linear tilt

Source: the user's rank-uniform critical-layer argument in the Infinite
Limits research Page, 14 December 2026. Square completion proves the
integration step with explicit constants for every rank and every real tilt.
The application still requires separate uniform quadratic-gap and
layer-cake estimates; no zero-density or RH hypothesis is implicit here.
-/
noncomputable section
open MeasureTheory
namespace Real

/-- Exact square completion, before any loss is taken. -/
theorem quadratic_complete_square {a : ℝ} (ha : 0 < a) (b d x : ℝ) :
    -a*x^2+b*x+d = d+b^2/(4*a)-a*(x-b/(2*a))^2 := by
  field_simp
  ring

theorem quadratic_exp_integrable {a : ℝ} (ha : 0 < a) (b d : ℝ) :
    Integrable (fun x : ℝ => exp (-a*x^2+b*x+d)) := by
  have he : (fun x : ℝ => exp (-a*x^2+b*x+d)) =
      fun x => exp (d+b^2/(4*a))*exp (-a*(x-b/(2*a))^2) := by
    funext x
    rw [quadratic_complete_square ha,sub_eq_add_neg,exp_add]
    simp only [neg_mul]
  rw [he]
  exact ((integrable_exp_neg_mul_sq ha).comp_sub_right (b/(2*a))).const_mul _

/-- The full real Gaussian integral with its exact linear displacement. -/
theorem quadratic_exp_integral {a : ℝ} (ha : 0 < a) (b d : ℝ) :
    (∫ x : ℝ, exp (-a*x^2+b*x+d)) =
      sqrt (Real.pi/a)*exp (d+b^2/(4*a)) := by
  have he : (fun x : ℝ => exp (-a*x^2+b*x+d)) =
      fun x => exp (d+b^2/(4*a))*exp (-a*(x-b/(2*a))^2) := by
    funext x
    rw [quadratic_complete_square ha,sub_eq_add_neg,exp_add]
    simp only [neg_mul]
  rw [he,integral_const_mul,
    integral_sub_right_eq_self (fun x : ℝ => exp (-a*x^2)),integral_gaussian]
  ring

theorem abs_tilt_exp_le_sum (a b d x : ℝ) :
    exp (-a*x^2+b*|x|+d) ≤
      exp (-a*x^2+b*x+d)+exp (-a*x^2+(-b)*x+d) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_nonneg _)
  · rw [abs_of_nonpos hx,show b*(-x)=(-b)*x by ring]
    exact le_add_of_nonneg_left (exp_nonneg _)

theorem abs_tilt_exp_integrable {a : ℝ} (ha : 0 < a) (b d : ℝ) :
    Integrable (fun x : ℝ => exp (-a*x^2+b*|x|+d)) := by
  apply ((quadratic_exp_integrable ha b d).add
    (quadratic_exp_integrable ha (-b) d)).mono'
    (by fun_prop : Continuous (fun x : ℝ => exp (-a*x^2+b*|x|+d))).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact abs_tilt_exp_le_sum a b d x

/-- No sign restriction on the tilt is needed. -/
theorem abs_tilt_exp_integral_le {a : ℝ} (ha : 0 < a) (b d : ℝ) :
    (∫ x : ℝ, exp (-a*x^2+b*|x|+d)) ≤
      2*sqrt (Real.pi/a)*exp (d+b^2/(4*a)) := by
  have h := integral_mono (abs_tilt_exp_integrable ha b d)
    ((quadratic_exp_integrable ha b d).add (quadratic_exp_integrable ha (-b) d))
    (abs_tilt_exp_le_sum a b d)
  simp only [Pi.add_apply] at h
  rw [integral_add (quadratic_exp_integrable ha b d)
      (quadratic_exp_integrable ha (-b) d),
    quadratic_exp_integral ha,quadratic_exp_integral ha,neg_sq] at h
  linarith only [h]

/-- Uniform in every real moving center. -/
theorem abs_tilt_exp_shift_integral_le {a : ℝ} (ha : 0 < a) (b d m : ℝ) :
    (∫ x : ℝ, exp (-a*(x-m)^2+b*|x-m|+d)) ≤
      2*sqrt (Real.pi/a)*exp (d+b^2/(4*a)) := by
  rw [integral_sub_right_eq_self (fun x : ℝ => exp (-a*x^2+b*|x|+d))]
  exact abs_tilt_exp_integral_le ha b d

/-- The quadratic denominator can be bounded below uniformly before integration. -/
theorem critical_layer_gaussian_le {c L y H : ℝ} (hc : 0 < c)
    (hL : 0 < L) (hLy : L ≤ y) (hH : 0 ≤ H) (C lam m : ℝ) :
    (∫ x : ℝ, exp (-c*y*(x-m)^2-lam*log L+
      C*lam*sqrt H*log L*|x-m|)) ≤
      2*sqrt (Real.pi/(c*L))*
        exp (-lam*log L+C^2*lam^2*H*(log L)^2/(4*c*L)) := by
  have hy : 0 < y := hL.trans_le hLy
  have hi := (abs_tilt_exp_integrable (mul_pos hc hy)
    (C*lam*sqrt H*log L) (-lam*log L)).comp_sub_right m
  have hj := (abs_tilt_exp_integrable (mul_pos hc hL)
    (C*lam*sqrt H*log L) (-lam*log L)).comp_sub_right m
  have hp (x : ℝ) :
      exp (-c*y*(x-m)^2-lam*log L+C*lam*sqrt H*log L*|x-m|) ≤
      exp (-(c*L)*(x-m)^2+(C*lam*sqrt H*log L)*|x-m|+(-lam*log L)) := by
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLy hc.le) (sq_nonneg (x-m))
    nlinarith only [h]
  have hi' : Integrable (fun x : ℝ =>
      exp (-c*y*(x-m)^2-lam*log L+C*lam*sqrt H*log L*|x-m|)) := by
    convert hi using 1
    funext x
    congr 1
    ring
  refine (integral_mono hi' hj hp).trans ?_
  have h := abs_tilt_exp_shift_integral_le (mul_pos hc hL)
    (C*lam*sqrt H*log L) (-lam*log L) m
  have he : (C*lam*sqrt H*log L)^2/(4*(c*L)) =
      C^2*lam^2*H*(log L)^2/(4*c*L) := by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt hH]
    ring
  rwa [he] at h

/-- The square-root prefactor separates the height from the fixed Gaussian constant. -/
theorem critical_layer_sqrt_prefactor {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    sqrt (Real.pi / (c * L)) = sqrt (Real.pi / c) * L ^ (-(1 / 2 : ℝ)) := by
  rw [show Real.pi / (c * L) = (Real.pi / c) / L by ring,
    sqrt_div (div_nonneg pi_pos.le hc.le), div_eq_mul_inv,
    sqrt_eq_rpow L, ← rpow_neg hL.le]

/-- Exact real-power form, with an arbitrary real tilt and correction exponent. -/
theorem critical_layer_prefactor_eq_rpow {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (lam E : ℝ) :
    2 * sqrt (Real.pi / (c * L)) * exp (-lam * log L + E) =
      2 * sqrt (Real.pi / c) * L ^ (-(1 / 2 : ℝ) - lam) * exp E := by
  have he : exp (-lam * log L) = L ^ (-lam) := by
    rw [rpow_def_of_pos hL]
    congr 1
    ring
  have hp : L ^ (-(1 / 2 : ℝ) - lam) =
      L ^ (-(1 / 2 : ℝ)) * L ^ (-lam) := by
    rw [sub_eq_add_neg, rpow_add hL]
  rw [critical_layer_sqrt_prefactor hc hL, exp_add, he, hp]
  ring

/-- The cubic layer-cake multiplier cancels at the stated exponent budget. -/
theorem critical_layer_cubic_prefactor_eq {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (lam eps : ℝ) :
    L ^ 3 * (2 * sqrt (Real.pi / (c * L)) *
      exp (-lam * log L + (lam - 5 / 2 - eps) * log L)) =
      2 * sqrt (Real.pi / c) * L ^ (-eps) := by
  rw [critical_layer_prefactor_eq_rpow hc hL]
  have he : exp ((lam - 5 / 2 - eps) * log L) =
      L ^ (lam - 5 / 2 - eps) := by
    rw [rpow_def_of_pos hL]
    congr 1
    ring
  rw [he]
  calc
    _ = 2 * sqrt (Real.pi / c) *
        ((L ^ (3 : ℝ) * L ^ (-(1 / 2 : ℝ) - lam)) *
          L ^ (lam - 5 / 2 - eps)) := by
      rw [show L ^ (3 : ℝ) = L ^ (3 : ℕ) from rpow_natCast L 3]
      ring
    _ = 2 * sqrt (Real.pi / c) * L ^ (-eps) := by
      rw [← rpow_add hL (3 : ℝ) (-(1 / 2 : ℝ) - lam),
        ← rpow_add hL ((3 : ℝ) + (-(1 / 2 : ℝ) - lam))
          (lam - 5 / 2 - eps)]
      rw [show (3 : ℝ) + (-(1 / 2 : ℝ) - lam) +
        (lam - 5 / 2 - eps) = -eps by ring]

/-- Applies to the integral bound from `critical_layer_gaussian_le`.
Only positive height is needed once the correction-exponent budget is supplied. -/
theorem critical_layer_cubic_budget_le {c L mass E lam eps : ℝ}
    (hc : 0 < c) (hL : 0 < L)
    (hmass : mass ≤ 2 * sqrt (Real.pi / (c * L)) * exp (-lam * log L + E))
    (hE : E ≤ (lam - 5 / 2 - eps) * log L) :
    L ^ 3 * mass ≤ 2 * sqrt (Real.pi / c) * L ^ (-eps) := by
  have he : exp (-lam * log L + E) ≤
      exp (-lam * log L + (lam - 5 / 2 - eps) * log L) :=
    exp_le_exp.mpr (by linarith only [hE])
  have hp := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2 * sqrt (Real.pi / (c * L)) by positivity)
  have h := mul_le_mul_of_nonneg_left (hmass.trans hp)
    (show 0 ≤ L ^ 3 by positivity)
  exact h.trans_eq (critical_layer_cubic_prefactor_eq hc hL lam eps)

/-- A linear-in-H rank budget supplies the correction-exponent inequality.
This division-free hypothesis includes zero values of C or lam. -/
theorem critical_layer_exponent_budget {c L H C lam eps : ℝ}
    (hc : 0 < c) (hL : 1 ≤ L)
    (hbudget : C ^ 2 * lam ^ 2 * H * log L ≤
      4 * c * (lam - 5 / 2 - eps) * L) :
    C ^ 2 * lam ^ 2 * H * (log L) ^ 2 / (4 * c * L) ≤
      (lam - 5 / 2 - eps) * log L := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  apply (div_le_iff₀ (show 0 < 4 * c * L by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hbudget (log_nonneg hL)
  convert h using 1 <;> ring


/-- The requested real-power form, uniform in the center and rank parameter. -/
theorem critical_layer_gaussian_rpow_le {c L y H : ℝ} (hc : 0 < c)
    (hL : 0 < L) (hLy : L ≤ y) (hH : 0 ≤ H) (C lam m : ℝ) :
    (∫ x : ℝ, exp (-c*y*(x-m)^2-lam*log L+
      C*lam*sqrt H*log L*|x-m|)) ≤
      2*sqrt (Real.pi/c)*L^(-(1/2:ℝ)-lam)*
        exp (C^2*lam^2*H*(log L)^2/(4*c*L)) := by
  have h := critical_layer_gaussian_le hc hL hLy hH C lam m
  rwa [critical_layer_prefactor_eq_rpow hc hL] at h

/-- Explicit sufficient rank budget after the cubic layer-cake factor.
The analytic gap and layer-cake providers remain separate. -/
theorem critical_layer_gaussian_cubic_le {c L y H C lam eps : ℝ}
    (hc : 0 < c) (hL : 1 ≤ L) (hLy : L ≤ y) (hH : 0 ≤ H)
    (hbudget : C ^ 2 * lam ^ 2 * H * log L ≤ 4 * c * (lam - 5/2 - eps) * L) (m : ℝ) :
    L^3*(∫ x : ℝ, exp (-c*y*(x-m)^2-lam*log L+
      C*lam*sqrt H*log L*|x-m|)) ≤ 2*sqrt (Real.pi/c)*L^(-eps) := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  exact critical_layer_cubic_budget_le hc hp
    (critical_layer_gaussian_le hc hp hLy hH C lam m)
    (critical_layer_exponent_budget hc hL hbudget)

/-- Scalar majorization from the two geometric lower bounds, at a point
where those bounds hold. No global quadratic gap is being assumed. -/
theorem critical_layer_exponent_le {c y L H C lam m x g f : ℝ}
    (hy : 0 ≤ y) (hL : 1 ≤ L) (hlam : 0 ≤ lam)
    (hg : c * (x - m) ^ 2 ≤ g)
    (hf : 1 - C * sqrt H * |x - m| ≤ f) :
    -y*g-lam*log L*f ≤
      -c*y*(x-m)^2-lam*log L+C*lam*sqrt H*log L*|x-m| := by
  have h1 := mul_le_mul_of_nonneg_left hg hy
  have h2 := mul_le_mul_of_nonneg_left hf (mul_nonneg hlam (log_nonneg hL))
  nlinarith only [h1,h2]

end Real
