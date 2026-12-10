import RiemannResearch.Analysis.LogarithmicFejerAngularArc
import RiemannResearch.Analysis.TentFourierIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A local frequency upper bound for a polynomial with nonnegative coefficients

The unnormalized angular tent x ↦ (v − |x|)₊ has nonnegative Fourier transform.
On |k|v ≤ 1 / 2 its transform is at least v²/4. Comparison with the Fourier
coefficients of the fractional Fejér kernel controls the full Fejér energy by
an ordinary integral on the single angular interval [−v,v].
-/

noncomputable section
open Finset Filter MeasureTheory AddCircle
open scoped Topology BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FractionalFejer
open TentFourierIntegral MarkedFourierTail

private theorem polynomial_power_expansion (I : Finset ℕ) (a : ℕ → ℝ) (t : Circle₁) :
    ‖polynomial I a t‖ ^ 2 =
      ∑ n ∈ I, ∑ m ∈ I, (a n * a m) * (fourier ((n : ℤ) - m) t).re := by
  have hc : ((‖polynomial I a t‖^2 : ℝ) : ℂ) =
      ∑ n ∈ I, ∑ m ∈ I, ((a n : ℂ) * a m) * fourier ((n : ℤ) - m) t := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [polynomial, map_sum, map_mul, Complex.conj_ofReal, sub_eq_add_neg,
      fourier_add, fourier_neg, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    ring
  simpa only [Complex.re_sum, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
    using congrArg Complex.re hc

private theorem weighted_power {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω → Circle₁) (w : Ω → ℝ) (I : Finset ℕ) (a : ℕ → ℝ)
    (hI : ∀ k : ℤ, Integrable (fun t => w t * (fourier k (φ t)).re) μ) :
    (∫ t, w t * ‖polynomial I a (φ t)‖^2 ∂μ) =
      ∑ n ∈ I, ∑ m ∈ I, (a n*a m) * ∫ t, w t * (fourier ((n:ℤ)-m) (φ t)).re ∂μ := by
  let g (n m : ℕ) (t : Ω) := (a n*a m) * (w t * (fourier ((n:ℤ)-m) (φ t)).re)
  have hg (n m : ℕ) : Integrable (g n m) μ := (hI _).const_mul _
  have hpt (t : Ω) : w t * ‖polynomial I a (φ t)‖^2 = ∑ n ∈ I, ∑ m ∈ I, g n m t := by
    rw [polynomial_power_expansion, mul_sum]
    apply sum_congr rfl
    intro n _
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    dsimp [g]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum I (fun n _ => integrable_finsetSum I (fun m _ => hg n m))]
  apply sum_congr rfl
  intro n _
  rw [integral_finsetSum I (fun m _ => hg n m)]
  simp only [g, integral_const_mul]

private theorem real_kernel_mode (H : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (k : ℤ) :
    (∫ t : Circle₁, kernel H r t * (fourier k t).re ∂haarAddCircle) =
      max ((H:ℝ)+r-k.natAbs) 0 := by
  have hkc := continuous_kernel H r
  have hi := ((fourier (T := (1 : ℝ)) k).continuous.mul (Complex.continuous_ofReal.comp hkc))
    |>.integrable_of_hasCompactSupport (μ := haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have he := congrArg Complex.re (integral_kernel_signed H k hr hr')
  calc
    _ = ∫ t : Circle₁, RCLike.re (fourier k t * (kernel H r t : ℂ)) ∂haarAddCircle := by
      simp [mul_comm]
    _ = _ := (integral_re hi).trans he

private theorem real_tent_mode (v : ℝ) (hv : 0 ≤ v) (k : ℤ) :
    (∫ x : ℝ, tent v x * (fourier k (x : Circle₁)).re) = tentTransform v (k : ℝ) := by
  let c : ℂ := ((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
  have hz : (∫ x, tentIntegrand v c x) = (tentTransform v (k:ℝ) : ℂ) :=
    (integral_tentIntegrand_eq_split v hv c).trans
      ((fourier_tent_eq_split v hv (k : ℝ)).symm.trans (fourier_tent_eq_tentTransform v hv (k : ℝ)))
  have he (x : ℝ) : Complex.exp (c * (x : ℂ)) =
      Complex.exp (((-(2*Real.pi*(k:ℝ)*x) : ℝ) : ℂ) * Complex.I) := by
    congr 1
    dsimp [c]
    push_cast
    ring
  calc
    _ = ∫ x : ℝ, RCLike.re (tentIntegrand v c x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [tentIntegrand, he, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg, fourier_coe_re]
    _ = _ := (integral_re (tentIntegrand_integrable v c)).trans (congrArg Complex.re hz)

/-- The small-frequency lower bound, including the zero mode. -/
theorem tentTransform_lower {v y : ℝ} (hv : 0 ≤ v) (hy : v * |y| ≤ 1 / 2) :
    v^2 ≤ 4 * tentTransform v y := by
  by_cases hz : y = 0
  · subst y
    simp [tentTransform]
    nlinarith [sq_nonneg v]
  have ha : |Real.pi*v*y| ≤ Real.pi/2 := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hv, mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin ha
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hv] at hs
  have he : 2 / Real.pi * (Real.pi*v*|y|) = 2*(v*|y|) := by field_simp
  rw [he] at hs
  have hpy : |Real.pi*y| = Real.pi*|y| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have hl : v ≤ 2*|Real.sin (Real.pi*v*y)/(Real.pi*y)| := by
    rw [abs_div, hpy, ← mul_div_assoc, le_div_iff₀ (mul_pos Real.pi_pos (abs_pos.mpr hz))]
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four (mul_nonneg hv (abs_nonneg y))]
  have hs2 := mul_self_le_mul_self hv hl
  rw [tentTransform, if_neg hz]
  nlinarith [sq_abs (Real.sin (Real.pi*v*y)/(Real.pi*y))]

/-- A single angular interval controls the energy of a nonnegative-coefficient polynomial.
The factor 4 comes from a uniform lower bound for the Fourier transform of the tent. -/
theorem energy_le_single_interval (I : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ n ∈ I, 0 ≤ a n)
    (H : ℕ) {r v : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hv : 0 < v)
    (hw : v * ((H : ℝ) + r) ≤ 1 / 2) :
    v * energy H r I a ≤ 4 * ((H : ℝ) + r) *
      ∫ x in -v..v, ‖polynomial I a (x : Circle₁)‖^2 := by
  let s := (H:ℝ)+r
  have hs : 0 ≤ s := add_nonneg (Nat.cast_nonneg _) hr
  have hkc := continuous_kernel H r
  have he := weighted_power haarAddCircle id (kernel H r) I a (fun k =>
    (hkc.mul (Complex.continuous_re.comp (fourier k).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  simp only [id_eq, real_kernel_mode H hr hr'] at he
  have htr (k : ℤ) : Integrable (fun x : ℝ => tent v x * (fourier k (x : Circle₁)).re) :=
    ((tent_continuous v).mul (Complex.continuous_re.comp ((fourier k).continuous.comp
      (by fun_prop)))).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((tent_support_subset v).trans Set.Ioc_subset_Icc_self)).mul_right)
  have ht := weighted_power volume (fun x : ℝ => (x : Circle₁)) (tent v) I a htr
  simp only [real_tent_mode v hv.le] at ht
  have hmode (k : ℤ) : v^2 * max (s - (k.natAbs:ℝ)) 0 ≤ 4*s*tentTransform v (k:ℝ) := by
    have hpos : 0 ≤ tentTransform v (k:ℝ) := by unfold tentTransform; split <;> positivity
    by_cases hk : (k.natAbs:ℝ) ≤ s
    · have hlow := tentTransform_lower hv.le (y := (k:ℝ)) (by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        exact (mul_le_mul_of_nonneg_left hk hv.le).trans hw)
      have hk' : max (s - (k.natAbs:ℝ)) 0 ≤ s := max_le (sub_le_self _ (Nat.cast_nonneg _)) hs
      calc
        _ ≤ v^2*s := mul_le_mul_of_nonneg_left hk' (sq_nonneg v)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hlow hs]
    · rw [max_eq_right (by linarith), mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hs) hpos
  let g (x : ℝ) := ‖polynomial I a (x : Circle₁)‖^2
  have gc : Continuous g := ((continuous_polynomial I a).norm.pow 2).comp (by fun_prop)
  have hsup : Function.support (fun x => tent v x * g x) ⊆ Set.Ioc (-v) v := by
    intro x hx
    apply tent_support_subset v
    intro hz
    exact hx (by simp [hz])
  have hl : (∫ x : ℝ, tent v x * g x) ≤ v*(∫ x in -v..v, g x) := by
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsup,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      (((tent_continuous _).mul gc).intervalIntegrable _ _)
      ((gc.const_mul _).intervalIntegrable _ _)
    intro x _
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (abs_nonneg _)) hv.le) (sq_nonneg _)
  have he' : v^2 * energy H r I a ≤ (4*s) * ∫ x, tent v x * g x := by
    change v^2 * (∫ t : Circle₁, kernel H r t * ‖polynomial I a t‖^2 ∂haarAddCircle) ≤ _
    dsimp only [g]
    rw [he, ht, mul_sum, mul_sum]
    apply sum_le_sum
    intro n hn
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro m hm
    convert mul_le_mul_of_nonneg_left (hmode ((n : ℤ) - m))
      (mul_nonneg (ha n hn) (ha m hm)) using 1 <;> ring
  apply (mul_le_mul_iff_right₀ hv).mp
  calc
    _ = v^2 * energy H r I a := by ring
    _ ≤ _ := he'.trans (mul_le_mul_of_nonneg_left hl (by positivity))
    _ = _ := by dsimp [s,g]; ring

end RiemannResearch.Analysis.FractionalFejer
