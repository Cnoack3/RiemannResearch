import RiemannResearch.Analysis.TwinLogTail
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier inversion of the compact filter for prime ratios

Each convolution averages over radius 1/(8k). Only strict plateau and
strict exterior points are used, so there are no boundary conventions
to transfer in the inversion formula.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped FourierTransform Convolution Topology
namespace RiemannResearch.Analysis.TwinLogFilter

def box (r A : ℝ) : ℝ → ℂ := (Icc (-r) r).indicator (fun _ => (A : ℂ))

theorem box_int (r A : ℝ) : Integrable (box r A) :=
  (integrable_indicator_iff measurableSet_Icc).2
    (continuous_const.integrableOn_Icc)

theorem box_fourier {r : ℝ} (hr : 0 ≤ r) (A ξ : ℝ) :
    𝓕 (box r A) ξ =
      ((2*r*A*Real.sinc (2*Real.pi*ξ*r) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let c := -2 * Real.pi * ξ
  have e : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) • box r A x) =
      (Icc (-r) r).indicator (fun x : ℝ =>
        Complex.exp (↑(c*x) * Complex.I) * (A : ℂ)) := by
    funext x
    rw [show -2 * Real.pi * x * ξ = c*x by unfold c; ring]
    simp only [box, smul_eq_mul, Set.indicator]
    split <;> simp
  rw [e, integral_indicator measurableSet_Icc, integral_mul_const,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hr)]
  rw [show 2 * Real.pi * ξ * r = -(c*r) by unfold c; ring, Real.sinc_neg]
  by_cases h : c = 0
  · simp [h, intervalIntegral.integral_const, Complex.real_smul]
    ring_nf
    simp
  rw [intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => Complex.exp (t * Complex.I)) h, mul_neg, integral_exp_mul_I_eq_sinc,
    Complex.real_smul]
  push_cast
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast h
  field_simp

def smooth (a : ℝ) : ℕ → ℝ → ℂ
  | 0 => box (5/8) 1
  | j+1 => box a (1/(2*a)) ⋆[ContinuousLinearMap.mul ℂ ℂ] smooth a j

theorem smooth_int (a : ℝ) (j : ℕ) : Integrable (smooth a j) := by
  induction j with
  | zero => exact box_int _ _
  | succ j ih =>
    rw [smooth]
    exact (box_int _ _).integrable_convolution _ ih

theorem smooth_fourier {a : ℝ} (ha : 0 < a) (j : ℕ) (ξ : ℝ) :
    𝓕 (smooth a j) ξ =
      ((5/4 * Real.sinc (5*(2*Real.pi*ξ)/8) * Real.sinc (2*Real.pi*ξ*a)^j : ℝ) : ℂ) := by
  induction j with
  | zero =>
    rw [smooth, box_fourier (by norm_num), pow_zero, mul_one,
      show 2*Real.pi*ξ*(5/8) = 5*(2*Real.pi*ξ)/8 by ring]
    norm_num
  | succ j ih =>
    rw [smooth, Real.fourier_mul_convolution_eq (box_int _ _) (smooth_int _ _),
      ih, box_fourier ha.le, show 2*a*(1/(2*a)) = 1 by field_simp, one_mul, pow_succ]
    push_cast
    ring

theorem smooth_constant {a : ℝ} (ha : 0 < a) (j : ℕ) (x : ℝ) (d : ℂ)
    (h : ∀ y : ℝ, |x-y| ≤ j*a → box (5/8) 1 y = d) :
    smooth a j x = d := by
  induction j generalizing x with
  | zero => exact h x (by simp)
  | succ j ih =>
    rw [smooth, convolution_def]
    have e : (fun t => ContinuousLinearMap.mul ℂ ℂ (box a (1/(2*a)) t)
        (smooth a j (x-t))) = (Icc (-a) a).indicator (fun _ => (↑(1/(2*a) : ℝ) : ℂ)*d) := by
      funext t
      by_cases ht : t ∈ Icc (-a) a
      · rw [box, indicator_of_mem ht, indicator_of_mem ht,
          ih (x-t) (by
            intro y hy
            apply h
            have hu := abs_le.mpr (show -a ≤ t ∧ t ≤ a from ht)
            push_cast
            linarith [abs_sub_le x (x-t) y, show |x-(x-t)| = |t| by ring_nf])]
        rfl
      · simp [box, ht]
    rw [e, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (by linarith : -a ≤ a), Complex.real_smul]
    push_cast
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
    ring

def probe (k : ℕ) (v : ℝ) : ℝ :=
  (∫ u : ℝ, weight k u * Real.cos (u*v)) / (2*Real.pi)

theorem probe_eq {k : ℕ} (hk : 0 < k) {x d : ℝ}
    (h : (|x| < 1 / 2 ∧ d = 1) ∨ (3 / 4 < |x| ∧ d = 0)) : probe k x = d := by
  let a := 1/(8*(k:ℝ))
  have ha : 0 < a := by unfold a; positivity
  have hk' : (k : ℝ)*a = 1/8 := by unfold a; field_simp
  have localEq : smooth a k =ᶠ[𝓝 x] (fun _ => (d:ℂ)) := by
    rcases h with ⟨hx,rfl⟩ | ⟨hx,rfl⟩
    · filter_upwards [(continuous_abs.continuousAt (x := x)).eventually
        (gt_mem_nhds hx)] with z hz
      apply smooth_constant ha
      intro y hy
      rw [hk'] at hy
      have hm : y ∈ Icc (-(5/8:ℝ)) (5/8) := by
        rw [mem_Icc]
        constructor <;> linarith [abs_le.mp hy, abs_lt.mp hz]
      exact indicator_of_mem hm _
    · filter_upwards [(continuous_abs.continuousAt (x := x)).eventually
        (lt_mem_nhds hx)] with z hz
      apply smooth_constant ha
      intro y hy
      rw [hk'] at hy
      have hm : y ∉ Icc (-(5/8:ℝ)) (5/8) := by
        intro hm
        have hh : |y| ≤ 5/8 := abs_le.mpr hm
        linarith [abs_sub_abs_le_abs_sub z y]
      simp [box, hm]
  have hc : ContinuousAt (smooth a k) x :=
    (continuousAt_const (y := (d:ℂ))).congr (EventuallyEq.symm localEq)
  have ft : 𝓕 (smooth a k) = fun u => (weight k (2*Real.pi*u) : ℂ) := by
    funext u
    rw [smooth_fourier ha, weight, show 2*Real.pi*u*a = 2*Real.pi*u/(8*k) by
      unfold a; ring]
  have hi : Integrable (𝓕 (smooth a k)) := by
    rw [ft]
    exact ((weight_integrable hk).comp_mul_left' (by positivity : 2*Real.pi ≠ 0)).ofReal
  have hinv := (smooth_int a k).fourierInv_fourier_eq hi hc
  rw [localEq.eq_of_nhds, Real.fourierInv_eq_fourier_neg, ft,
    Real.fourier_real_eq_integral_exp_smul] at hinv
  have hInt : Integrable (fun u : ℝ => Complex.exp (↑(-2*Real.pi*u*(-x)) * Complex.I) •
      (weight k (2*Real.pi*u) : ℂ)) := by
    rw [ft] at hi
    refine hi.mono (by
      apply Continuous.aestronglyMeasurable
      unfold weight
      fun_prop) ?_
    filter_upwards with u
    simp only [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have e := congrArg Complex.re hinv
  rw [Complex.ofReal_re] at e
  have he : (∫ u : ℝ, (Complex.exp (↑(-2*Real.pi*u*(-x)) * Complex.I) •
      (weight k (2*Real.pi*u) : ℂ)).re) = d := (integral_re hInt).trans e
  clear e
  have e := he
  simp only [smul_eq_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul, mul_neg, neg_neg] at e
  rw [probe]
  have hs := Measure.integral_comp_mul_left (fun u => weight k u * Real.cos (u*x)) (2*Real.pi)
  rw [abs_inv, abs_of_pos (by positivity : 0 < 2*Real.pi), smul_eq_mul,
    ← div_eq_inv_mul] at hs
  rw [← hs, ← e]
  exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)

end RiemannResearch.Analysis.TwinLogFilter
