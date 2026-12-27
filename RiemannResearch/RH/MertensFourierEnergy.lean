import RiemannResearch.RH.MertensFourierNumerator
import RiemannResearch.RH.MertensCubicEnergy
import RiemannResearch.RH.MertensFourierConvolution
import RiemannResearch.RH.MertensFourierTests
import RiemannResearch.RH.MertensFourierSignal
import RiemannResearch.RH.MertensFourierKernel
import RiemannResearch.RH.MertensFourierMoments
import RiemannResearch.RH.MertensFourierGram
import RiemannResearch.RH.MertensFourierTriangle
import RiemannResearch.NumberTheory.PrimeNumberTheorem.MobiusLogBootstrapFinite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Finite Fourier pairing for exact-order zeta zeros

Source: the user's convolution argument and all-order polynomial.
-/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
namespace RiemannResearch.RH.MertensWeightedEnergy.Fourier
open RiemannResearch.RH.MertensFourierKernel
open RiemannResearch.NumberTheory.PrimeNumberTheorem

def twistedM (ρ : ℂ) (u : ℝ) := (M (Real.exp u) : ℂ) * Complex.exp (-ρ * u)

theorem twist_eq {ρ : ℂ} (hr : ρ.re = 1 / 2) (Y x : ℝ) :
    twistedM ρ (Y*x) = raw (Y*x) * conj (phase ρ Y x) := by
  unfold twistedM raw phase
  rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h : ρ = 1/2 + (ρ.im : ℂ) * Complex.I := by
    simpa [hr] using (Complex.re_add_im ρ).symm
  congr 2
  linear_combination -(Y : ℂ) * (x : ℂ) * h

def Qcut (n : ℕ) (ρ : ℂ) (Y : ℝ) :=
  ∫ t in (0 : ℝ)..Y, (∫ u in (0 : ℝ)..t, twistedM ρ u * twisted ρ (t-u)) *
    phi n ((t : ℂ)/Y)

theorem pairing {n : ℕ} {ρ : ℂ} (hr : ρ.re = 1 / 2)
    (ho : analyticOrderAt riemannZeta ρ = ((n + 1 : ℕ) : ℕ∞))
    {Y : ℝ} (hy : 1 ≤ Y) :
    ⟪test n ρ Y, signal n Y⟫_ℂ = Qcut n ρ Y / C n ρ := by
  have hy' := zero_lt_one.trans_le hy
  have hm : Measurable (twistedM ρ) := by
    have := M_meas
    unfold twistedM
    fun_prop
  have hw : Continuous (fun t : ℝ => phi n ((t : ℂ) / Y)) := by
    unfold phi
    fun_prop
  have hM (u : ℝ) (hu : u ∈ Icc 0 Y) : ‖twistedM ρ u‖ ≤ Real.exp Y := by
    unfold twistedM
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans
      ((M_abs_le_self (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hu.2))
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, hr]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hu.1
  have hg (u : ℝ) (hu : u ∈ Icc 0 Y) : ‖twisted ρ u‖ ≤ 1 := by
    refine (twisted_bound _ _).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    rw [hr]
    exact mul_nonneg (by norm_num) hu.1
  rw [Qcut, finite_triangle_convolution hy'.le _ _ _ hm (twisted_measurable ρ) hw hM hg,
    intervalIntegral.integral_of_le hy'.le, scale _ hy', ← integral_div, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [test_ae hr ho hy, signal_ae n hy, ae_restrict_mem measurableSet_Icc]
    with x hx hs hmem
  have hx' : Y * x ≤ Y := mul_le_of_le_one_right hy'.le hmem.2
  have hyc := Complex.ofReal_ne_zero.mpr hy'.ne'
  rw [RCLike.inner_apply, hs, hx, Complex.real_smul, twist_eq hr,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hx'),
    show Y - Y*x = Y*(1-x) by ring]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, add_div, mul_div_cancel_left₀ _ hyc]
  rw [pow_succ]
  field_simp

theorem twisted_convolution (ρ : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, twistedM ρ u * twisted ρ (t-u)) =
      Complex.exp (-ρ * t) * ((t : ℂ) - 2 * (↑(max (t - Real.log 2) 0) : ℂ)) := by
  have h := congrArg Complex.ofReal (mertens_parity_convolution ht)
  rw [← intervalIntegral.integral_ofReal] at h
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [twistedM, twisted, parity]
  rw [mul_mul_mul_comm, ← Complex.exp_add, Complex.ofReal_sub,
    show -ρ * (u : ℂ) + -ρ * ((t : ℂ) - u) = -ρ * t by ring, mul_comm]

theorem Qcut_eq (n : ℕ) (ρ : ℂ) {Y : ℝ} (hy : 0 ≤ Y) :
    Qcut n ρ Y = ∫ t in Ioc (0 : ℝ) Y, Complex.exp (-ρ * t) *
      ((t : ℂ) - 2 * (↑(max (t - Real.log 2) 0) : ℂ)) * phi n ((t : ℂ)/Y) := by
  rw [Qcut, intervalIntegral.integral_of_le hy]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [twisted_convolution ρ ht.1.le]


theorem Qcut_limit (n : ℕ) {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    Tendsto (Qcut n ρ) atTop (𝓝 (D ρ / ρ^2)) := by
  refine (numerator_limit n hr).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
  exact (Qcut_eq n ρ hY).symm

/-- Every strict lower approximation to the finite-set constant holds at all
sufficiently large cutoffs. This version also covers an infinite lower limit. -/
theorem finite_order_energy {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m)
    (ρ : ι → ℂ) (hinj : Function.Injective ρ)
    (hr : ∀ i, (ρ i).re = 1 / 2)
    (ho : ∀ i, analyticOrderAt riemannZeta (ρ i) = (m : ℕ∞))
    {r : ℝ} (h : r < (m : ℝ)^2 / (2 * (m : ℝ) - 1) *
      ∑ i, 1 / ‖ρ i * iteratedDeriv m riemannZeta (ρ i)‖^2) :
    ∀ᶠ X : ℝ in atTop, r < paretoEnergy X / Real.log X ^ (2 * m - 1) := by
  classical
  obtain _ | n := m
  · omega
  have hi : Function.Injective (fun i => (ρ i).im) := by
    intro i j he
    exact hinj (Complex.ext ((hr i).trans (hr j).symm) he)
  have he := zeta_fourier_gram_lower (l := atTop) (n + 1) ρ (fun i => D (ρ i))
    (fun Y i => Qcut n (ρ i) Y) (fun Y i => test n (ρ i) Y)
    (fun Y i => wave n (ρ i) Y) (signal n)
    (fun Y => paretoEnergy (Real.exp Y) / Y^(2 * n + 1))
    (fun i => multiplier_ne_zero (hr i)) (fun i => Qcut_limit n (hr i))
    (fun i => (eventually_ge_atTop 1).mono fun _ hy => pairing (hr i) (ho i) hy)
    (fun i => test_limit (hr i) (ho i)) (wave_limit n ρ hi)
    ((eventually_ge_atTop 1).mono fun _ hy => signal_energy n hy) h
  filter_upwards [Real.tendsto_log_atTop.eventually he, eventually_gt_atTop 0] with X hx hx'
  simpa only [Real.exp_log hx', show 2 * (n + 1) - 1 = 2 * n + 1 by omega] using hx

end RiemannResearch.RH.MertensWeightedEnergy.Fourier
