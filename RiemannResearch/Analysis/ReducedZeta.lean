import RiemannResearch.Analysis.CompanionPoisson
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The reduced logarithmic derivative

Source: user-provided argument, *The squarefree xi product and the multiplicity
deficit*, §7, equation (14). We normalize the removed factor at s = 1 instead
of s = 1/2. This changes only a constant. Each sign gets half the logarithm
of the paired factor. The excess orders are those of the actual zeta zeros.

The proof differentiates the complex series on bounded open subsets covering
Re s > 1. No Dirichlet expansion for the reduced function is assumed.
-/

noncomputable section
open Zeta23
open LiCriterion hiding logDeriv
open scoped ArithmeticFunction BigOperators
namespace RiemannResearch.Analysis.ReducedZeta
open CompanionPoisson CompanionEndpoint

def excess (ρ : NontrivialZero) : ℝ := (zeroMult ρ.val : ℝ) - 1

def quad (ρ : NontrivialZero) (s : ℂ) : ℂ :=
  (s - 1/2)^2 + (↑(ρ.val.im^2) : ℂ)

def piece (ρ : NontrivialZero) (s : ℂ) : ℂ :=
  (excess ρ : ℂ) / 2 * (Complex.log (quad ρ s) - Complex.log (quad ρ 1))

def slope (ρ : NontrivialZero) (s : ℂ) : ℂ :=
  (excess ρ : ℂ) * (s - 1/2) / quad ρ s

def logExtra (s : ℂ) := ∑' ρ, piece ρ s

def reduced (s : ℂ) : ℂ := riemannZeta s / Complex.exp (logExtra s)

private def region (R : ℝ) : Set ℂ :=
  {s : ℂ | 3 / 4 < s.re} ∩ Metric.ball (1/2 : ℂ) R

private theorem quad_lower (ρ : NontrivialZero) {s : ℂ} (hs : 3 / 4 < s.re) :
    (1:ℝ)/32 ≤ ‖quad ρ s‖ := by
  have hr := Complex.re_le_norm (quad ρ s)
  have hi := Complex.abs_im_le_norm (quad ρ s)
  rw [abs_le] at hi
  simp only [quad, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im] at hr hi ⊢
  obtain ⟨hi₁,hi₂⟩ := hi
  rcases le_or_gt (1/8 : ℝ) s.im with h|h
  · nlinarith [mul_nonneg (show 0 ≤ s.re - 3 / 4 by linarith) (show 0 ≤ s.im by linarith)]
  rcases le_or_gt s.im (-1/8) with k|k
  · nlinarith [mul_nonneg (show 0 ≤ s.re - 3 / 4 by linarith) (show 0 ≤ -s.im by linarith)]
  nlinarith [sq_nonneg ρ.val.im, sq_nonneg (s.re - 3 / 4)]

private theorem piece_deriv (ρ : NontrivialZero) {s : ℂ} (hs : 3 / 4 < s.re) :
    HasDerivAt (piece ρ) (slope ρ s) s := by
  have hslit : quad ρ s ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases h : s.im = 0
    · left
      simp only [quad, pow_two, Complex.add_re, Complex.mul_re, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im, h]
      nlinarith [sq_nonneg ρ.val.im, sq_nonneg (s.re - 3 / 4)]
    · right
      have hq : (quad ρ s).im = 2 * (s.re - 1/2) * s.im := by
        simp [quad, pow_two, Complex.mul_im]
        ring
      rw [hq]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) h
  have hd : HasDerivAt (quad ρ) (2 * (s - 1/2)) s := by
    unfold quad
    simpa using ((((hasDerivAt_id' s).sub_const (1/2 : ℂ)).pow 2).add_const
      (↑(ρ.val.im^2) : ℂ))
  have hh := ((hd.clog hslit).sub_const (Complex.log (quad ρ 1))).const_mul
    ((excess ρ : ℂ)/2)
  convert! hh using 1
  unfold slope
  ring

private theorem major (rh : RiemannHypothesis) {R : ℝ} (hR : 1 < R)
    (ρ : NontrivialZero) {s : ℂ} (hs : s ∈ region R) :
    ‖slope ρ s‖ ≤ (R * (1 + 32 * (1/4 + R^2))) * (excess ρ * weight ρ) := by
  have he : 0 ≤ excess ρ := sub_nonneg.mpr (mult_ge_one ρ)
  have hl := quad_lower ρ hs.1
  have hd : 0 < ‖quad ρ s‖ := by linarith
  have ht : ‖s - 1/2‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hs.2
  have hy : ρ.val.im^2 ≤ ‖quad ρ s‖ + ‖s-1/2‖^2 := by
    have h := norm_sub_le (quad ρ s) ((s-1/2)^2)
    rw [show quad ρ s - (s-1/2)^2 = (↑(ρ.val.im^2) : ℂ) by unfold quad; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_pow] at h
    exact h
  have hkey : 1/4 + ρ.val.im^2 ≤ (1 + 32 * (1/4 + R^2)) * ‖quad ρ s‖ := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht.le 2,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 1/4 + R^2 by positivity)]
  rw [slope, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg he, weight_on_line rh]
  calc
    _ ≤ excess ρ * R / ‖quad ρ s‖ := by gcongr
    _ = (R * excess ρ) * (1 / ‖quad ρ s‖) := by ring
    _ ≤ (R * excess ρ) * ((1 + 32 * (1/4 + R^2)) / (1/4 + ρ.val.im^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ hd (by positivity), one_mul]
      exact hkey
    _ = _ := by ring

theorem logExtra_series (rh : RiemannHypothesis) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun ρ => piece ρ s) ∧ Summable (fun ρ => slope ρ s) ∧
      HasDerivAt logExtra (∑' ρ, slope ρ s) s := by
  let R := ‖s - 1/2‖ + 2
  have hR : 1 < R := by unfold R; linarith [norm_nonneg (s - 1/2)]
  have ho : IsOpen (region R) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hc : Convex ℝ (region R) :=
    ((convex_Ioi (3 / 4 : ℝ)).linear_preimage Complex.reLm).inter
      (convex_ball (1/2 : ℂ) R)
  have h₁ : (1 : ℂ) ∈ region R := by
    refine ⟨by change 3 / 4 < (1 : ℂ).re; norm_num, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, show (1:ℂ)-1/2 = 1/2 by ring]
    norm_num
    linarith
  have hz : s ∈ region R := ⟨by change 3 / 4 < s.re; linarith,
    by rw [Metric.mem_ball, dist_eq_norm]; unfold R; linarith⟩
  have hzero : Summable (fun ρ => piece ρ 1) := by simp [piece]
  have hu : Summable (fun ρ => (R * (1 + 32 * (1/4 + R^2))) * (excess ρ * weight ρ)) :=
    deficit_sum.summable.mul_left _
  have hd : ∀ ρ, ∀ z ∈ region R, HasDerivAt (piece ρ) (slope ρ z) z :=
    fun ρ _ h => piece_deriv ρ h.1
  have hb := fun ρ z (h : z ∈ region R) => major rh hR ρ h
  exact ⟨summable_of_summable_hasDerivAt_of_isPreconnected hu ho hc.isPreconnected
      hd hb h₁ hzero hz,
    Summable.of_norm_bounded hu (fun ρ => hb ρ s hz),
    hasDerivAt_tsum_of_isPreconnected hu ho hc.isPreconnected hd hb h₁ hzero hz⟩

/-- All terms are determined by the original zeta function. -/
theorem logDeriv_eq (rh : RiemannHypothesis) {s : ℂ} (hs : 1 < s.re) :
    -logDeriv reduced s = -logDeriv riemannZeta s + ∑' ρ, slope ρ s := by
  have hd := (logExtra_series rh hs).2.2.cexp
  have hne : s ≠ 1 := by intro e; rw [e, Complex.one_re] at hs; exact lt_irrefl _ hs
  unfold reduced
  rw [logDeriv_div (g:=fun z => Complex.exp (logExtra z)) s
    (riemannZeta_ne_zero_of_one_le_re hs.le)
    (Complex.exp_ne_zero _) (differentiableAt_riemannZeta hne) hd.differentiableAt,
    logDeriv_apply (fun z => Complex.exp (logExtra z)), hd.deriv]
  rw [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  ring

/-- The two absolutely convergent sums, including the full signed correction. -/
theorem prime_and_excess (rh : RiemannHypothesis) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun j => (Λ j : ℂ)) s ∧ Summable (fun ρ => slope ρ s) ∧
    -logDeriv reduced s = LSeries (fun j => (Λ j : ℂ)) s + ∑' ρ, slope ρ s := by
  refine ⟨ArithmeticFunction.LSeriesSummable_vonMangoldt hs, (logExtra_series rh hs).2.1, ?_⟩
  rw [logDeriv_eq rh hs, logDeriv_apply,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  ring

/-- The real-axis specialization of equation (14). -/
theorem real_axis (rh : RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    -logDeriv reduced (x : ℂ) = -logDeriv riemannZeta (x : ℂ) +
      (↑((full (x-1/2) - mass (x-1/2)) / (x-1/2)) : ℂ) := by
  rw [logDeriv_eq rh (s:=(x:ℂ)) (by simpa using hx),
    ← (miss_sum rh (q:=x-1/2) (by linarith)).tsum_eq,
    ← tsum_div_const, Complex.ofReal_tsum]
  congr 1
  apply tsum_congr
  intro ρ
  have hp : (x : ℂ) - 1/2 ≠ 0 := by
    exact sub_ne_zero.mpr (by intro h; have hh := congrArg Complex.re h; norm_num at hh; linarith)
  unfold slope quad miss pulse excess
  push_cast
  field_simp

end RiemannResearch.Analysis.ReducedZeta
