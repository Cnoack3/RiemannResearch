import RiemannResearch.Analysis.FZFlatMollifier
import RiemannResearch.Analysis.FZVerticalMoment
import RiemannResearch.Analysis.FZSampleCriterion
import RiemannResearch.Analysis.ActualInghamRightMoment
import RiemannResearch.RH.WeilExplicitFormula.RvM.ZetaGrowth
import Mathlib.Tactic

/-!
# Actual analytic estimates for the logarithmically tapered Möbius product

See RH / FZPhaseSelberg.md, Section 4. On the right boundary use the exact
Möbius tail on every sharp summand. This keeps the exponent R - 1 / 2 at
real part R + 1 / 2. No discrete or continuous moment is assumed here.
-/

noncomputable section
open Set Filter MeasureTheory Metric Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval

open InghamMollifier

def flatError (X Y : ℕ) (s : ℂ) := riemannZeta s * flatMollifier X Y s - 1

theorem flatError_average {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y) (s : ℂ) :
    flatError X Y s = ∑ k ∈ Finset.Ico X Y, (taperWeight X Y k : ℂ) *
      (riemannZeta s * mollifier k s - 1) := by
  simp only [flatError, flatMollifier, Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib]
  rw [← Complex.ofReal_sum, taper_sum hx hy, Complex.ofReal_one]
  exact congrArg (fun z : ℂ => z - 1) (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)

theorem flat_average_bound {X Y : ℕ} {g : ℕ → ℂ} {D : ℝ}
    (hx : 1 ≤ X) (hy : X < Y) (h : ∀ k ∈ Finset.Ico X Y, ‖g k‖ ≤ D) :
    ‖∑ k ∈ Finset.Ico X Y, (taperWeight X Y k : ℂ) * g k‖ ≤ D := by
  refine (norm_sum_le _ _).trans ?_
  have hh : ∑ k ∈ Finset.Ico X Y, taperWeight X Y k * D = D := by
    rw [← Finset.sum_mul, taper_sum hx hy, one_mul]
  refine le_trans ?_ hh.le
  apply Finset.sum_le_sum
  intro k hk
  have h0 := taper_nonneg hx hy hk
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (h k hk) h0

theorem flatMollifier_le {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y)
    {s : ℂ} (hs : 0 ≤ s.re) : ‖flatMollifier X Y s‖ ≤ (Y : ℝ) := by
  apply flat_average_bound (g := fun k => mollifier k s) hx hy
  intro k hk
  unfold mollifier
  refine (norm_sum_le _ _).trans ?_
  have h : ∑ _n ∈ Finset.Icc 1 k, (1 : ℝ) ≤ (Y : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    exact_mod_cast (show k + 1 - 1 ≤ Y by have := (Finset.mem_Ico.mp hk).2; omega)
  refine le_trans ?_ h
  apply Finset.sum_le_sum
  intro n hn
  have hn' := (Finset.mem_Icc.mp hn).1
  rw [norm_mul, Complex.norm_exp]
  have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  refine mul_le_one₀ hμ (Real.exp_pos _).le ?_
  rw [Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (Real.log_nonneg (by exact_mod_cast hn'))

/-- Uniform in the ordinate, including the entire vertical right face. -/
theorem flatError_right {X Y : ℕ} (hx : 1 ≤ X) (hy : X < Y)
    {s : ℂ} (hs : 2 ≤ s.re) :
    ‖flatError X Y s‖ ≤ 2 * Real.exp (-(s.re - 1) * Real.log X) := by
  rw [flatError_average hx hy]
  apply flat_average_bound (g := fun k => riemannZeta s * mollifier k s - 1) hx hy
  intro k hk
  have h1 : 1 < s.re := by linarith
  have hX : 0 < (X : ℝ) := by exact_mod_cast hx
  have hk' := (Finset.mem_Ico.mp hk).1
  have hXk : (X : ℝ) ≤ k := by exact_mod_cast hk'
  have hk0 := hX.trans_le hXk
  have hz : ‖riemannZeta s‖ ≤ 2 :=
    (norm_riemannZeta_le_integral_test h1).trans (by
      have h := (div_le_one (by linarith : 0 < s.re - 1)).mpr (by linarith : 1 ≤ s.re - 1)
      linarith)
  refine (mollifier_error_norm_le h1 (hx.trans hk')).trans ?_
  refine mul_le_mul hz ?_ (by positivity) (by norm_num)
  refine (div_le_self (by positivity : 0 ≤ (k : ℝ) ^ (1 - s.re))
    (by linarith : 1 ≤ s.re - 1)).trans ?_
  rw [Real.rpow_def_of_pos hk0, Real.exp_le_exp, mul_comm (Real.log _),
    show -(s.re - 1) = 1 - s.re by ring]
  exact mul_le_mul_of_nonpos_left (Real.log_le_log hX hXk) (by linarith)

def unscale (L t : ℝ) (z : ℂ) : ℂ := linePoint t + z / (L : ℂ)

theorem unscale_re (L t : ℝ) (z : ℂ) :
    (unscale L t z).re = 1 / 2 + z.re / L := by simp [unscale, linePoint]

theorem unscale_im (L t : ℝ) (z : ℂ) :
    (unscale L t z).im = t + z.im / L := by simp [unscale, linePoint]

theorem unscale_scaled {L : ℝ} (hL : 0 < L) (t : ℝ) (s : ℂ) :
    unscale L t (scaled L t s) = s := by
  have h : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  unfold unscale scaled linePoint
  field_simp
  ring

def flatSample (X Y : ℕ) (L t : ℝ) (z : ℂ) := flatError X Y (unscale L t z)

theorem flatSample_represents {L : ℝ} (hL : 0 < L) (X Y : ℕ) (t : ℝ) :
    Represents L t (flatSample X Y L t) := by
  refine ⟨flatMollifier X Y, flat_analytic X Y, fun s => ?_⟩
  rw [flatSample, unscale_scaled hL]
  rfl

theorem flatSample_axis {L t : ℝ} {z : ℂ} (hz : z.re = 0) (X Y : ℕ) :
    flatSample X Y L t z = productError X Y (t + z.im / L) := by
  have h : unscale L t z = linePoint (t + z.im / L) := by
    apply Complex.ext <;> simp [unscale_re, unscale_im, hz, linePoint]
  rw [flatSample, h]
  rfl

theorem unscale_height {L t H : ℝ} (hl : 0 < L) (ht : H + 1 ≤ t) {z : ℂ}
    (hi : |z.im| ≤ H * L) :
    1 ≤ (unscale L t z).im ∧ |(unscale L t z).im| ≤ t + H := by
  have h : |z.im / L| ≤ H := by rw [abs_div, abs_of_pos hl]; exact (div_le_iff₀ hl).mpr hi
  rw [unscale_im]
  have h' := abs_le.mp h
  have h₁ : 1 ≤ t + z.im / L := by linarith
  rw [abs_of_pos (by linarith : 0 < t + z.im / L)]
  constructor <;> linarith

theorem flatSample_analytic {L t H : ℝ} (hl : 0 < L) (ht : H + 1 ≤ t)
    (X Y : ℕ) (a b : ℝ) :
    AnalyticOnNhd ℂ (flatSample X Y L t) (slab a b (H * L)) := by
  intro z hz
  have hh := (unscale_height hl ht hz.2.2).1
  have hn : unscale L t z ≠ 1 := by intro h; rw [h, Complex.one_im] at hh; linarith
  have h : AnalyticAt ℂ (unscale L t) z := by unfold unscale; fun_prop
  exact (((analyticAt_riemannZeta hn).mul (flat_analytic X Y _)).sub analyticAt_const).comp h

theorem flatSample_growth {X Y : ℕ} {T t H R : ℝ} (hx : 1 ≤ X) (hy : X < Y)
    (hY : (Y : ℝ) ≤ T) (hT : 1 < T) (hH : H + 1 ≤ T) (ht : H + 1 ≤ t) (ht' : t ≤ T + 1)
    {z : ℂ} (hz : z ∈ slab (-(Real.log T) / 4) (R * Real.log T) (H * Real.log T)) :
    ‖flatSample X Y (Real.log T) t z‖ ≤ 14 * T ^ 2 := by
  have hl := Real.log_pos hT
  let s := unscale (Real.log T) t z
  have hσ : 1 / 4 ≤ s.re := by
    unfold s
    rw [unscale_re]
    have h : -(1 / 4 : ℝ) ≤ z.re / Real.log T :=
      (le_div_iff₀ hl).mpr (by linarith [hz.1])
    linarith
  obtain ⟨h, h'⟩ := unscale_height hl ht hz.2.2
  have hv : 1 ≤ |s.im| := h.trans (le_abs_self _)
  have hv' : |s.im| ≤ 2 * T := h'.trans (by linarith)
  have he := RvM.riemannZeta_linear_growth (by norm_num : (0 : ℝ) < 1 / 4) hσ hv
  have hζ : ‖riemannZeta s‖ ≤ 13 * T := by linarith
  have hm : ‖flatMollifier X Y s‖ ≤ T := (flatMollifier_le hx hy (by linarith : 0 ≤ s.re)).trans hY
  refine (norm_sub_le (riemannZeta s * flatMollifier X Y s) 1).trans ?_
  rw [norm_mul, norm_one]
  have hp := mul_le_mul hζ hm (norm_nonneg _) (by linarith)
  nlinarith

theorem flatSample_right {X Y : ℕ} {L R p : ℝ} (hx : 1 ≤ X) (hy : X < Y)
    (hl : 0 < L) (hR : 2 ≤ R) (hX : p * L ≤ Real.log X) (t : ℝ) {z : ℂ} (hz : z.re = R * L) :
    ‖flatSample X Y L t z‖ ^ 2 ≤ 4 * Real.exp (-(2 * p * (R - 1 / 2)) * L) := by
  have he : (unscale L t z).re = 1 / 2 + R := by rw [unscale_re, hz, mul_div_cancel_right₀ _ hl.ne']
  have h := flatError_right hx hy (by rw [he]; linarith : 2 ≤ (unscale L t z).re)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [he, mul_pow, sq (Real.exp _), ← Real.exp_add, show (2 : ℝ) ^ 2=4 by norm_num]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : 0 ≤ R - 1 / 2)]

#print axioms flatSample_right
#print axioms flatSample_growth

end RiemannResearch.Analysis.FZInterval
