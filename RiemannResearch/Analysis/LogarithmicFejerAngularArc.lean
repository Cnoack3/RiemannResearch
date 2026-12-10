import RiemannResearch.Analysis.LogarithmicFejerLocalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Angular coordinates for the fractional Fejér central arc

On the unit circle probability Haar measure is Lebesgue measure in a period of
length one. The chord at angular radius r is 2 sin(πr) for 0 ≤ r ≤ 1 / 2.
-/

noncomputable section
open Set MeasureTheory AddCircle Filter
open scoped Topology
namespace RiemannResearch.Analysis.FractionalFejer

theorem fourier_coe_re (h : ℤ) (x : ℝ) :
    (fourier h (x : Circle₁)).re = Real.cos (2*Real.pi*h*x) := by
  have he : fourier h (x : Circle₁) =
      Complex.exp (((2*Real.pi*h*x : ℝ) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I_re]

theorem chord_coe_eq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    chord (x : Circle₁) = 2 * Real.sin (Real.pi * |x|) := by
  let z : ℂ := fourier 1 (x : Circle₁)
  have hn : ‖z‖ = 1 := Circle.norm_coe _
  have hnorm : z.re*z.re + z.im*z.im = 1 := by
    have ht := Complex.sq_norm z
    rw [hn, Complex.normSq_apply] at ht
    nlinarith
  have hs : 0 ≤ Real.sin (Real.pi*|x|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
  have hre : z.re = Real.cos (2*(Real.pi*|x|)) := by
    have h := fourier_coe_re 1 x
    by_cases h0 : 0 ≤ x
    · simpa [z, abs_of_nonneg h0, mul_assoc] using h
    · simpa [z, abs_of_neg (lt_of_not_ge h0), mul_assoc] using h
  rw [Real.cos_two_mul] at hre
  have hz : ‖1-z‖^2 = (2*Real.sin (Real.pi*|x|))^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*|x|)]
  change ‖1-z‖ = _
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hz

theorem angular_chord_bounds {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1 / 2) :
    4*r ≤ chord (r : Circle₁) ∧ chord (r : Circle₁) ≤ 2*Real.pi*r := by
  rw [chord_coe_eq (by rwa [abs_of_nonneg hr]), abs_of_nonneg hr]
  have hp := Real.pi_pos
  have ha := Real.mul_le_sin (show 0 ≤ Real.pi*r by positivity)
    (show Real.pi*r ≤ Real.pi/2 by nlinarith [mul_le_mul_of_nonneg_left hh hp.le])
  have he : 2 / Real.pi * (Real.pi*r) = 2*r := by field_simp
  rw [he] at ha
  constructor <;> nlinarith [Real.sin_le (show 0 ≤ Real.pi*r by positivity)]

private theorem mem_arc_coe {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) (hx : |x| ≤ 1 / 2) :
    (x : Circle₁) ∈ centralArc (chord (r : Circle₁)) ↔ |x| < r := by
  change chord (x : Circle₁) < chord (r : Circle₁) ↔ _
  rw [chord_coe_eq hx, chord_coe_eq (by rwa [abs_of_nonneg hr]), abs_of_nonneg hr]
  have hm {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) :
      Real.pi*y ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hy],
     by nlinarith [mul_le_mul_of_nonneg_left hy' Real.pi_pos.le]⟩
  have hmono := Real.strictMonoOn_sin.lt_iff_lt (hm (abs_nonneg _) hx) (hm hr hr')
  simp only [mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
    hmono, mul_lt_mul_iff_right₀ Real.pi_pos]

/-- The endpoints have Haar measure zero, including at angular radius one half. -/
theorem integral_centralArc_eq_interval {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (f : Circle₁ → ℝ) :
    (∫ t in centralArc (chord (r : Circle₁)), f t ∂haarAddCircle) =
      ∫ x in -r..r, f (x : Circle₁) := by
  classical
  let S := centralArc (chord (r : Circle₁))
  let I := Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)+1)
  have hsub : Ioc (-r) r ⊆ I := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hs : MeasurableSet S := measurableSet_centralArc _
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ r := by simp [ae_iff]
  rw [← integral_indicator hs, integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.integral_preimage 1 (-(1 / 2 : ℝ)),
    intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  change (∫ x in I, S.indicator f (x : Circle₁)) = _
  calc
    _ = ∫ x in I, (Ioc (-r) r).indicator (fun a : ℝ => f (a : Circle₁)) x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet I from measurableSet_Ioc),
        ae_restrict_of_ae (μ := volume) hne] with x hx hxr
      have hhalf : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hm : (x : Circle₁) ∈ S ↔ x ∈ Ioc (-r) r := by
        rw [show ((x : Circle₁) ∈ S) ↔ |x| < r from mem_arc_coe hr hr' hhalf, abs_lt]
        exact and_congr_right fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h hxr⟩
      by_cases h : x ∈ Ioc (-r) r
      · simp [h, hm.mpr h]
      · simp [h, mt hm.mp h]
    _ = _ := by rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]

end RiemannResearch.Analysis.FractionalFejer
