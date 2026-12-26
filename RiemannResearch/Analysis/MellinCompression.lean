import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import RiemannResearch.Analysis.FourierL1L2Plancherel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import RiemannResearch.Analysis.MellinBoundaryWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translated Fourier compression

Mixed Research Program paper-2735, continuing draft paper-2754.
Fourier normalization uses physical angular frequency t and Mathlib frequency t/(2π).
-/

noncomputable section
open MeasureTheory Set FourierTransform
namespace RiemannResearch.Analysis.MellinCompression
open RiemannResearch.Analysis.MellinBoundary

theorem triangle_normalization {B : ℝ} (hb : 0 < B) (m : ℝ) (G : ℝ → ℂ)
    (hG : IntegrableOn (fun u => ‖G u‖ ^ 2) (Icc (-B) B)) :
    (2 * Real.pi * m/B)/(2 * Real.pi) ^ 2 *
      (∫ y in band B, ∫ x in band B, ‖G (x - y)‖ ^ 2) =
    m/(2 * Real.pi) * ((∫ u in Icc (-B) B, (B-|u|)*‖G u‖ ^ 2)/B) := by
  rw [difference_integral hb.le hG]
  field_simp

theorem sandwich_integral {E : Set ℝ} {m U A : ℝ} (hU : 0 < U) (hm : 0 ≤ m)
    (R H : ℝ → ℝ)
    (hr : IntegrableOn (fun t => (R t) ^ 2) E)
    (hh : IntegrableOn (fun t => (H t) ^ 2) E)
    (hc : ∀ t, (R t) ^ 2 ≤ m * (H t) ^ 2)
    (hp : (∫ t in E, (H t) ^ 2) ≤ m * A / (2 * Real.pi)) :
    (∫ t in E, (R t) ^ 2) / U ≤ m ^ 2 * A / (2 * Real.pi * U) := by
  have c := integral_mono hr (hh.const_mul m) hc
  rw [integral_const_mul] at c
  calc
    _ ≤ (m * (m*A/(2 * Real.pi))) / U :=
      div_le_div_of_nonneg_right (c.trans (mul_le_mul_of_nonneg_left hp hm)) hU.le
    _ = _ := by field_simp

/-- The Fourier row may include any spatial phase of modulus one.
The square mass on the difference band has the exact triangular weight. -/
theorem translated_triangle {B : ℝ} (hb : 0 < B) (m : ℝ) (G : ℝ → ℂ)
    (hG : IntegrableOn (fun u => ‖G u‖ ^ 2) (Icc (-B) B))
    (f : ℝ → ℝ → ℂ)
    (h₁ : ∀ y ∈ band B, Integrable (f y))
    (h₂ : ∀ y ∈ band B, MemLp (f y) 2)
    (habs : ∀ y ∈ band B, ∀ x, ‖f y x‖ ^ 2 =
      (band B).indicator (fun z => ‖G (z - y)‖ ^ 2) x) :
    (2 * Real.pi * m / B) / (2 * Real.pi)^3 *
      (∫ y in band B, ∫ t : ℝ, ‖𝓕 (f y) ((2 * Real.pi)⁻¹ * t)‖ ^ 2) =
    m / (2 * Real.pi) *
      ((∫ u in Icc (-B) B, (B - |u|) * ‖G u‖ ^ 2) / B) := by
  have hI : MeasurableSet (band B) := measurableSet_Icc
  have he : (∫ y in band B, ∫ t : ℝ, ‖𝓕 (f y) ((2 * Real.pi)⁻¹ * t)‖ ^ 2) =
      ∫ y in band B, (2 * Real.pi) *
        (∫ x in band B, ‖G (x - y)‖ ^ 2) := by
    apply setIntegral_congr_fun hI
    intro y hy
    have hs := Measure.integral_comp_mul_left
      (fun u : ℝ => ‖𝓕 (f y) u‖ ^ 2) (2 * Real.pi)⁻¹
    rw [inv_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul,
      RiemannResearch.Analysis.integral_norm_sq_fourier_of_integrable
        (h₁ y hy) (h₂ y hy)] at hs
    simp_rw [habs y hy, integral_indicator hI] at hs
    exact hs
  rw [he, integral_const_mul, ← triangle_normalization hb m G hG]
  field_simp [Real.pi_ne_zero]


/-- From the ideal inequality and the available energy of the middle
factor, pass to the RMS trace estimate on a window of length U. -/
theorem sandwich_trace_rms {E : Set ℝ} {m U A : ℝ} (hU : 0 < U) (hm : 0 ≤ m)
    (R H : ℝ → ℝ)
    (hr : IntegrableOn (fun t => (R t) ^ 2) E)
    (hh : IntegrableOn (fun t => (H t) ^ 2) E)
    (hc : ∀ t, (R t) ^ 2 ≤ m * (H t) ^ 2)
    (hp : (∫ t in E, (H t) ^ 2) ≤ m * A / (2 * Real.pi)) :
    Real.sqrt ((∫ t in E, (R t) ^ 2) / U) ≤
      m * Real.sqrt (A / (2 * Real.pi * U)) := by
  have h := Real.sqrt_le_sqrt (sandwich_integral hU hm R H hr hh hc hp)
  rwa [mul_div_assoc, Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm] at h

/-- The window schedule yields a bound independent of the growth of
the triangular energy as m varies. -/
theorem cubic_rms {m U A : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (hu : m ^ 4 * (1 + A) ≤ U) :
    m * Real.sqrt (A / (2 * Real.pi * U)) ≤ 1 / m := by
  have hU : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h : m ^ 4 * A ≤ 2 * Real.pi * U := by
    calc
      _ ≤ m ^ 4 * (1 + A) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ U := hu
      _ ≤ _ := le_mul_of_one_le_left hU.le hp
  rw [show m * Real.sqrt (A / (2 * Real.pi * U)) =
    Real.sqrt (m ^ 2 * (A / (2 * Real.pi * U))) by
      rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- A clipped displacement is controlled at the center of a sinc row. -/
theorem clipped_displacement (x y : ℝ) :
    min 1 |y| ≤ |x| + min 1 |y - x| := by
  rcases le_total 1 |y - x| with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by
      simpa only [show x + (y - x) = y by ring] using abs_add_le x (y - x))

/-- Signed arithmetic multiplier compared with a scalar, against a
nonnegative kernel weight. The two integral budgets are separate. -/
theorem dyadic_multiplier_comparison {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (b w tail : α → ℝ) (g δ M J : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hδ : 0 ≤ δ)
    (hb : ∀ z, |b z - g| ≤ δ + tail z)
    (hw' : Integrable w μ) (ht : Integrable (fun z => tail z * w z) μ)
    (hi : Integrable (fun z => |b z - g| * w z) μ)
    (hm : (∫ z, w z ∂μ) ≤ M) (hj : (∫ z, tail z * w z ∂μ) ≤ J) :
    (∫ z, |b z - g| * w z ∂μ) ≤ δ * M + J := by
  have h := integral_mono hi ((hw'.const_mul δ).add ht)
    (show ∀ z, |b z - g| * w z ≤ δ * w z + tail z * w z from fun z => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hb z) (hw z))
  simp only [Pi.add_apply] at h
  rw [integral_add (hw'.const_mul δ) ht, integral_const_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hm hδ) hj)


/-- The exact Laplace factor from the n-th dyadic interval. In the
centered sum use w = 1 + z and n ≥ 2 so the lower endpoint is nonnegative. -/
theorem dyadic_laplace_factor {n : ℝ} (hn : 0 < n) {w : ℂ} (hw : w ≠ 0) :
    (∫ t in Real.log (n / 2)..Real.log n, Complex.exp (-w * t)) =
      (Complex.exp (w * Real.log 2) - 1) / w * Complex.exp (-w * Real.log n) := by
  rw [integral_exp_mul_complex (neg_ne_zero.mpr hw), Real.log_div hn.ne' (by positivity),
    Complex.ofReal_sub, show -w * ((Real.log n : ℂ) - Real.log 2) =
      -w * Real.log n + w * Real.log 2 by ring, Complex.exp_add]
  field_simp
  <;> ring

/-- An actual compactly supported row for continuous boundary data and
a continuous unit phase. The previous row theorem also permits rough rows. -/
def row (B : ℝ) (G ψ : ℝ → ℂ) (y : ℝ) : ℝ → ℂ :=
  (band B).indicator fun x => G (x - y) * ψ x

theorem continuous_rows {B : ℝ} (hb : 0 < B) (m : ℝ) (G ψ : ℝ → ℂ)
    (hg : Continuous G) (hψ : Continuous ψ) (hu : ∀ x, ‖ψ x‖ = 1) :
    (2 * Real.pi * m / B) / (2 * Real.pi)^3 *
      (∫ y in band B, ∫ t : ℝ, ‖𝓕 (row B G ψ y) ((2 * Real.pi)⁻¹ * t)‖ ^ 2) =
    m / (2 * Real.pi) *
      ((∫ u in Icc (-B) B, (B - |u|) * ‖G u‖ ^ 2) / B) := by
  have hI : MeasurableSet (band B) := measurableSet_Icc
  have hc (y : ℝ) : Continuous (fun x => G (x - y) * ψ x) := by fun_prop
  have h₁ (y : ℝ) : Integrable (row B G ψ y) :=
    (integrable_indicator_iff hI).mpr ((hc y).integrableOn_Icc)
  have ha (y x : ℝ) : ‖row B G ψ y x‖ ^ 2 =
      (band B).indicator (fun z => ‖G (z - y)‖ ^ 2) x := by
    by_cases hx : x ∈ band B <;> simp [row, hx, norm_mul, hu]
  have h₂ (y : ℝ) : MemLp (row B G ψ y) 2 := by
    apply (memLp_two_iff_integrable_sq_norm (h₁ y).aestronglyMeasurable).mpr
    simp_rw [ha y]
    apply (integrable_indicator_iff hI).mpr
    exact (show Continuous (fun x : ℝ => ‖G (x - y)‖ ^ 2) by fun_prop).integrableOn_Icc
  exact translated_triangle hb m G ((hg.norm.pow 2).integrableOn_Icc)
    (row B G ψ) (fun y _ => h₁ y) (fun y _ => h₂ y) (fun y _ => ha y)

end RiemannResearch.Analysis.MellinCompression
