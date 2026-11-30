import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Parabolic probe in the frequency representation of sine-pair energy

With Fourier phase `exp (-2 π i u x)`, the convolution multiplier for the
squared sinc is the triangular weight on [-1,1]. Here we evaluate the
associated frequency-side energy for an explicit compactly supported probe.
The identification with the sine-process pair expectation by Plancherel and
the factorial moment formula is a separate step. For the sine-weighted Hilbert
space see Carneiro–Chandee–Littmann–Milinovich, arXiv:1406.5462.
-/

noncomputable section
open MeasureTheory
open scoped Interval
namespace RiemannResearch.Analysis.ParabolicProbeEnergy

/-- Compact Fourier amplitude on the interval of length `B` centered at zero. -/
def amplitude (B x : ℝ) : ℝ :=
  6 * max ((B / 2) ^ 2 - x ^ 2) 0 / B ^ 3

/-- Full-line autocorrelation of the Fourier amplitude. -/
def overlap (B s : ℝ) : ℝ := ∫ x : ℝ, amplitude B x * amplitude B (x + s)

/-- The triangular multiplier on the positive half, doubled by symmetry. -/
def tentEnergy (B : ℝ) : ℝ :=
  2 * ∫ s in (0 : ℝ)..1, (1 - s) * (overlap B 0 - overlap B s)

private theorem amplitude_in_band {B x : ℝ} (hl : -(B / 2) ≤ x)
    (hr : x ≤ B / 2) :
    amplitude B x = 6 * ((B / 2) ^ 2 - x ^ 2) / B ^ 3 := by
  have h := mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ B / 2 + x by linarith)
  rw [amplitude, max_eq_left (by nlinarith : (0 : ℝ) ≤ (B / 2) ^ 2 - x ^ 2)]

private theorem amplitude_ne_band {B x : ℝ} (hB : 0 < B) (hx : amplitude B x ≠ 0) :
    -(B / 2) < x ∧ x < B / 2 := by
  have h : 0 < (B / 2) ^ 2 - x ^ 2 := by
    by_contra! hh
    exact hx (by simp [amplitude, max_eq_right hh])
  constructor
  · by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ -x - B / 2 by linarith)
      (show 0 ≤ -x + B / 2 by linarith)]
  · by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ x - B / 2 by linarith)
      (show 0 ≤ x + B / 2 by linarith)]

theorem amplitude_integral {B : ℝ} (hB : 0 < B) : ∫ x : ℝ, amplitude B x = 1 := by
  let lo : ℝ := -(B/2)
  let hi : ℝ := B/2
  have hb : lo ≤ hi := by dsimp [lo, hi]; linarith
  have hs : Function.support (amplitude B) ⊆ Set.Ioc lo hi := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := amplitude_ne_band hB hx
    exact ⟨hx1, hx2.le⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  calc
    _ = ∫ x in lo..hi, (6 * (B / 2)^2 / B^3) * x^0 + (-6 / B^3) * x^2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le hb
      intro x hx
      rw [amplitude_in_band hx.1.le hx.2.le]
      field_simp [hB.ne']
      ring
    _ = 1 := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
      dsimp [lo, hi]
      push_cast
      field_simp [hB.ne']
      ring

theorem overlap_eq {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) (hsB : s ≤ B) :
    overlap B s = 6 / (5 * B) - 6 * s^2 / B^3 + 6 * s^3 / B^4 -
      6 * s^5 / (5 * B^6) := by
  let lo : ℝ := -(B/2)
  let hi : ℝ := B/2 - s
  have hbound : lo ≤ hi := by dsimp [lo, hi]; linarith
  have hsup : Function.support (fun x => amplitude B x * amplitude B (x+s)) ⊆
      Set.Ioc lo hi := by
    intro x hx
    change amplitude B x * amplitude B (x+s) ≠ 0 at hx
    have hx1 := (amplitude_ne_band hB (left_ne_zero_of_mul hx)).1
    have hx2 := (amplitude_ne_band hB (right_ne_zero_of_mul hx)).2
    exact ⟨hx1, by dsimp [hi]; linarith⟩
  unfold overlap
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsup]
  calc
    _ = ∫ x in lo..hi, (36/B^6) * (
          ((B/2)^4 - (B/2)^2 * s^2) * x^0 +
          (-(B^2)*s/2) * x^1 + (s^2-B^2/2) * x^2 + (2*s) * x^3 + x^4) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hbound
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      dsimp [lo, hi] at hx1 hx2
      dsimp only
      rw [amplitude_in_band hx1.le (by linarith),
        amplitude_in_band (x := x+s) (by linarith) (by linarith)]
      field_simp [hB.ne'] <;> ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
      dsimp [lo, hi]
      push_cast
      field_simp [hB.ne'] <;> ring

/-- Exact value of the compact parabolic probe in the frequency-side sine form. -/
theorem tentEnergy_eq {B : ℝ} (hB : 1 ≤ B) :
    tentEnergy B = 1 / B^3 - 3 / (5 * B^4) + 2 / (35 * B^6) := by
  have hpos : 0 < B := by linarith
  unfold tentEnergy
  calc
    _ = 2 * ∫ s in (0:ℝ)..1,
        (6/B^3) * s^2 + (-6/B^3-6/B^4) * s^3 + (6/B^4) * s^4 +
          (6/(5*B^6)) * s^5 + (-6/(5*B^6)) * s^6 := by
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro s hs
      dsimp only
      rw [overlap_eq hpos (le_refl 0) hpos.le, overlap_eq hpos hs.1.le (hs.2.le.trans hB)]
      field_simp [hpos.ne'] <;> ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      norm_num
      <;> field_simp [hpos.ne'] <;> ring

theorem tentEnergy_le {B : ℝ} (hB : 1 ≤ B) : tentEnergy B ≤ 1 / B^3 := by
  rw [tentEnergy_eq hB]
  have h2 : 1 ≤ B^2 := by nlinarith [sq_nonneg (B-1)]
  have hpos : 0 < B := by linarith
  have ht : 2 / (35 * B^6) ≤ 3 / (5 * B^4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ B^4 by positivity) (sub_nonneg.mpr h2),
      show 0 ≤ B^4 by positivity]
  linarith

end RiemannResearch.Analysis.ParabolicProbeEnergy
