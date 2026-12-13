import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative logarithmic stability

A relative additive error of at most one half preserves positivity and
controls the logarithm with the explicit factor two. The two orientations
of `log x ≤ x - 1` supply the upper and lower bounds.

Source: user-provided quantitative prefactor argument. These are elementary
real inequalities; no distributional or arithmetic assumptions enter.
-/

namespace RiemannResearch.Analysis

/-- An error at most half a positive reference value preserves positivity. -/
theorem pos_of_abs_sub_le_half {p F η : ℝ} (hF : 0 < F)
    (herror : |p - F| ≤ η) (hhalf : η ≤ F / 2) : 0 < p := by
  have hlow := (abs_le.mp herror).1
  linarith

/-- Logarithmic stability with an explicit relative error. The error budget
is automatically nonnegative from the additive error hypothesis. -/
theorem abs_log_sub_le_two_mul_div {p F η : ℝ} (hF : 0 < F)
    (herror : |p - F| ≤ η) (hhalf : η ≤ F / 2) :
    |Real.log p - Real.log F| ≤ 2 * η / F := by
  have hη : 0 ≤ η := (abs_nonneg _).trans herror
  obtain ⟨hlow, hupp⟩ := abs_le.mp herror
  have hphalf : F / 2 ≤ p := by linarith
  have hp : 0 < p := (half_pos hF).trans_le hphalf
  have hlogp := Real.log_le_sub_one_of_pos (div_pos hp hF)
  rw [Real.log_div hp.ne' hF.ne'] at hlogp
  have hlogF := Real.log_le_sub_one_of_pos (div_pos hF hp)
  rw [Real.log_div hF.ne' hp.ne'] at hlogF
  have hu : p / F - 1 ≤ 2 * η / F := by
    calc
      p / F - 1 = (p - F) / F := by field_simp
      _ ≤ (2 * η) / F := div_le_div_of_nonneg_right (by linarith) hF.le
  have hl : F / p - 1 ≤ 2 * η / F := by
    calc
      F / p - 1 = (F - p) / p := by field_simp
      _ ≤ η / p := div_le_div_of_nonneg_right (by linarith) hp.le
      _ ≤ (2 * η) / F := (div_le_div_iff₀ hp hF).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hphalf hη])
  apply abs_le.mpr
  constructor
  · linarith only [hlogF, hl]
  · exact hlogp.trans hu

/-- Exact product centering before any logarithmic estimate. -/
theorem neg_log_sub_log_eq_neg_log_mul {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    -Real.log B - Real.log A = -Real.log (A * B) := by
  rw [Real.log_mul hA hB]
  ring

/-- An additive estimate for the product yields the centered logarithmic
estimate, with a positive unnormalized observation. -/
theorem centered_log_error_le {A B F η : ℝ} (hA : 0 < A) (hF : 0 < F)
    (herror : |A * B - F| ≤ η) (hhalf : η ≤ F / 2) :
    0 < B ∧ |(-Real.log B - Real.log A) + Real.log F| ≤ 2 * η / F := by
  have hAB : 0 < A * B := pos_of_abs_sub_le_half hF herror hhalf
  have hB : 0 < B := by
    by_contra! hB
    exact (not_le_of_gt hAB) (mul_nonpos_of_nonneg_of_nonpos hA.le hB)
  refine ⟨hB, ?_⟩
  calc
    |(-Real.log B - Real.log A) + Real.log F| =
        |-(Real.log (A * B) - Real.log F)| := by
      rw [neg_log_sub_log_eq_neg_log_mul hA.ne' hB.ne']
      congr 1
      ring
    _ = |Real.log (A * B) - Real.log F| := abs_neg _
    _ ≤ 2 * η / F := abs_log_sub_le_two_mul_div hF herror hhalf

/-- A positive reference CDF at most one gives a nonnegative density margin. -/
theorem log_margin_nonneg {f h : ℝ} (hf : 0 < f) (hf1 : f ≤ 1) (hh : 0 ≤ h) :
    0 ≤ -Real.log f + h := by
  have hlog : Real.log f ≤ 0 := by
    simpa only [Real.log_one] using Real.log_le_log hf hf1
  linarith only [hlog, hh]

/-- Tuning an exponential margin to a positive reference value removes
that value exactly from the relative exceptional error. -/
theorem exp_neg_log_margin_div {f h : ℝ} (hf : 0 < f) :
    Real.exp (-(-Real.log f + h)) / f = Real.exp (-h) := by
  rw [show -(-Real.log f + h) = Real.log f + -h by ring,
    Real.exp_add, Real.exp_log hf]
  field_simp [hf.ne']

end RiemannResearch.Analysis
