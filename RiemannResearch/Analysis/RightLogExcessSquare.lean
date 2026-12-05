import RiemannResearch.Analysis.ActualZeroLogExcessIntegral
import RiemannResearch.Analysis.ActualZeroTailReflection

/-! # Integrating horizontal excess in its abscissa -/

noncomputable section
open MeasureTheory Zeta23
open scoped BigOperators

namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem integral_max_sub_eq_half_sq (a b x : ℝ) (hab : a ≤ b) (hxb : x ≤ b) :
    (∫ t in a..b, max 0 (x - t)) = if a < x then (x - a) ^ 2 / 2 else 0 := by
  have heq : (fun t : ℝ => max 0 (x - t)) =
      fun t : ℝ => if t < x then x - t else 0 := by
    funext t
    by_cases ht : t < x
    · simp [ht, max_eq_right (sub_nonneg.mpr ht.le)]
    · simp [ht, max_eq_left (sub_nonpos.mpr (le_of_not_gt ht))]
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => x * s - s ^ 2 / 2) (x - t) t := by
    have h1 : HasDerivAt (fun s : ℝ => x*s) (x*1) t := (hasDerivAt_id t).const_mul x
    have h2 : HasDerivAt (fun s : ℝ => s^2) (2*t^1*1) t := (hasDerivAt_id t).pow 2
    have h3 : HasDerivAt (fun s : ℝ => x*s - s^2/2) (x*1 - (2*t^1*1)/2) t :=
      h1.sub (h2.div_const 2)
    rwa [show x*1 - (2*t^1*1)/2 = x-t by ring] at h3
  rw [heq, FiniteStrictTail.integral_strict_cut (fun s : ℝ => x * s - s ^ 2 / 2)
    (fun s : ℝ => x - s) (by fun_prop) hd a b x hab hxb]
  split_ifs <;> ring

/-- Integrating the actual log excess in its cutoff yields one half of the
squared displacement of the zeros strictly to the right of the lower cutoff.
The lower height is open, and the upper height is closed. -/
theorem integral_rightLogExcessWindow_eq_half_strict_sq (H T a b : ℝ)
    (hab : a ≤ b) (hb : 1 ≤ b) :
    (∫ s in a..b, rightLogExcessWindow H T s) =
      realSum T (fun ρ => if H < ρ.im ∧ a < ρ.re then (ρ.re - a) ^ 2 else 0) / 2 := by
  classical
  simp only [rightLogExcessWindow, realSum]
  have hi (ρ : ℂ) : IntervalIntegrable
      (fun s : ℝ => (zeroMult ρ : ℝ) * (if H < ρ.im then max 0 (ρ.re - s) else 0))
      volume a b := by
    by_cases hh : H < ρ.im
    · simp only [if_pos hh]
      apply Continuous.intervalIntegrable
      fun_prop
    · simp [hh]
  rw [intervalIntegral.integral_finsetSum (fun ρ _ => hi ρ), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [intervalIntegral.integral_const_mul]
  by_cases hh : H < ρ.im
  · simp only [hh, if_true, true_and]
    rw [integral_max_sub_eq_half_sq a b ρ.re hab ((mem_cutoff.mp hρ).1.2.2.le.trans hb)]
    split_ifs <;> ring
  · simp [hh]

/-- Reflection halves any ordinate-weighted quadratic moment of the positive
zeros when it is restricted to the open right half of the critical strip. -/
theorem weighted_horizontal_sq_eq_twice_right (T : ℝ) (w : ℝ → ℝ) :
    realSum T (fun ρ => w ρ.im * (ρ.re-1/2)^2) =
      2 * realSum T (fun ρ => if 1/2 < ρ.re then w ρ.im * (ρ.re-1/2)^2 else 0) := by
  let f := fun ρ : ℂ => if 1/2 < ρ.re then w ρ.im * (ρ.re-1/2)^2 else 0
  have he (ρ : ℂ) : w ρ.im * (ρ.re-1/2)^2 = f ρ + f (Zeta23.reflect ρ) := by
    dsimp only [f]
    rw [Zeta23.reflect_re, Zeta23.reflect_im]
    rcases lt_trichotomy ρ.re (1/2 : ℝ) with h|h|h
    · rw [if_neg (not_lt_of_ge h.le), if_pos (by linarith)]
      ring
    · rw [h]
      norm_num
    · rw [if_pos h, if_neg (by linarith)]
      ring
  calc
    _ = realSum T (fun ρ => f ρ + f (Zeta23.reflect ρ)) :=
      congrArg (realSum T) (funext he)
    _ = _ := by rw [realSum_add, realSum_reflect]; change _ = 2 * realSum T f; ring

#print axioms integral_rightLogExcessWindow_eq_half_strict_sq
end RiemannResearch.Analysis.ActualZeroOrdinate
