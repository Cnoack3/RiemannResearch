import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cubic filters for the prime diagonal

Source: RH and the dyadic two-point law, pp. 9–11, equations (19),(22).
The index n is the number of steps after the initial weight, so m=n+2.
We work with ordinary Lebesgue moments, including odd orders.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.DyadicPrimeSpline

def cap (a s : ℝ) := (max (a - |s|) 0)^3

def cubic (s : ℝ) := (cap 8 s - 8 * cap 6 s + 28 * cap 4 s - 56 * cap 2 s) / 128

/-- The expanded absolute-value spline in the note, with all nine coefficients. -/
theorem cubic_eq (s : ℝ) :
    cubic s = (|s-8|^3 - 8*|s-6|^3 + 28*|s-4|^3 - 56*|s-2|^3 + 70*|s|^3 -
      56*|s+2|^3 + 28*|s+4|^3 - 8*|s+6|^3 + |s+8|^3) / 256 := by
  have pair (a : ℝ) (ha : 0 ≤ a) :
      |s-a|^3 + |s+a|^3 = 2 * cap a s + 2 * |s|^3 + 6 * |s| * a^2 := by
    unfold cap
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h, abs_of_nonneg (add_nonneg h ha)]
      rcases le_total s a with l|l
      · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith : s-a ≤ 0)]
        ring
      · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith : 0 ≤ s-a)]
        ring
    · rw [abs_of_nonpos h, abs_of_nonpos (by linarith : s-a ≤ 0)]
      rcases le_total (-s) a with l|l
      · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith : 0 ≤ s+a)]
        ring
      · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith : s+a ≤ 0)]
        ring
  unfold cubic
  linarith only [pair 2 (by norm_num), pair 4 (by norm_num),
    pair 6 (by norm_num), pair 8 (by norm_num)]

def coeff (n : ℕ) : ℝ := 1 / 2^(2*n+5)

theorem coeff_pos (n : ℕ) : 0 < coeff n := by unfold coeff; positivity

theorem coeff_succ (n : ℕ) : coeff (n+1) = coeff n / 4 := by
  unfold coeff
  rw [show 2*(n+1)+5=2*n+5+2 by omega, pow_add]
  ring

theorem coeff_le (n : ℕ) : coeff n ≤ 1/32 := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih => rw [coeff_succ]; linarith

theorem denom_pos (n : ℕ) : 0 < 1 - coeff n := by linarith [coeff_le n]

def weight : ℕ → ℝ → ℝ
  | 0 => cubic
  | n+1 => fun s => (weight n (2*s) - coeff n * weight n s) / (1 - coeff n)

theorem step (n : ℕ) (s : ℝ) :
    weight (n+1) s = (weight n (2*s) - coeff n * weight n s) / (1-coeff n) := rfl

theorem weight_zero (n : ℕ) : weight n 0 = 1 := by
  induction n with
  | zero => norm_num [weight, cubic, cap]
  | succ n ih =>
    rw [step, mul_zero, ih, mul_one, div_self (denom_pos n).ne']

theorem weight_even (n : ℕ) (s : ℝ) : weight n (-s) = weight n s := by
  induction n generalizing s with
  | zero => simp [weight, cubic, cap]
  | succ n ih => rw [step, step, mul_neg, ih, ih]

theorem weight_support (n : ℕ) {s : ℝ} (hs : 8 ≤ |s|) : weight n s = 0 := by
  induction n generalizing s with
  | zero =>
    have h (a : ℝ) (ha : a ≤ 8) : cap a s = 0 := by
      simp [cap, max_eq_right (sub_nonpos.mpr (ha.trans hs))]
    norm_num [weight, cubic, h 8 le_rfl, h 6 (by norm_num), h 4 (by norm_num), h 2 (by norm_num)]
  | succ n ih =>
    have h : 8 ≤ |2*s| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    rw [step, ih h, ih hs]
    simp

theorem weight_continuous (n : ℕ) : Continuous (weight n) := by
  induction n with
  | zero => change Continuous cubic; unfold cubic cap; fun_prop
  | succ n ih =>
    change Continuous (fun s => (weight n (2*s) - coeff n * weight n s) / (1-coeff n))
    exact ((ih.comp (continuous_const.mul continuous_id)).sub
      (ih.const_mul _)).div_const _

/-- The full moment is captured on any symmetric box containing the support. -/
def moment (f : ℝ → ℝ) (j : ℕ) (R : ℝ) : ℝ := ∫ s in -R..R, s^j * f s

theorem cap_moment {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) (j : ℕ) :
    moment (cap a) j R = a^(j+4) * moment (cap 1) j 1 := by
  let F := fun s : ℝ => s^j * cap a s
  have hc : Continuous F := by unfold F cap; fun_prop
  have h₁ : (∫ s in -R..-a, F s) = 0 := by
    have e : (∫ s in -R..-a, F s) = ∫ _ : ℝ in -R..-a, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (neg_le_neg hR)] at hs
      have hl : a ≤ |s| := by linarith [hs.2, neg_le_abs s]
      simp [F, cap, max_eq_right (sub_nonpos.mpr hl)]
    simp [e]
  have h₂ : (∫ s in a..R, F s) = 0 := by
    have e : (∫ s in a..R, F s) = ∫ _ : ℝ in a..R, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hR] at hs
      have hl : a ≤ |s| := hs.1.trans (le_abs_self _)
      simp [F, cap, max_eq_right (sub_nonpos.mpr hl)]
    simp [e]
  change (∫ s in -R..R, F s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-R) (-a)) (hc.intervalIntegrable (-a) R), h₁, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-a) a) (hc.intervalIntegrable a R), h₂, add_zero]
  have e (s : ℝ) : F s = a^(j+3) * ((s/a)^j * cap 1 (s/a)) := by
    have h : a * max (1 - |s/a|) 0 = max (a - |s|) 0 := by
      rw [mul_max_of_nonneg _ _ ha.le, abs_div, abs_of_pos ha, mul_zero, mul_sub,
        mul_one, mul_div_cancel₀ _ ha.ne']
    dsimp [F, cap]
    rw [← h, mul_pow, div_pow, pow_add]
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun s => s^j * cap 1 s) ha.ne',
    neg_div, div_self ha.ne', smul_eq_mul, show j+4=j+3+1 by omega, pow_succ]
  unfold moment
  ring

theorem cubic_moment {R : ℝ} (hR : 8 ≤ R) (j : ℕ) :
    moment cubic j R =
      (8^(j+4) - 8 * 6^(j+4) + 28 * 4^(j+4) - 56 * 2^(j+4)) / 128 *
        moment (cap 1) j 1 := by
  have h (a : ℝ) : IntervalIntegrable (fun s => s^j * cap a s) volume (-R) R :=
    (show Continuous (fun s => s^j * cap a s) by unfold cap; fun_prop).intervalIntegrable _ _
  have h₆ := (h 6).const_mul 8
  have h₄ := (h 4).const_mul 28
  have h₂ := (h 2).const_mul 56
  have F (s : ℝ) : s^j * cubic s =
      (s^j * cap 8 s - 8 * (s^j * cap 6 s) + 28 * (s^j * cap 4 s) -
        56 * (s^j * cap 2 s)) / 128 := by unfold cubic; ring
  unfold moment
  simp_rw [F]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (((h 8).sub h₆).add h₄) h₂,
    intervalIntegral.integral_add ((h 8).sub h₆) h₄, intervalIntegral.integral_sub (h 8) h₆,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change (moment (cap 8) j R - 8 * moment (cap 6) j R + 28 * moment (cap 4) j R -
    56 * moment (cap 2) j R) / 128 = _
  rw [cap_moment (by norm_num : (0:ℝ) < 8) hR, cap_moment (by norm_num : (0:ℝ) < 6)
      (by linarith : (6:ℝ) ≤ R), cap_moment (by norm_num : (0:ℝ) < 4) (by linarith : (4:ℝ) ≤ R),
    cap_moment (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ R)]
  unfold moment
  ring

theorem moment_rec (n j : ℕ) (R : ℝ) :
    moment (weight (n+1)) j R =
      (moment (weight n) j (2*R) / 2^(j+1) - coeff n * moment (weight n) j R) /
        (1 - coeff n) := by
  let F := fun s : ℝ => s^j * weight n s
  have h := weight_continuous n
  have fc : Continuous F := by unfold F; fun_prop
  have f (s : ℝ) : s^j * weight (n+1) s =
      ((1 / 2^j) * F (2*s) - coeff n * F s) / (1 - coeff n) := by
    rw [step]
    dsimp [F]
    rw [mul_pow]
    field_simp [(denom_pos n).ne']
  have h₁ : IntervalIntegrable (fun x => 1 / 2^j * F (2*x)) volume (-R) R :=
    (show Continuous (fun x => 1 / 2^j * F (2*x)) by fun_prop).intervalIntegrable _ _
  have h₂ := (fc.const_mul (coeff n)).intervalIntegrable (μ:=volume) (-R) R
  unfold moment
  simp_rw [f]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left F (by norm_num : (2:ℝ) ≠ 0),
    mul_neg, smul_eq_mul, pow_succ]
  unfold F
  ring

theorem moment_stable (n j : ℕ) {R : ℝ} (hR : 8 ≤ R) :
    moment (weight n) j R = moment (weight n) j 8 := by
  induction n generalizing R with
  | zero => rw [weight, cubic_moment hR, cubic_moment le_rfl]
  | succ n ih =>
    rw [moment_rec, moment_rec, ih hR, ih (by linarith : 8 ≤ 2*R),
      ih (by norm_num : (8:ℝ) ≤ 2*8)]

theorem moment_step (n j : ℕ) {R : ℝ} (hR : 8 ≤ R) :
    moment (weight (n+1)) j R =
      ((1 / 2^(j+1) - coeff n) / (1 - coeff n)) * moment (weight n) j R := by
  rw [moment_rec, moment_stable n j (by linarith : 8 ≤ 2*R), moment_stable n j hR]
  ring

theorem moment_odd (n j : ℕ) (hj : Odd j) (R : ℝ) : moment (weight n) j R = 0 := by
  have e := intervalIntegral.integral_comp_neg (a := -R) (b := R)
    (fun s => s^j * weight n s)
  simp only [neg_neg, hj.neg_pow, weight_even, neg_mul, intervalIntegral.integral_neg] at e
  unfold moment
  linarith only [e]

/-- Every moment of order strictly below 2m vanishes at step n = m - 2. -/
theorem moment_vanish (n j : ℕ) (hj : j < 2 * n + 4) {R : ℝ} (hR : 8 ≤ R) :
    moment (weight n) j R = 0 := by
  induction n generalizing j with
  | zero =>
    have h : j ≤ 3 := by omega
    interval_cases j
    · rw [weight, cubic_moment hR]; norm_num
    · exact moment_odd 0 1 (by decide) R
    · rw [weight, cubic_moment hR]; norm_num
    · exact moment_odd 0 3 (by decide) R
  | succ n ih =>
    by_cases h : j < 2*n+4
    · rw [moment_step n j hR, ih j h, mul_zero]
    have e : j = 2*n+4 ∨ j = 2*n+5 := by omega
    rcases e with rfl|rfl
    · rw [moment_step n _ hR]
      simp [coeff, show 2*n+4+1 = 2*n+5 by omega]
    · exact moment_odd _ _ ⟨n+2, by omega⟩ R

end RiemannResearch.Analysis.DyadicPrimeSpline
