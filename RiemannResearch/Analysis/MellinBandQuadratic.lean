import RiemannResearch.Analysis.MellinBandDefs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Quadratic frequency cutoff for the crowd estimate

The unscaled cosine transform is comparable to a Cauchy kernel on the
entire real line. The cubic identity includes the removable point at zero.
A polynomial lower bound handles the neighbourhood of that point.
-/
noncomputable section
open Set MeasureTheory Real
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling

def quadHat (b : ℝ) := (1 - b) ^ 2

def quadProfile (z : ℝ) := ∫ b in (0 : ℝ)..1, quadHat b * Real.cos (b * z)

theorem admissible_quad : admissibleHat quadHat := by
  refine ⟨by unfold quadHat; fun_prop, by norm_num [quadHat], 2, by norm_num, ?_⟩
  rintro b ⟨hb,hb'⟩
  rw [quadHat, abs_le]
  constructor <;> nlinarith

private def quadPrimitive (z b : ℝ) :=
  z ^ 2 * (1 - b) ^ 2 * sin (b * z) - 2 * z * (1 - b) * cos (b * z) - 2 * sin (b * z)

private lemma quadPrimitive_deriv (z b : ℝ) :
    HasDerivAt (quadPrimitive z) (z ^ 3 * (quadHat b * cos (b * z))) b := by
  have h₁ := (hasDerivAt_id' b).const_sub 1
  have h₂ := (hasDerivAt_id' b).mul_const z
  have h := ((((h₁.pow 2).const_mul (z ^ 2)).mul h₂.sin).sub
    ((h₁.const_mul (2 * z)).mul h₂.cos)).sub (h₂.sin.const_mul 2)
  unfold quadPrimitive quadHat
  exact h.congr_deriv (by simp only [Pi.pow_apply]; ring)

theorem quad_cubic (z : ℝ) : z ^ 3 * quadProfile z = 2 * (z - sin z) := by
  have hc : Continuous (fun b => z ^ 3 * (quadHat b * cos (b * z))) := by
    unfold quadHat
    fun_prop
  rw [quadProfile, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => quadPrimitive_deriv z b)
        (hc.intervalIntegrable _ _)]
  simp [quadPrimitive]
  ring

theorem quad_zero : quadProfile 0 = 1 / 3 := by
  let F (b : ℝ) := b - b ^ 2 + b ^ 3 / 3
  have hd (b : ℝ) : HasDerivAt F (quadHat b) b := by
    have h := hasDerivAt_id' b
    have h' := (h.sub (h.pow 2)).add ((h.pow 3).div_const 3)
    unfold F quadHat
    exact h'.congr_deriv (by ring)
  have hc : Continuous quadHat := admissible_quad.1
  simp only [quadProfile, mul_zero, cos_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
    (hc.intervalIntegrable _ _)]
  norm_num [F]

private lemma poly_lower :
    (∫ b in (0 : ℝ)..1, quadHat b * (1 - 2 * b ^ 2)) = 4 / 15 := by
  let F (b : ℝ) := b - b ^ 2 - b ^ 3 / 3 + b ^ 4 - 2 * b ^ 5 / 5
  have hd (b : ℝ) : HasDerivAt F (quadHat b * (1 - 2 * b ^ 2)) b := by
    have h := hasDerivAt_id' b
    have h' := ((((h.sub (h.pow 2)).sub ((h.pow 3).div_const 3)).add
      (h.pow 4)).sub (((h.pow 5).const_mul 2).div_const 5))
    unfold F quadHat
    exact h'.congr_deriv (by ring)
  have hc : Continuous (fun b => quadHat b * (1 - 2 * b ^ 2)) := by unfold quadHat; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b)
    (hc.intervalIntegrable _ _)]
  norm_num [F]

private lemma quad_near {z : ℝ} (hz : |z| ≤ 2) :
    4 / 15 ≤ quadProfile z ∧ quadProfile z ≤ 1 := by
  have hi : IntervalIntegrable (fun b => quadHat b * cos (b * z)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold quadHat
    fun_prop
  constructor
  · rw [← poly_lower, quadProfile]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by unfold quadHat; fun_prop) _ _) hi ?_
    intro b _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg (1 - b))
    apply le_trans _ (Real.one_sub_sq_div_two_le_cos (x := b * z))
    have h : z ^ 2 ≤ 4 := by nlinarith [(sq_abs z), abs_nonneg z]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg b)]
  · have h : quadProfile z ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const ?_
      rintro b ⟨hb,hb'⟩
      have h₁ : quadHat b ≤ 1 := by unfold quadHat; nlinarith
      exact (mul_le_mul_of_nonneg_left (cos_le_one _) (sq_nonneg (1 - b))).trans
        ((mul_one _).le.trans h₁)
    simpa using h

private lemma quad_far {z : ℝ} (hz : 2 ≤ |z|) :
    1 ≤ z ^ 2 * quadProfile z ∧ z ^ 2 * quadProfile z ≤ 3 := by
  have h : z * (z ^ 2 * quadProfile z - 2) = -2 * sin z := by
    linarith only [quad_cubic z]
  have ha : |z ^ 2 * quadProfile z - 2| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < |z| by linarith)
    rw [← abs_mul, h, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sin_le_one z]
  rw [abs_le] at ha
  constructor <;> linarith

theorem quad_profile_bounds (z : ℝ) :
    (1 / 4) / (1 + z ^ 2) ≤ quadProfile z ∧ quadProfile z ≤ 5 / (1 + z ^ 2) := by
  have hd : 0 < 1 + z ^ 2 := by positivity
  rw [div_le_iff₀ hd, le_div_iff₀ hd]
  rcases le_total |z| 2 with hz | hz
  · obtain ⟨hl,hu⟩ := quad_near hz
    have h : z ^ 2 ≤ 4 := by nlinarith [sq_abs z, abs_nonneg z]
    constructor <;> nlinarith [sq_nonneg z]
  · obtain ⟨hl,hu⟩ := quad_far hz
    have h : 4 ≤ z ^ 2 := by nlinarith [sq_abs z]
    have hp : 0 ≤ quadProfile z := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hn.le]
    have hp' : quadProfile z ≤ 1 := by nlinarith
    constructor <;> nlinarith

theorem quad_profile :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ z : ℝ,
      c / (1 + z ^ 2) ≤ quadProfile z ∧ quadProfile z ≤ C / (1 + z ^ 2) :=
  ⟨1 / 4, 5, by norm_num, by norm_num, quad_profile_bounds⟩

end RiemannResearch.Analysis.UnitProbe.MellinSampling
end
