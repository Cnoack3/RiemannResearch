import RiemannResearch.Analysis.GaussianHorizontalShift
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic

/-!
# Fourier decay from a Gaussian envelope on a strip

This isolates the contour estimate used to discard high prescribed harmonics.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology Real FourierTransform ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval

structure GaussianBand (f : ℂ → ℂ) (A q d : ℝ) : Prop where
  analytic : ∀ z : ℂ, |z.im| ≤ d → DifferentiableAt ℂ f z
  envelope : ∀ x y : ℝ, |y| ≤ d →
    ‖f ((x : ℂ) + y * Complex.I)‖ ≤ A * Real.exp (-q * x ^ 2)

def modulate (f : ℂ → ℂ) (u : ℝ) (z : ℂ) :=
  Complex.exp ((-2 * ↑π * z * ↑u) * Complex.I) * f z

theorem modulate_norm (f : ℂ → ℂ) (u x y : ℝ) :
    ‖modulate f u ((x : ℂ) + y * Complex.I)‖ =
      Real.exp (2 * π * y * u) * ‖f ((x : ℂ) + y * Complex.I)‖ := by
  rw [modulate, norm_mul, Complex.norm_exp]
  congr 2
  simp

theorem GaussianBand.decay {f : ℂ → ℂ} {A q d : ℝ} (h : GaussianBand f A q d)
    (_ha : 0 ≤ A) (hq : 0 < q) (hd : 0 < d) (u : ℝ) :
    ‖𝓕 (fun x : ℝ => f x) u‖ ≤
      A * Real.sqrt (π / q) * Real.exp (-(2 * π * d) * |u|) := by
  let y := if 0 ≤ u then -d else d
  have hy : |y| ≤ d := by unfold y; split <;> simp [abs_of_pos hd]
  have he : 2 * π * y * u = -(2 * π * d) * |u| := by
    unfold y
    split
    · rw [abs_of_nonneg (by assumption)]
      ring
    · rw [abs_of_neg (by linarith)]
      ring
  have hmem (t : ℝ) (ht : t ∈ uIcc 0 y) : |t| ≤ d :=
    abs_le.mpr ⟨(le_min (by linarith) (abs_le.mp hy).1).trans ht.1,
      ht.2.trans (max_le hd.le (abs_le.mp hy).2)⟩
  have hs : (∫ x : ℝ, modulate f u ((x : ℂ) + (0 : ℝ) * Complex.I)) =
      ∫ x : ℝ, modulate f u ((x : ℂ) + y * Complex.I) := by
    apply Complex.integral_horizontal_eq_of_gaussian_bound
      (C := Real.exp (2 * π * d * |u|) * A) hq
    · intro z hz
      exact DifferentiableAt.mul (by fun_prop) (h.analytic z (hmem _ hz))
    · intro x t ht
      rw [modulate_norm, mul_assoc (Real.exp _) A]
      apply mul_le_mul _ (h.envelope x t (hmem _ ht)) (norm_nonneg _) (Real.exp_nonneg _)
      apply Real.exp_le_exp.mpr
      have hi : t * u ≤ d * |u| := (le_abs_self (t * u)).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hmem t ht) (abs_nonneg u))
      linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * π)]
  have h0 : 𝓕 (fun x : ℝ => f x) u = ∫ x : ℝ, modulate f u ((x : ℂ) + (0 : ℝ) * Complex.I) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp [modulate, smul_eq_mul]
  rw [h0, hs]
  let B := Real.exp (2 * π * y * u) * A
  have hi := (integrable_exp_neg_mul_sq hq).const_mul B
  refine le_trans (b := ∫ x : ℝ, B * Real.exp (-q * x ^ 2)) ?_ ?_
  · apply norm_integral_le_of_norm_le hi
    filter_upwards with x
    unfold B
    rw [modulate_norm, mul_assoc (Real.exp _) A]
    exact mul_le_mul_of_nonneg_left (h.envelope x y hy) (Real.exp_nonneg _)
  rw [integral_const_mul, integral_gaussian]
  unfold B
  rw [he]
  exact le_of_eq (by ring)

#print axioms GaussianBand.decay

end RiemannResearch.Analysis.FZInterval
