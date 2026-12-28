import RiemannResearch.Analysis.ZetaFockKernel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Unsquared ordinate Gram and recovery of signed heights

Source: *Prime powers, zeta ordinates and the twin-prime surplus*, pp. 6, 17.
The paper takes the inner product linear in the first variable, so Lean takes
the conjugated argument first. The normalization is the diagonal zeta value.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.SignedOrdinateGram
open ZetaFockKernel

def sample (a x : ℝ) : ℂ := (a : ℂ) + x * Complex.I

theorem sample_re (a x : ℝ) : (sample a x).re = a := by simp [sample]

theorem sum_pair (a x y : ℝ) :
    star (sample a y) + sample a x = 2 * (a : ℂ) + (↑x - ↑y) * Complex.I := by
  simp only [sample, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem ordinate_entry (a x y : ℝ) (ha : 1 / 2 < a) :
    inner ℂ (coherent (sample a y) (by rwa [sample_re]))
      (coherent (sample a x) (by rwa [sample_re])) / riemannZeta (2 * (a : ℂ)) =
    riemannZeta (2 * (a : ℂ) + (↑x - ↑y) * Complex.I) / riemannZeta (2 * (a : ℂ)) := by
  rw [coherent_inner, sum_pair]

theorem recenter {ι : Type*} [Fintype ι] [Nonempty ι] (γ : ι → ℝ)
    (h : ∑ j, γ j = 0) (i : ι) :
    (∑ j, (γ i - γ j)) / Fintype.card ι = γ i := by
  rw [sum_sub_distrib, h, sub_zero, sum_const, card_univ, nsmul_eq_mul, mul_comm]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem gap_phase (x y u v : ℝ) :
    x * u - y * v = (x - y) * ((u + v) / 2) - ((x + y) / 2) * (v - u) := by ring

theorem signed_pairs {ι : Type*} (s : Finset ι) (γ w : ι → ℝ) (u v : ℝ)
    (h : ∑ i ∈ s, w i * Real.sin (γ i * u) = 0) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * Real.cos
      ((γ i - γ j) * ((u + v) / 2) - ((γ i + γ j) / 2) * (v - u))) =
    (∑ i ∈ s, w i * Real.cos (γ i * u)) * (∑ j ∈ s, w j * Real.cos (γ j * v)) := by
  calc
    _ = (∑ i ∈ s, w i * Real.cos (γ i * u)) * (∑ j ∈ s, w j * Real.cos (γ j * v)) +
        (∑ i ∈ s, w i * Real.sin (γ i * u)) * (∑ j ∈ s, w j * Real.sin (γ j * v)) := by
      simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← gap_phase, Real.cos_sub]
      ring
    _ = _ := by rw [h, zero_mul, add_zero]

end RiemannResearch.Analysis.SignedOrdinateGram
