import RiemannResearch.Analysis.TwinCRTFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The missing term of the triangular sum

Source: user-provided argument, *Twin primes and the infinite CRT*, p. 5.
We retain the completed square and the omitted zero term separately.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace RiemannResearch.TwinCRT

def geom (n : ℕ) (t : ℝ) := ∑ i ∈ range n, wave (i * t)

private theorem wave_difference (x y : ℝ) :
    wave x * conj (wave y) = wave (x - y) := by
  rw [wave_conj, ← wave_add, sub_eq_add_neg]

private theorem increment (n : ℕ) (t : ℝ) :
    ‖geom (n + 1) t‖ ^ 2 = ‖geom n t‖ ^ 2 + 1 +
      2 * ∑ i ∈ range n, (wave (((i : ℝ) + 1) * t)).re := by
  have hx : wave (n * t) * conj (geom n t) =
      ∑ i ∈ range n, wave (((i : ℝ) + 1) * t) := by
    unfold geom
    rw [map_sum, mul_sum, ← sum_range_reflect (fun i : ℕ => wave (((i : ℝ) + 1) * t)) n]
    refine sum_congr rfl fun i hi => ?_
    rw [wave_difference]
    congr 1
    rw [Nat.cast_sub (show i ≤ n - 1 by have := mem_range.mp hi; omega),
      Nat.cast_sub (show 1 ≤ n by have := mem_range.mp hi; omega), Nat.cast_one]
    ring
  have hz (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hy : (geom n t * conj (wave (n * t))).re = (wave (n * t) * conj (geom n t)).re := by
    simp [Complex.mul_re, mul_comm]
  rw [show geom (n+1) t = geom n t + wave (n * t) by rw [geom, geom, sum_range_succ],
    ← hz, map_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re, Complex.add_re,
    hz, hy, hx, Complex.re_sum, wave_difference, sub_self]
  simp only [wave, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.one_re]
  ring

theorem geom_square (n : ℕ) (t : ℝ) :
    ‖geom n t‖ ^ 2 = n + 2 * ∑ i ∈ range n,
      ((n : ℝ) - (i + 1 : ℝ)) * (wave (((i : ℝ) + 1) * t)).re := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [increment, ih, sum_range_succ, Nat.cast_succ, sub_self, zero_mul, add_zero]
    have h (i : ℕ) : (n : ℝ) + 1 - (i + 1 : ℝ) = (n : ℝ) - (i + 1 : ℝ) + 1 := by ring
    simp_rw [h, add_mul, one_mul, sum_add_distrib]
    ring

/-- The sum at positive and negative nonzero indices is the completed
interpolated Fejér square minus exactly one. Take n = floor u and s = u - n. -/
theorem missing_zero (n : ℕ) (s t : ℝ) (hu : 0 < (n : ℝ) + s) :
    2 * (∑ i ∈ range n, ((n : ℝ) + s - (i + 1 : ℝ)) *
      (wave (((i : ℝ) + 1) * t)).re) / (n + s) =
    ((1 - s) * ‖geom n t‖ ^ 2 + s * ‖geom (n+1) t‖ ^ 2) / (n + s) - 1 := by
  rw [increment, geom_square]
  have h (i : ℕ) : (n : ℝ) + s - (i + 1 : ℝ) = (n : ℝ) - (i + 1 : ℝ) + s := by ring
  have h' (i : ℕ) (z : ℝ) : ((n : ℝ) + s - (i + 1 : ℝ)) * z =
      ((n : ℝ) - (i + 1 : ℝ)) * z + s * z := by rw [h, add_mul]
  simp_rw [h', sum_add_distrib, ← mul_sum]
  rw [div_sub_one hu.ne']
  congr 1
  ring

end RiemannResearch.TwinCRT
