import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Finite flux and the Carleman criterion for Jacobi sequences

The classical reciprocal-coefficient criterion is discussed in B. Simon,
The Classical Moment Problem as a Self-Adjoint Finite Difference Operator,
Corollary 4.5, https://arxiv.org/abs/math-ph/9906008.
Here its scalar recurrence proof is given directly by a finite Wronskian.
The left endpoint equation is part of the hypotheses. The conclusion concerns
square-summable solutions of the scalar recurrence. Identifying those solutions
with deficiency vectors of a specified closed operator is a separate step.
-/

namespace RiemannResearch.Analysis.JacobiCarleman

open scoped BigOperators

private theorem imaginary_balance (a b : ℝ) (u v w z : ℂ)
    (h : (a : ℂ) * u + (b : ℂ) * w = z * v) :
    -a * ((starRingEnd ℂ) u * v).im + b * ((starRingEnd ℂ) v * w).im =
      z.im * Complex.normSq v := by
  have hh := congrArg (fun t : ℂ => ((starRingEnd ℂ) v * t).im) h
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply] at hh ⊢
  linear_combination hh

/-- The finite Wronskian equals the imaginary part of the spectral parameter
times the squared mass through index N. No summability or positivity is needed. -/
theorem finite_wronskian (a : ℕ → ℝ) (x : ℕ → ℂ) (z : ℂ)
    (hzero : (a 0 : ℂ) * x 1 = z * x 0)
    (hrec : ∀ n, (a n : ℂ) * x n + (a (n + 1) : ℂ) * x (n + 2) =
      z * x (n + 1)) (N : ℕ) :
    a N * ((starRingEnd ℂ) (x N) * x (N + 1)).im =
      z.im * ∑ k ∈ Finset.range (N + 1), Complex.normSq (x k) := by
  induction N with
  | zero =>
    have h := imaginary_balance 0 (a 0) 0 (x 0) (x 1) z (by simpa using hzero)
    simpa using h
  | succ n ih =>
    have h := imaginary_balance (a n) (a (n + 1)) (x n) (x (n + 1))
      (x (n + 2)) z (hrec n)
    rw [Finset.sum_range_succ (fun k => Complex.normSq (x k)) (n + 1), mul_add]
    linarith only [h, ih]

private theorem abs_im_cross_le (u v : ℂ) :
    |((starRingEnd ℂ) u * v).im| ≤ Complex.normSq u + Complex.normSq v := by
  calc
    _ ≤ ‖(starRingEnd ℂ) u * v‖ := Complex.abs_im_le_norm _
    _ = ‖u‖ * ‖v‖ := by rw [Complex.norm_mul, Complex.norm_conj]
    _ ≤ _ := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith only [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg ‖u‖, sq_nonneg ‖v‖]

/-- A nonzero square-summable solution of the boundary recurrence at a nonreal
parameter forces summability of the reciprocal off-diagonal coefficients. -/
theorem summable_reciprocal_of_nonzero_solution
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (x : ℕ → ℂ) (z : ℂ) (hz : z.im ≠ 0)
    (hzero : (a 0 : ℂ) * x 1 = z * x 0)
    (hrec : ∀ n, (a n : ℂ) * x n + (a (n + 1) : ℂ) * x (n + 2) =
      z * x (n + 1))
    (hs : Summable (fun n => Complex.normSq (x n)))
    (k : ℕ) (hk : x k ≠ 0) : Summable (fun n => 1 / a n) := by
  let c : ℝ := |z.im| * Complex.normSq (x k)
  have hc : 0 < c := mul_pos (abs_pos.mpr hz) (Complex.normSq_pos.mpr hk)
  let B : ℕ → ℝ := fun n => Complex.normSq (x n) + Complex.normSq (x (n + 1))
  have hs1 : Summable (fun n => Complex.normSq (x (n + 1))) :=
    (summable_nat_add_iff (f := fun n => Complex.normSq (x n)) 1).2 hs
  have hsB : Summable B := hs.add hs1
  have hmajor : ∀ n, k ≤ n → 1 / a n ≤ B n / c := by
    intro n hkn
    have hmass : Complex.normSq (x k) ≤
        ∑ j ∈ Finset.range (n + 1), Complex.normSq (x j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (x j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range (n + 1), Complex.normSq (x j) :=
      Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (x j))
    have hflux := congrArg abs (finite_wronskian a x z hzero hrec n)
    rw [abs_mul, abs_of_pos (ha n), abs_mul, abs_of_nonneg hnonneg] at hflux
    have hbound : c ≤ a n * B n := calc
      c ≤ |z.im| * ∑ j ∈ Finset.range (n + 1), Complex.normSq (x j) :=
        mul_le_mul_of_nonneg_left hmass (abs_nonneg _)
      _ = a n * |((starRingEnd ℂ) (x n) * x (n + 1)).im| := hflux.symm
      _ ≤ a n * B n := mul_le_mul_of_nonneg_left (abs_im_cross_le _ _) (ha n).le
    apply (div_le_div_iff₀ (ha n) hc).mpr
    simpa only [one_mul, mul_comm] using hbound
  apply (summable_nat_add_iff (f := fun n => 1 / a n) k).1
  apply Summable.of_nonneg_of_le (fun n => div_nonneg zero_le_one (ha (n + k)).le)
    (fun n => hmajor (n + k) (Nat.le_add_left k n))
  exact (summable_nat_add_iff (f := fun n => B n / c) k).2 (hsB.div_const c)

/-- Carleman's divergence condition excludes every nonzero square-summable
boundary solution at every nonreal spectral parameter. -/
theorem eq_zero_of_not_summable_reciprocal
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (x : ℕ → ℂ) (z : ℂ) (hz : z.im ≠ 0)
    (hzero : (a 0 : ℂ) * x 1 = z * x 0)
    (hrec : ∀ n, (a n : ℂ) * x n + (a (n + 1) : ℂ) * x (n + 2) =
      z * x (n + 1))
    (hs : Summable (fun n => Complex.normSq (x n)))
    (hdiv : ¬ Summable (fun n => 1 / a n)) : x = 0 := by
  funext k
  change x k = 0
  by_contra hk
  exact hdiv (summable_reciprocal_of_nonzero_solution a ha x z hz hzero hrec hs k hk)

/-- Positive off-diagonal of the zero-based, orthonormal Pareto recurrence. -/
noncomputable def paretoOffDiagonal (n : ℕ) : ℝ :=
  (1 / 2) * Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 3))

theorem paretoOffDiagonal_pos (n : ℕ) : 0 < paretoOffDiagonal n := by
  unfold paretoOffDiagonal
  positivity

/-- A shifted harmonic tail bounds the reciprocal coefficients from below. -/
theorem paretoOffDiagonal_reciprocal_lower (n : ℕ) :
    2 / ((n : ℝ) + 3) ≤ 1 / paretoOffDiagonal n := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < (n : ℝ) + 3 := by linarith
  have hsqrt : Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + 3)) ≤ (n : ℝ) + 3 :=
    Real.sqrt_le_iff.mpr ⟨hpos.le, by nlinarith only [hn]⟩
  apply (div_le_div_iff₀ hpos (paretoOffDiagonal_pos n)).mpr
  unfold paretoOffDiagonal
  linarith only [hsqrt]

theorem paretoOffDiagonal_not_summable_reciprocal :
    ¬ Summable (fun n => 1 / paretoOffDiagonal n) := by
  intro h
  have htail : Summable (fun n : ℕ => 1 / ((n : ℝ) + 3)) := by
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ h
    intro n
    have hden : 0 ≤ (n : ℝ) + 3 := by positivity
    exact (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hden).trans
      (paretoOffDiagonal_reciprocal_lower n)
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 3).1
  simpa using htail

/-- The concrete Pareto half-line recurrence has no nonzero square-summable
solution satisfying its left boundary equation at a nonreal parameter. -/
theorem pareto_solution_eq_zero
    (x : ℕ → ℂ) (z : ℂ) (hz : z.im ≠ 0)
    (hzero : (paretoOffDiagonal 0 : ℂ) * x 1 = z * x 0)
    (hrec : ∀ n, (paretoOffDiagonal n : ℂ) * x n +
      (paretoOffDiagonal (n + 1) : ℂ) * x (n + 2) = z * x (n + 1))
    (hs : Summable (fun n => Complex.normSq (x n))) : x = 0 :=
  eq_zero_of_not_summable_reciprocal paretoOffDiagonal paretoOffDiagonal_pos
    x z hz hzero hrec hs paretoOffDiagonal_not_summable_reciprocal

end RiemannResearch.Analysis.JacobiCarleman
