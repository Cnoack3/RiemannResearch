import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Exact factors for zero-mean periodic coefficients

Finite summation by parts retains the terminal prefix and removes the zero
mode algebraically. Source: the user's periodic-centering extension of
commit e3be3d734679a4c1a89fc2c47457144adbe200e4.
-/

open scoped BigOperators

namespace RiemannResearch.Analysis.PeriodicCenteringFactor

variable {R : Type*} [CommRing R]

def coefficientPrefix (d : ℕ → R) (N : ℕ) : R :=
  ∑ j ∈ Finset.range N, d j

def coefficientPolynomial (d : ℕ → R) (N : ℕ) (z : R) : R :=
  ∑ j ∈ Finset.range N, d j * z ^ j

def prefixPolynomial (d : ℕ → R) (N : ℕ) (z : R) : R :=
  ∑ j ∈ Finset.range N, coefficientPrefix d (j + 1) * z ^ j

def geometricPolynomial (N : ℕ) (z : R) : R :=
  ∑ j ∈ Finset.range N, z ^ j

theorem coefficientPrefix_succ (d : ℕ → R) (N : ℕ) :
    coefficientPrefix d (N + 1) = coefficientPrefix d N + d N := by
  simp only [coefficientPrefix, Finset.sum_range_succ]

theorem coefficientPolynomial_succ (d : ℕ → R) (N : ℕ) (z : R) :
    coefficientPolynomial d (N + 1) z =
      coefficientPolynomial d N z + d N * z ^ N := by
  simp only [coefficientPolynomial, Finset.sum_range_succ]

theorem prefixPolynomial_succ (d : ℕ → R) (N : ℕ) (z : R) :
    prefixPolynomial d (N + 1) z =
      prefixPolynomial d N z + coefficientPrefix d (N + 1) * z ^ N := by
  simp only [prefixPolynomial, Finset.sum_range_succ]

theorem geometricPolynomial_succ (N : ℕ) (z : R) :
    geometricPolynomial (N + 1) z = geometricPolynomial N z + z ^ N := by
  simp only [geometricPolynomial, Finset.sum_range_succ]

/-- Finite summation by parts, including its terminal prefix. -/
theorem coefficientPolynomial_prefix_factor (d : ℕ → R) (N : ℕ) (z : R) :
    coefficientPolynomial d N z =
      (1 - z) * prefixPolynomial d N z + coefficientPrefix d N * z ^ N := by
  induction N with
  | zero => simp [coefficientPolynomial, prefixPolynomial, coefficientPrefix]
  | succ N ih =>
      simp only [coefficientPolynomial_succ, prefixPolynomial_succ,
        coefficientPrefix_succ, pow_succ]
      rw [ih]
      ring

theorem coefficientPolynomial_factor_of_sum_zero (d : ℕ → R) (W : ℕ)
    (z : R) (hmean : coefficientPrefix d W = 0) :
    coefficientPolynomial d W z = (1 - z) * prefixPolynomial d W z := by
  rw [coefficientPolynomial_prefix_factor, hmean, zero_mul, add_zero]

/-- The finite geometric identity has no exceptional value of z. -/
theorem geometricPolynomial_mul_one_sub (N : ℕ) (z : R) :
    geometricPolynomial N z * (1 - z) = 1 - z ^ N := by
  induction N with
  | zero => simp [geometricPolynomial]
  | succ N ih =>
      rw [geometricPolynomial_succ, pow_succ]
      calc
        (geometricPolynomial N z + z ^ N) * (1 - z) =
            geometricPolynomial N z * (1 - z) + z ^ N * (1 - z) := by ring
        _ = (1 - z ^ N) + z ^ N * (1 - z) := by rw [ih]
        _ = 1 - z ^ N * z := by ring

/-- Cancels the zero mode algebraically, including at z=1. -/
theorem geometricPolynomial_mul_zeroMean (d : ℕ → R) (W : ℕ) (z : R)
    (hmean : coefficientPrefix d W = 0) :
    geometricPolynomial W z * coefficientPolynomial d W z =
      (1 - z ^ W) * prefixPolynomial d W z := by
  rw [coefficientPolynomial_factor_of_sum_zero d W z hmean,
    ← mul_assoc, geometricPolynomial_mul_one_sub]

/-- Multiplying any number of complete blocks retains no small denominator.
An analytic lower bound on the first geometric polynomial then bounds the
complete periodic correction uniformly in the number of blocks. -/
theorem geometricPolynomial_mul_completeBlocks (d : ℕ → R) (W m : ℕ) (z : R)
    (hmean : coefficientPrefix d W = 0) :
    geometricPolynomial W z *
        (coefficientPolynomial d W z * geometricPolynomial m (z ^ W)) =
      prefixPolynomial d W z * (1 - (z ^ W) ^ m) := by
  calc
    geometricPolynomial W z *
          (coefficientPolynomial d W z * geometricPolynomial m (z ^ W)) =
        (geometricPolynomial W z * coefficientPolynomial d W z) *
          geometricPolynomial m (z ^ W) := by ring
    _ = ((1 - z ^ W) * prefixPolynomial d W z) *
          geometricPolynomial m (z ^ W) := by
      rw [geometricPolynomial_mul_zeroMean d W z hmean]
    _ = prefixPolynomial d W z *
          (geometricPolynomial m (z ^ W) * (1 - z ^ W)) := by ring
    _ = prefixPolynomial d W z * (1 - (z ^ W) ^ m) := by
      rw [geometricPolynomial_mul_one_sub]

end RiemannResearch.Analysis.PeriodicCenteringFactor
