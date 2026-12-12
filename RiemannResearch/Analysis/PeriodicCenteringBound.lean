import RiemannResearch.Analysis.PeriodicCenteringFactor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniform bounds for finite periodic Fourier sums

Complete periods use the exact zero-mean factorization. The incomplete final
period and both annular endpoints are retained separately.
Source: the user's periodic-centering extension of the prime-pair criterion.
-/

open scoped BigOperators

namespace RiemannResearch.Analysis.PeriodicCenteringFactor

def periodicCoefficientPolynomial (d : ℕ → ℂ) (W N : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, d (j % W) * z ^ j

theorem periodicCoefficientPolynomial_add (d : ℕ → ℂ) (W m r : ℕ) (z : ℂ)
    (hr : r ≤ W) :
    periodicCoefficientPolynomial d W (m * W + r) z =
      periodicCoefficientPolynomial d W (m * W) z +
        z ^ (m * W) * coefficientPolynomial d r z := by
  unfold periodicCoefficientPolynomial coefficientPolynomial
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hnW : n < W := (Finset.mem_range.mp hn).trans_le hr
  have hm : (m * W + n) % W = n := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt hnW]
  rw [hm, pow_add]
  ring

theorem periodicCoefficientPolynomial_completeBlocks (d : ℕ → ℂ)
    (W m : ℕ) (z : ℂ) :
    periodicCoefficientPolynomial d W (m * W) z =
      coefficientPolynomial d W z * geometricPolynomial m (z ^ W) := by
  induction m with
  | zero => simp [periodicCoefficientPolynomial, geometricPolynomial]
  | succ m ih =>
      rw [Nat.succ_mul, periodicCoefficientPolynomial_add d W m W z le_rfl,
        ih, geometricPolynomial_succ]
      have hp : z ^ (m * W) = (z ^ W) ^ m := by
        rw [Nat.mul_comm m W, pow_mul]
      rw [hp]
      ring

theorem periodicCoefficientPolynomial_blocks (d : ℕ → ℂ)
    (W m r : ℕ) (z : ℂ) (hr : r ≤ W) :
    periodicCoefficientPolynomial d W (m * W + r) z =
      coefficientPolynomial d W z * geometricPolynomial m (z ^ W) +
        z ^ (m * W) * coefficientPolynomial d r z := by
  rw [periodicCoefficientPolynomial_add d W m r z hr,
    periodicCoefficientPolynomial_completeBlocks]

theorem norm_coefficientPrefix_le (d : ℕ → ℂ) {W N : ℕ} {D : ℝ}
    (hN : N ≤ W) (hd : ∀ n < W, ‖d n‖ ≤ D) :
    ‖coefficientPrefix d N‖ ≤ (N : ℝ) * D := by
  unfold coefficientPrefix
  calc
    ‖∑ j ∈ Finset.range N, d j‖ ≤ ∑ j ∈ Finset.range N, ‖d j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, D := by
      apply Finset.sum_le_sum
      intro j hj
      exact hd j ((Finset.mem_range.mp hj).trans_le hN)
    _ = (N : ℝ) * D := by simp

theorem norm_coefficientPolynomial_le (d : ℕ → ℂ) {W N : ℕ} {D : ℝ}
    (hN : N ≤ W) (hd : ∀ n < W, ‖d n‖ ≤ D) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖coefficientPolynomial d N z‖ ≤ (N : ℝ) * D := by
  unfold coefficientPolynomial
  calc
    ‖∑ j ∈ Finset.range N, d j * z ^ j‖ ≤
        ∑ j ∈ Finset.range N, ‖d j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, D := by
      apply Finset.sum_le_sum
      intro j hj
      simp only [norm_mul, norm_pow, hz, one_pow, mul_one]
      exact hd j ((Finset.mem_range.mp hj).trans_le hN)
    _ = (N : ℝ) * D := by simp

theorem norm_prefixPolynomial_le (d : ℕ → ℂ) (W : ℕ) {D : ℝ}
    (hD : 0 ≤ D) (hd : ∀ n < W, ‖d n‖ ≤ D) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖prefixPolynomial d W z‖ ≤ (W : ℝ) ^ 2 * D := by
  unfold prefixPolynomial
  calc
    ‖∑ j ∈ Finset.range W, coefficientPrefix d (j + 1) * z ^ j‖ ≤
        ∑ j ∈ Finset.range W, ‖coefficientPrefix d (j + 1) * z ^ j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range W, (W : ℝ) * D := by
      apply Finset.sum_le_sum
      intro j hj
      have hjW : j + 1 ≤ W := by have := Finset.mem_range.mp hj; omega
      simp only [norm_mul, norm_pow, hz, one_pow, mul_one]
      exact (norm_coefficientPrefix_le d hjW hd).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hjW) hD)
    _ = (W : ℝ) ^ 2 * D := by simp; ring

/-- Complete-block estimate from the exact zero-mode factorization. -/
theorem norm_completeBlocks_le (d : ℕ → ℂ) {W : ℕ} (hW : 0 < W)
    (m : ℕ) {D : ℝ} (hD : 0 ≤ D) (hd : ∀ n < W, ‖d n‖ ≤ D)
    (hmean : coefficientPrefix d W = 0) (z : ℂ) (hz : ‖z‖ = 1)
    (hU : (W : ℝ) / 2 ≤ ‖geometricPolynomial W z‖) :
    ‖coefficientPolynomial d W z * geometricPolynomial m (z ^ W)‖ ≤
      4 * (W : ℝ) * D := by
  let C := coefficientPolynomial d W z * geometricPolynomial m (z ^ W)
  have hR := norm_prefixPolynomial_le d W hD hd z hz
  have htwo : ‖(1 : ℂ) - (z ^ W) ^ m‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - (z ^ W) ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖(z ^ W) ^ m‖ :=
        norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hz]
  have hfactor := geometricPolynomial_mul_completeBlocks d W m z hmean
  have hproduct : ‖geometricPolynomial W z‖ * ‖C‖ ≤ 2 * ((W : ℝ) ^ 2 * D) := by
    calc
      ‖geometricPolynomial W z‖ * ‖C‖ = ‖geometricPolynomial W z * C‖ :=
        (norm_mul _ _).symm
      _ = ‖prefixPolynomial d W z * (1 - (z ^ W) ^ m)‖ :=
        congrArg norm hfactor
      _ = ‖prefixPolynomial d W z‖ * ‖(1 : ℂ) - (z ^ W) ^ m‖ := norm_mul _ _
      _ ≤ ‖prefixPolynomial d W z‖ * 2 :=
        mul_le_mul_of_nonneg_left htwo (norm_nonneg _)
      _ ≤ 2 * ((W : ℝ) ^ 2 * D) := by linarith
  have hscale := (mul_le_mul_of_nonneg_right hU (norm_nonneg C)).trans hproduct
  have hWr : 0 < (W : ℝ) := by exact_mod_cast hW
  change ‖C‖ ≤ 4 * (W : ℝ) * D
  by_contra! hn
  have hh := mul_lt_mul_of_pos_left hn hWr
  nlinarith

/-- Uniform bound for an arbitrary number of complete periods and a remainder. -/
theorem norm_periodicCoefficientPolynomial_le (d : ℕ → ℂ) {W : ℕ} (hW : 0 < W)
    (m r : ℕ) (hr : r ≤ W) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ n < W, ‖d n‖ ≤ D) (hmean : coefficientPrefix d W = 0)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hU : (W : ℝ) / 2 ≤ ‖geometricPolynomial W z‖) :
    ‖periodicCoefficientPolynomial d W (m * W + r) z‖ ≤
      5 * (W : ℝ) * D := by
  have hcomplete := norm_completeBlocks_le d hW m hD hd hmean z hz hU
  have hrbound : ‖coefficientPolynomial d r z‖ ≤ (W : ℝ) * D :=
    (norm_coefficientPolynomial_le d hr hd z hz).trans
      (mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ (W : ℝ) by exact_mod_cast hr) hD)
  rw [periodicCoefficientPolynomial_blocks d W m r z hr]
  calc
    ‖coefficientPolynomial d W z * geometricPolynomial m (z ^ W) +
        z ^ (m * W) * coefficientPolynomial d r z‖ ≤
      ‖coefficientPolynomial d W z * geometricPolynomial m (z ^ W)‖ +
        ‖z ^ (m * W) * coefficientPolynomial d r z‖ := norm_add_le _ _
    _ = ‖coefficientPolynomial d W z * geometricPolynomial m (z ^ W)‖ +
        ‖coefficientPolynomial d r z‖ := by simp [norm_mul, norm_pow, hz]
    _ ≤ 4 * (W : ℝ) * D + (W : ℝ) * D := add_le_add hcomplete hrbound
    _ = 5 * (W : ℝ) * D := by ring

theorem norm_periodicCoefficientPolynomial_any_le (d : ℕ → ℂ) {W : ℕ}
    (hW : 0 < W) (N : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ n < W, ‖d n‖ ≤ D) (hmean : coefficientPrefix d W = 0)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hU : (W : ℝ) / 2 ≤ ‖geometricPolynomial W z‖) :
    ‖periodicCoefficientPolynomial d W N z‖ ≤ 5 * (W : ℝ) * D := by
  have h := norm_periodicCoefficientPolynomial_le d hW (N / W) (N % W)
    (Nat.mod_lt N hW).le hD hd hmean z hz hU
  have heq : N / W * W + N % W = N := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N W
  simpa only [heq] using h

/-- Difference of two prefixes, to be identified with an annular sum. -/
theorem norm_periodicCoefficientPolynomial_sub_le (d : ℕ → ℂ) {W : ℕ}
    (hW : 0 < W) (M N : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ n < W, ‖d n‖ ≤ D) (hmean : coefficientPrefix d W = 0)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hU : (W : ℝ) / 2 ≤ ‖geometricPolynomial W z‖) :
    ‖periodicCoefficientPolynomial d W N z - periodicCoefficientPolynomial d W M z‖ ≤
      10 * (W : ℝ) * D := by
  calc
    _ ≤ ‖periodicCoefficientPolynomial d W N z‖ +
          ‖periodicCoefficientPolynomial d W M z‖ := norm_sub_le _ _
    _ ≤ 5 * (W : ℝ) * D + 5 * (W : ℝ) * D :=
      add_le_add
        (norm_periodicCoefficientPolynomial_any_le d hW N hD hd hmean z hz hU)
        (norm_periodicCoefficientPolynomial_any_le d hW M hD hd hmean z hz hU)
    _ = 10 * (W : ℝ) * D := by ring

end RiemannResearch.Analysis.PeriodicCenteringFactor
