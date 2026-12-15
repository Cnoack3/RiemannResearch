import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.MarkedFourierTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Negative regions of the retained-band spectral weight

Source: direct trigonometric evaluation of the signed dilation test in
EXACT_ZETA_COVARIANCE.md. These identities identify the sign obstruction to
replacing the signed comparison by an upper estimate for the periodogram.
The statements concern the deterministic Fourier weight, not a counterexample
to any assertion about the actual zeta-zero periodogram.
-/

noncomputable section

namespace RiemannResearch.Analysis.ExactDyadicUnfolding

open MarkedFourierTail

/-- The first half-period has an exactly negative signed Fourier weight. -/
theorem weight_half_period_eq {r : ℝ} (hr : 0 < r) :
    weight r (1 / (2 * r)) = -(6 * r ^ 2 / Real.pi ^ 2) := by
  have hx : (1 : ℝ) / (2 * r) ≠ 0 := by positivity
  have htwo : Real.pi * (2 * r) * (1 / (2 * r)) = Real.pi := by
    field_simp [hr.ne']
    <;> ring
  have hone : Real.pi * r * (1 / (2 * r)) = Real.pi / 2 := by
    field_simp [hr.ne']
    <;> ring
  simp only [weight, tentTransform, if_neg hx]
  rw [htwo, hone, Real.sin_pi, Real.sin_pi_div_two]
  simp only [zero_div, zero_pow, zero_sub]
  field_simp [Real.pi_ne_zero, hr.ne']
  <;> ring

/-- For a width below one half this negative point already lies above frequency one. -/
theorem weight_half_period_beyond_one {r : ℝ} (hr : 0 < r) (hu : r < 1 / 2) :
    1 < 1 / (2 * r) ∧ weight r (1 / (2 * r)) < 0 := by
  constructor
  · apply (lt_div_iff₀ (show 0 < 2 * r by positivity)).mpr
    linarith
  · rw [weight_half_period_eq hr]
    exact neg_lt_zero.mpr (by positivity)

/-- Exact negative values at every positive odd half-period. -/
theorem weight_odd_half_period_eq {r : ℝ} (hr : 0 < r) (n : ℕ) :
    weight r ((2 * (n : ℝ) + 1) / (2 * r)) =
      -(6 * r ^ 2 / (Real.pi ^ 2 * (2 * (n : ℝ) + 1) ^ 2)) := by
  have hn : 0 < 2 * (n : ℝ) + 1 := by positivity
  have hx : (2 * (n : ℝ) + 1) / (2 * r) ≠ 0 := by positivity
  have htwo : Real.pi * (2 * r) * ((2 * (n : ℝ) + 1) / (2 * r)) =
      ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp [hr.ne']
    <;> ring
  have hone : Real.pi * r * ((2 * (n : ℝ) + 1) / (2 * r)) =
      Real.pi / 2 + (n : ℝ) * Real.pi := by
    field_simp [hr.ne']
    <;> ring
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  simp only [weight, tentTransform, if_neg hx]
  rw [htwo, hone, Real.sin_nat_mul_pi, Real.sin_add_nat_mul_pi,
    Real.sin_pi_div_two]
  simp only [zero_div, zero_pow, zero_sub, mul_one]
  rw [div_pow, hsq]
  field_simp [Real.pi_ne_zero, hr.ne', hn.ne']
  <;> ring

/-- Every positive width has negative Fourier weight arbitrarily far out. -/
theorem exists_weight_neg_above {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ∃ ξ : ℝ, A < ξ ∧ weight r ξ < 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r * A)
  refine ⟨(2 * (n : ℝ) + 1) / (2 * r), ?_, ?_⟩
  · apply (lt_div_iff₀ (show 0 < 2 * r by positivity)).mpr
    nlinarith
  · rw [weight_odd_half_period_eq hr n]
    exact neg_lt_zero.mpr (by positivity)

/-- In particular, no complete retained band may assume positivity past one. -/
theorem exists_weight_neg_beyond_one {r : ℝ} (hr : 0 < r) :
    ∃ ξ : ℝ, 1 < ξ ∧ weight r ξ < 0 :=
  exists_weight_neg_above hr 1

end RiemannResearch.Analysis.ExactDyadicUnfolding
