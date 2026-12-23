/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed mixed moments for two prime marks

Sources for the observables and the character hypothesis are the two-mark
Gibbs catalog (2026-12-22) and RH/PrimePhaseTracyWidom.md, equation (3).
The finite algebra here accepts a discrepancy for each signed Fourier word.
There is no independence assumption on the occurrence labels.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.TwoMarkMoments

variable {I J Ω : Type*} [Fintype I] [Fintype J] [Fintype Ω]

/-- Each position chooses a signed prime power. Zero coefficients allow
different marks, displacements and supports at each position. -/
def mixed (w : Ω → ℂ) (c : I → J → ℂ) (z : J → Ω → ℂ) : ℂ :=
  ∑ a, w a * ∏ i, ∑ j, c i j * z j a

/-- Average of a word in the common phase variables. -/
def word (w : Ω → ℂ) (z : J → Ω → ℂ) (f : I → J) : ℂ :=
  ∑ a, w a * ∏ i, z (f i) a

variable [DecidableEq I]

/-- Insert the Haar value (one for a balanced word, zero otherwise),
or another comparison functional, before estimating absolute values. -/
def model (c : I → J → ℂ) (H : (I → J) → ℂ) : ℂ :=
  ∑ f : I → J, (∏ i, c i (f i)) * H f

theorem mixed_exact (w : Ω → ℂ) (c : I → J → ℂ) (z : J → Ω → ℂ)
    (H : (I → J) → ℂ) :
    mixed w c z - model c H =
      ∑ f : I → J, (∏ i, c i (f i)) * (word w z f - H f) := by
  have he : mixed w c z = model c (word w z) := by
    unfold mixed model word
    simp_rw [Fintype.prod_sum (κ := fun _ : I => J), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [he]
  simp only [model, mul_sub, Finset.sum_sub_distrib]

/-- The loss is the product of coefficient one-norms. There is no
extra factor for the cardinality of the character box. -/
theorem mixed_bound (w : Ω → ℂ) (c : I → J → ℂ) (z : J → Ω → ℂ)
    (H : (I → J) → ℂ) (ε : ℝ) (h : ∀ f, ‖word w z f - H f‖ ≤ ε) :
    ‖mixed w c z - model c H‖ ≤ (∏ i, ∑ j, ‖c i j‖) * ε := by
  rw [mixed_exact, Fintype.prod_sum (κ := fun _ : I => J), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left (h f) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

/-- Unnormalized character sums on nested zero windows. -/
theorem bulk_bound (s₂ s₁ : ℂ) (N₂ N₁ ε : ℝ)
    (h₂ : ‖s₂‖ ≤ N₂ * ε) (h₁ : ‖s₁‖ ≤ N₁ * ε) :
    ‖s₂ - s₁‖ ≤ (N₂ + N₁) * ε := by
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₂ h₁)

/-- Exact covariance defect for a probability distribution on frequencies. -/
theorem defect_exact (b θ : J → ℝ) (hb : ∑ j, b j = 1) :
    1 - (∑ j, b j * Real.cos (θ j)) =
      ∑ j, b j * (1 - Real.cos (θ j)) := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hb]

/-- A quadratic bound applicable both to collapse and to the carrier
removed from a short logarithmic frequency band. -/
theorem defect_bound (b θ : J → ℝ) (hb : ∑ j, b j = 1)
    (hpos : ∀ j, 0 ≤ b j) :
    1 - (∑ j, b j * Real.cos (θ j)) ≤ ∑ j, b j * (θ j ^ 2 / 2) := by
  rw [defect_exact b θ hb]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hpos j)
  have h : |Real.sin (θ j / 2)| ≤ |θ j / 2| := Real.abs_sin_le_abs
  have hsq := mul_self_le_mul_self (abs_nonneg _) h
  rw [← sq, ← sq, sq_abs, sq_abs] at hsq
  have hc := Real.cos_two_mul (θ j / 2)
  have hs := Real.sin_sq_add_cos_sq (θ j / 2)
  rw [show 2 * (θ j / 2) = θ j by ring] at hc
  nlinarith

/-- If the fractions of the successive variance intervals traversed
by an increment are in [0,1], its variance is at most elapsed time. -/
theorem clock_variance (b r : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    (∑ j, b j * r j ^ 2) ≤ ∑ j, b j * r j := by
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hb j)
  simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left (hr' j) (hr j)

/-- Coefficient cost for one interpolated prime layer. Here c is the
absolute cosine amplitude after multiplying by the fraction traversed. -/
theorem clock_mass (b r c : J → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    (hc : ∀ j, c j ^ 2 = 2 * (b j * r j ^ 2)) :
    (∑ j, c j) ^ 2 ≤ (2 * (Fintype.card J : ℝ)) * ∑ j, b j * r j := by
  have hcs : (∑ j, c j) ^ 2 ≤ (Fintype.card J : ℝ) * ∑ j, c j ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1 : ℝ)) c
  refine hcs.trans ?_
  simp_rw [hc]
  rw [← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (Fintype.card J : ℝ) 2]
  exact mul_le_mul_of_nonneg_left (clock_variance b r hb hr hr')
    (mul_nonneg zero_le_two (Nat.cast_nonneg _))

/-- In a fourth-moment transfer, a coefficient one-norm loss bounded
by sqrt(D h) still gives the Kolmogorov exponent two. -/
theorem fourth_transfer (actual reference ε D h M : ℝ)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hm : M ^ 2 ≤ D * h)
    (ha : |actual - reference| ≤ ε * M ^ 4)
    (hr : reference ≤ 3 * h ^ 2) :
    actual ≤ (3 + ε * D ^ 2) * h ^ 2 := by
  have hm' : M ^ 4 ≤ (D * h) ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hM _) hm 2
  have ht := (le_abs_self _).trans (ha.trans (mul_le_mul_of_nonneg_left hm' hε))
  linarith only [ht, hr]

end RiemannResearch.Analysis.TwoMarkMoments
