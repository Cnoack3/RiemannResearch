/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BinaryPairSimplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary marginal transfer at fixed unfolded widths

This formalizes the [DPP Atlas](https://chatgpt.com/space/page_fd7d258027408191ad7289cbddd922bd)
deduction from a comparison model with quartic pair probability. The marginal
comparison retains its order of quantifiers, with the width chosen before the
large-height tail. The Fujii third-moment input and the arithmetic comparison
are premises of the density conclusion.
-/

noncomputable section
open Filter Set Asymptotics Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ContourWindowExclusion
open ActualZeroOrdinate ActualZeroCollisionCertificate DyadicGapVarianceDuality
open DyadicPrimeGapZeroMode PrimeCountingWindow

/-- At every sufficiently small fixed width the actual and comparison pair probabilities
have an eventual discrepancy bounded by an arbitrary multiple of that width. -/
def BinaryMarginalComparison (Q : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioc (0 : ℝ) δ,
    ∀ᶠ T : ℝ in atTop, |pairProbability T (r / scale T) - Q T r| ≤ ε * r

/-- Quartic repulsion and the fixed-width marginal comparison imply the sparse binary bound. -/
theorem sparseBinary_of_quartic_marginal {Q : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop, Q T r ≤ C * r ^ 4)
    (hmarginal : BinaryMarginalComparison Q) : SparseBinaryUpper := by
  intro c hc
  obtain ⟨δ, hδ, hnear⟩ := hmarginal (c / 2) (half_pos hc)
  let r := min δ (min 1 (c / (2 * (C + 1))))
  have hr : 0 < r := lt_min hδ (lt_min zero_lt_one (by positivity))
  have hr₁ : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := min_le_left _ _
  have hrC : r ≤ c / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hunit : r ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hr.le hr₁ 2
  have hquartic : C * r ^ 4 ≤ c / 2 * r := by
    have hlin := (le_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hrC
    have hpow : r ^ 4 ≤ r ^ 2 := by
      calc
        _ = r ^ 2 * r ^ 2 := by ring
        _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hunit (sq_nonneg _)
        _ = _ := mul_one _
    calc
      _ ≤ C * r ^ 2 := mul_le_mul_of_nonneg_left hpow hC
      _ = (C * r) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hlin, hr.le]) hr.le
  refine ⟨r, hr, hr₁, ?_⟩
  filter_upwards [hQ r ⟨hr, hr₁⟩, hnear r ⟨hr, hrδ⟩] with T hmodel herror
  have h := (le_abs_self (pairProbability T (r / scale T) - Q T r)).trans herror
  linarith only [h, hmodel, hquartic]

/-- The two arithmetic density conclusions from a quartic binary comparison and the
Fujii microscopic third moment. -/
theorem hmh_and_density_of_quartic_marginal (F : FujiiDyadicThird)
    {Q : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ T : ℝ in atTop, Q T r ≤ C * r ^ 4)
    (hmarginal : BinaryMarginalComparison Q) :
    ((fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T, (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) ∧
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => ((simpleCriticalCount (2 * T) : ℝ) - simpleCriticalCount T) /
      (Ncount T (2 * T) : ℝ)) atTop (𝓝 1) :=
  hmh_and_density_of_sparse_binary (fixedWidthThird_of_fujii F)
    (sparseBinary_of_quartic_marginal hC hQ hmarginal)

end RiemannResearch.Analysis.ContourWindowExclusion
