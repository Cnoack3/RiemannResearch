/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.AdaptiveChronologicalHaar
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.ActualInfinitePrimeTorus
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sparse exceptions in chronological prime phase sampling

Source: the Compact Orbit question on sublogarithmic lags. A countable
array of offsets can depend on the start, and an asymptotically negligible
set of starts can have arbitrarily large offsets. Starts outside the
exceptional set always sample actual occurrences.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open ActualZeroOrdinate CompactGaugeOrbitLaw
open scoped BoundedContinuousFunction

local instance sparseChronoTorusMeasurable : MeasurableSpace PrimeTorus := borel PrimeTorus
local instance sparseChronoTorusBorel : BorelSpace PrimeTorus := ⟨rfl⟩

/-- Replacing any set of rows has cost at most twice its mass for
tests in the unit ball. The rows need not be measurable functions of T. -/
theorem rankLaw_sparse_error {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [TopologicalSpace X] {n : ℕ} (hn : 0 < n) (a b : ℕ → X) (bad : Finset ℕ)
    (h : ∀ j ∈ Finset.range n, j ∉ bad → a j = b j) (f : X →ᵇ ℂ) :
    ‖(∫ x, f x ∂rankLaw n a) - ∫ x, f x ∂rankLaw n b‖ ≤
      2 * ‖f‖ * (bad.card / (n : ℝ)) := by
  rw [integral_rankLaw hn, integral_rankLaw hn, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hs : ‖∑ j ∈ Finset.range n, (f (a j) - f (b j))‖ ≤ bad.card * (2 * ‖f‖) := by
    refine (_root_.norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range n, if j ∈ bad then 2 * ‖f‖ else 0 := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases hb : j ∈ bad
        · rw [if_pos hb, two_mul]
          exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
        · simp [hb, h j hj hb]
      _ ≤ _ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card (show
          (Finset.range n).filter (fun j => j ∈ bad) ⊆ bad from
            fun _ hj => (Finset.mem_filter.mp hj).2)
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
    (by rw [div_eq_mul_inv]; ring)

/-- Arbitrarily large adaptive lags on a vanishing fraction of starts
do not change the joint marked Haar limit. The cutoff convention is
unchanged for exceptional offsets beyond the end of the list. -/
theorem tendsto_adaptiveRankLaw_sparse {ι : Type} [Countable ι]
    (ell : ℝ → ℕ) (h : Tendsto (fun T => (ell T : ℝ) / Real.log T) atTop (𝓝 0))
    (pick : ℝ → ℕ → ι → ℕ) (bad : ℝ → Finset ℕ)
    (hp : ∀ᶠ T in atTop, ∀ j ∈ Finset.range (Ncount 0 T - ell T),
      j ∉ bad T → ∀ i, pick T j i ≤ ell T)
    (hb : Tendsto (fun T => ((bad T).card : ℝ) / ((Ncount 0 T - ell T : ℕ) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun T => adaptiveRankLaw T (ell T) (pick T)) atTop (𝓝 (markedDiagonal ι)) := by
  let clip := fun (T : ℝ) (j : ℕ) (i : ι) => min (pick T j i) (ell T)
  have hc := tendsto_adaptiveRankLaw ell h clip (fun _ _ _ => min_le_right _ _)
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro f
  let A := fun (g : ℝ → ℕ → ι → ℕ) T => ∫ x, f x ∂adaptiveRankLaw T (ell T) (g T)
  have hd : Tendsto (fun T => A pick T - A clip T) atTop (𝓝 0) := by
    have hz := hb.const_mul (2 * ‖f‖)
    rw [mul_zero] at hz
    apply squeeze_zero_norm' _ hz
    filter_upwards [valid_eventually ell (validFraction_tendsto ell h), hp] with T hm hT
    unfold A adaptiveRankLaw
    refine rankLaw_sparse_error hm _ _ (bad T) ?_ f
    intro j hj hj'
    have he : clip T j = pick T j := funext fun i => min_eq_left (hT j hj hj' i)
    rw [he]
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hc f
  change Tendsto (A clip) _ _ at hf
  simpa only [sub_add_cancel, zero_add, A] using hd.add hf

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.tendsto_adaptiveRankLaw_sparse'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_adaptiveRankLaw_sparse

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
