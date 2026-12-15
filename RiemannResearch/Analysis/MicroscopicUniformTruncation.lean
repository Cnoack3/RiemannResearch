import RiemannResearch.Analysis.MicroscopicExponentialRanks
import RiemannResearch.Analysis.MicroscopicExponentialTails
import RiemannResearch.Analysis.MicroscopicRankCover
import RiemannResearch.Analysis.MicroscopicRankDeletion
import RiemannResearch.Analysis.MicroscopicSquareTailCriteria
import RiemannResearch.Analysis.MontgomeryFiniteIndexGap
import Mathlib.Tactic

/-!
# Simultaneous rank truncation and arbitrary label deletions

Use monotonicity of the collision-inclusive covers in their width.
Both bounds hold for all widths in a compact interval at one height,
including sets of labels and cutoffs selected after observing the zeros.
-/
noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicRankCover
open ActualZeroOrdinate ActualZeroWindowVariance MontgomeryPositiveGap ZeroDPPCollisionLoss

theorem actualRankTail_mono {T q Q : ℝ} (ht : 1 < T) (h : q ≤ Q) (J : ℕ) :
    actualRankTail T q J ≤ actualRankTail T Q J := by
  have hl := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hh := div_le_div_of_nonneg_right h (by positivity : 0 ≤ Real.log T / (2 * Real.pi))
  unfold actualRankTail rankTailCount
  refine div_le_div_of_nonneg_right ?_ (by unfold normalizer; positivity)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · next hx =>
      split
      · exact le_rfl
      · next hn => exact (hn ⟨hx.1,hx.2.trans hh⟩).elim
  · split <;> norm_num

theorem uniform_gap_truncation :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℝ, 0 < Q → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ q : ℝ, 0 ≤ q → q ≤ Q → ∀ J : ℕ,
        |positiveGapMass T q - finiteIndexGapMass T q J| ≤ C * Real.exp (-c*(J:ℝ)) := by
  obtain ⟨c,hc,h⟩ := uniform_rank_exponent
  refine ⟨c,hc,?_⟩
  intro Q hQ
  obtain ⟨C,hC,he⟩ := h Q hQ
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with T hT ht
  exact fun q _ hq J => (positiveGapMass_sub_finiteIndexGapMass_le ht q J).trans
    ((actualRankTail_mono ht hq J).trans (hT J))

end RiemannResearch.Analysis.MicroscopicRankCover

namespace RiemannResearch.Analysis.MicroscopicRankDeletion
open ActualZeroOrdinate MicroscopicRankCover ZeroDPPCollisionLoss ZeroDPPRankVacancy

theorem uniform_deleted_pairs {Q : ℝ} (hQ : 0 < Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ S : Finset ℕ,
      S ⊆ Finset.range (Ncount 0 T) → ∀ q : ℝ, 0 ≤ q → q ≤ Q →
      let d := (S.card : ℝ) / normalizer T
      d ≤ 1 → deletedPairCount (Ncount 0 T) S (cutoffOrdinate T)
        (q / (Real.log T / (2 * Real.pi))) / normalizer T ≤ C*d*(1-Real.log d) := by
  obtain ⟨C,hC,he⟩ := eventually_deletedPairCount_log hQ
    (MicroscopicCountTail.translated_fourth_and_square (2*Q)).2
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with T hT ht
  intro S hS q _ hq d hd
  have hl := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hh := div_le_div_of_nonneg_right hq (by positivity : 0 ≤ Real.log T / (2 * Real.pi))
  refine le_trans ?_ (hT S hS hd)
  refine div_le_div_of_nonneg_right ?_ (by unfold normalizer; positivity)
  unfold deletedPairCount
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · next hx =>
      split
      · exact le_rfl
      · next hn => exact (hn ⟨hx.1,hx.2.1.trans hh,hx.2.2⟩).elim
  · split <;> norm_num

end RiemannResearch.Analysis.MicroscopicRankDeletion

namespace RiemannResearch.Analysis.MicroscopicSquareTailCriteria
open ActualZeroOrdinate ActualZeroWindowVariance MontgomeryPositiveGap MicroscopicRankCover
open ZeroDPPCorrelation ZeroDPPCollisionLoss ZeroDPPRankVacancy MicroscopicPrimeVacancy
open RiemannResearch.Probability.DPP.ZeroOrdinateInfinite

theorem vanishing_actual_squares (b : ℝ) : VanishingTranslatedSquareTail b :=
  vanishingTranslatedSquareTail_of_exponential
    (MicroscopicCountTail.translated_fourth_and_square b).2

/-- A choice of divergent ranks at rational widths is the only schedule condition. -/
theorem positiveGapPCC_iff_divergent_ranks {J : ℚ → ℝ → ℕ}
    (hJ : ∀ q : ℚ, 0 < q → Tendsto (J q) atTop atTop) :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T : ℝ => finiteIndexGapMass T q (J q T)) atTop (𝓝 (sineGapMass q)) :=
  positiveGapPCC_iff_movingRank hJ (fun _ _ => vanishing_actual_squares _)

theorem prime_triangleLoss_iff_deleted :
    (∀ a b : ℝ, 0 ≤ a → a < b →
      Tendsto (fun T : ℝ => triangleLoss primeFrequencies T a b) atTop (𝓝 0)) ↔
      Tendsto primeDeletedFraction atTop (𝓝 0) :=
  prime_triangleLoss_all_intervals_iff_deleted (fun _ _ => vanishing_actual_squares _)

/-- info: 'RiemannResearch.Analysis.MicroscopicSquareTailCriteria.positiveGapPCC_iff_divergent_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_divergent_ranks

end RiemannResearch.Analysis.MicroscopicSquareTailCriteria
