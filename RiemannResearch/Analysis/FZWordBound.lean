import RiemannResearch.Analysis.FZWordLabels
import RiemannResearch.Analysis.FZWordDiagonal
import RiemannResearch.Analysis.FZWordSign
import RiemannResearch.Analysis.FZWordSaving
import RiemannResearch.Analysis.FZMixedCriterion
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZShiftBalance
import Mathlib.Tactic

/-!
# Quantitative upper bounds for the distinct-label signed remainder

At the edge the saving tends to 5/24 as the fixed width decreases.
The remaining upper bound is strictly positive. The sign required
for MixedWordUpper stays open.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace


theorem distinct_upper_of_RH (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hu : r ≤ 1) :
    distinctTop r c ≤ 1/r+r/3 - 1 := by
  have hrc := hu.trans hc
  rw [distinctTop_iff hRH hr hu hrc]
  intro ε he
  filter_upwards [translated_upper hRH hr hu he,
    (distinct_shift_limit hRH hr hu hrc).eventually_le_const (half_pos he)] with T h h'
  have hb := h c
  rw [highTriangle_exact _ _ hr] at hb
  linarith only [hb,h']

theorem distinct_strip_of_RH (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hu : c + r ≤ 2) :
    distinctTop r c ≤ 1/r+r/3 - 1 - stripSaving (2-c-r) := by
  have h₁ : r ≤ 1 := by linarith
  have hrc := h₁.trans hc
  rw [distinctTop_iff hRH hr h₁ hrc]
  intro ε he
  filter_upwards [shifted_strip_of_RH hRH hr hc hu (half_pos he),
    (distinct_shift_limit hRH hr h₁ hrc).eventually_le_const (half_pos he)] with T h h'
  linarith only [h,h']

theorem mixed_strip_of_RH (hRH : RiemannHypothesis) {r c ε : ℝ}
    (hr : 0 < r) (hc : 1 ≤ c) (hu : c + r ≤ 2) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, mixedTest T r c ≤ 1/r+r/3 - stripSaving (2-c-r) + ε := by
  have h₁ : r ≤ 1 := by linarith
  have hrc := h₁.trans hc
  have hd := (distinctTop_iff hRH hr h₁ hrc _).mp (distinct_strip_of_RH hRH hr hc hu)
  filter_upwards [hd _ (half_pos he),eventually_gt_atTop (0 : ℝ),
    (sameWords_limit hr hrc).eventually_le_const (lt_add_of_pos_right _ (half_pos he))]
      with T h ht h'
  rw [mixed_labels_exact ht]
  linarith only [h,h']

theorem stripSaving_positive {r c : ℝ} (hr : 0 < r) (hc : 1 ≤ c) (hu : c + r < 2) :
    0 < stripSaving (2-c-r) := by
  have hd : 0 < 2-c-r := by linarith
  have hd' : 2-c-r ≤ 1 := by linarith
  have h : 0 < 30-6*(2-c-r)^2 := by nlinarith
  unfold stripSaving
  positivity

theorem edgeSaving_limit :
    Tendsto (fun r => stripSaving (2-1-r)) (𝓝[>] (0:ℝ)) (𝓝 (5/24)) := by
  have hc : ContinuousAt (fun r => stripSaving (2-1-r)) (0:ℝ) := by
    unfold stripSaving
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  rw [show (5:ℝ)/24 = stripSaving (2-1-0) by norm_num [stripSaving]]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem distinct_fifth (hRH : RiemannHypothesis) :
    distinctTop (1/5) 1 ≤ 2163/545 := by
  have h := distinct_strip_of_RH hRH (r:=1/5) (c:=1) (by norm_num) le_rfl (by norm_num)
  norm_num [stripSaving] at h ⊢
  exact h

/-- info: 'RiemannResearch.Analysis.AnnularPairs.distinct_upper_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_upper_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.distinct_strip_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_strip_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_strip_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_strip_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.edgeSaving_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edgeSaving_limit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.distinct_fifth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_fifth

end RiemannResearch.Analysis.AnnularPairs
