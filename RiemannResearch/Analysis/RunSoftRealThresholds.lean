/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunSoftTransport
import RiemannResearch.Analysis.RunSoftStrip
import RiemannResearch.Analysis.RunAdaptiveHalf
import RiemannResearch.Analysis.RunJumpBias
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunSingleFifth
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.EndpointTransport
import Mathlib.Analysis.SpecificLimits.Normed
import RiemannResearch.Analysis.RunJumpBand
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Uniformity for compact sets of real thresholds

For positive displacement the leading wave grows. Every compact set below
the displacement, including a set containing negative thresholds, is covered
by the same exceptional set estimate.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate
open RiemannResearch.Analysis.EndpointTransport

theorem frequency_of_scaled_wave {j k : ℕ} {z : ℂ} (hmul : 0 < zeroMult z)
    (hlim : Tendsto (fun r => Real.exp (-(runCenter (runIndex (testValuation j k) r) * rate j z)) *
        riseAt (testValuation j k) r + wave j (runCenter (runIndex (testValuation j k) r)) z)
      atTop (𝓝 0))
    (hi : Irrational (stride (testValuation j k) * freq j z / (2 * Real.pi)))
    {d : ℝ} (hd : d < rate j z) : JumpFrequency j k d (1 / 2) := by
  intro δ hδ
  obtain ⟨K, hK⟩ := half_rise_of_wave hmul hlim hi hd (show 1 / 2 - δ < 1 / 2 by linarith)
  filter_upwards [eventually_ge_atTop K] with N hn
  intro a
  obtain ⟨hl, hr⟩ := hK N hn a
  unfold jumpCount
  rw [abs_le]
  constructor <;> linarith only [hl, hr]

def realJumpOutlier (j : ℕ) : Prop :=
  0 < slopeRate j ∧ ∃ k : ℕ, ∃ d : ℝ, d < slopeRate j ∧ ¬ JumpFrequency j k d (1 / 2)

private theorem real_outlier_step {j i : ℕ} (hj : 4 ≤ j) (h : realJumpOutlier j)
    (hi : j < i) {z : ℂ} (hz : FirstLeader j z) (hz' : FirstLeader i z) :
    rationalStep j z := by
  obtain ⟨hs, k, b, hb, hw⟩ := h
  obtain ⟨u, hu⟩ := slopeRate_attained hs
  obtain ⟨hu, heu⟩ := Finset.mem_filter.mp hu
  have hr := heu.symm.le.trans (hz.2.1 u hu)
  have hl : leaders j (rate j z) = {z} := by
    ext w
    rw [leaders, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => first_unique (by omega) hi hz hz' h.1 h.2, by
      rintro rfl
      exact ⟨hz.1, rfl⟩⟩
  refine ⟨k, fun hrot => hw (frequency_of_scaled_wave (multiplicity_pos hz.1) ?_ hrot
    (hb.trans_le hr))⟩
  obtain ⟨hv, hs'⟩ := testValuation_spec hj k
  simpa only [leadingWave, hl, Finset.sum_singleton] using
    rise_leaders hv hs' (hs.le.trans hr) hz.2.1

theorem real_outlier_power {t : ℝ} (hD : 0 < maximalDisplacement)
    (ht : stripPower maximalDisplacement < t) :
    Summable (slopeWeight realJumpOutlier t) := by
  obtain ⟨b, hb, hd, hu, ht'⟩ := stripPower_witness hD ht
  obtain ⟨s, hs, hst⟩ := exists_between ht'
  have hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < s := by
    rw [show 1 - (1 / 2 + b) = 1 / 2 - b by ring, show 2 - (1 / 2 + b) = 3 / 2 - b by ring]
    exact hs
  have hp : 0 < stripPower b := div_pos (by linarith) (by linarith)
  exact slopeWeight_of_count (hp.trans ht') hst (Eventually.of_forall fun _ => id)
    (aliasBand_power_zero (P := realJumpOutlier) real_outlier_step hb hd hu hq)

def CompactSoftLaw (K : Set ℝ) (j : ℕ) : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, ∀ d : ℕ → ℝ,
    (∀ i, d i ∈ K) → Plan (softSample j k a d) N (1 / 2) (ε * N)

theorem compact_of_frequencies {K : Set ℝ} (hc : IsCompact K) {b : ℝ}
    (hs : K ⊆ Set.Iio b) {j : ℕ}
    (hf : ∀ k, ∀ d < b, JumpFrequency j k d (1 / 2)) : CompactSoftLaw K j := by
  rcases K.eq_empty_or_nonempty with h | h
  · subst K
    exact fun _ _ _ => Eventually.of_forall fun _ _ _ hd => (hd 0).elim
  obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn h continuousOn_id
  obtain ⟨l, hl, hmin⟩ := hc.exists_isMinOn h continuousOn_id
  obtain ⟨c, hc', hb⟩ := exists_between (show u < b from hs hu)
  intro k ε hε
  have ht := transport_of_frequencies hc' (by norm_num) (by norm_num)
    (hf k l (hs hl)) (hf k c hb)
  filter_upwards [ht ε hε] with N hn
  exact fun a d hd => hn a d (fun i => hmin (hd i)) (fun i => hmax (hd i))

theorem real_compact_positive {K : Set ℝ} (hc : IsCompact K)
    (hs : K ⊆ Set.Iio maximalDisplacement) (hD : 0 < maximalDisplacement) :
    ∀ᶠ j in atTop, ¬ realJumpOutlier j → CompactSoftLaw K j := by
  rcases K.eq_empty_or_nonempty with h | h
  · subst K
    exact Eventually.of_forall fun _ _ _ _ _ =>
      Eventually.of_forall fun _ _ _ hd => (hd 0).elim
  obtain ⟨u, hu, hm⟩ := hc.exists_isMaxOn h continuousOn_id
  filter_upwards [slopeRate_tendsto.eventually_const_lt hD,
    slopeRate_tendsto.eventually_const_lt (show u < maximalDisplacement from hs hu)]
    with j hj hj'
  intro hn
  exact compact_of_frequencies hc (b := slopeRate j)
    (fun _ hx => lt_of_le_of_lt (hm hx) hj') fun k d hd =>
      Classical.byContradiction fun hf => hn ⟨hj, k, d, hd, hf⟩

#print axioms real_outlier_power
#print axioms real_compact_positive

end RiemannResearch.Analysis.PrimeRuns
