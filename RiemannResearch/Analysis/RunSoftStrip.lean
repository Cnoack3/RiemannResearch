/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunSoftTransport
import RiemannResearch.Analysis.EndpointTransport
import RiemannResearch.Analysis.RunJumpBias
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunEdgeHeight
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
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
# Power weights and the continuous strip criterion

The exceptional set is independent of the compact interval, progression,
window and Lipschitz test. The lower endpoint of the allowable strip
schedule uses the verified height in RunEdgeHeight.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate
open RiemannResearch.Analysis.EndpointTransport

def stripPower (b : ℝ) : ℝ := 3 * (1 / 2 - b) / (3 / 2 - b)

theorem displacement_at_most_half : maximalDisplacement ≤ 1 / 2 := by
  refine csSup_le (show positiveDisplacements.Nonempty from ⟨0, Or.inl rfl⟩) ?_
  rintro _ (rfl|⟨T, ρ, hρ, rfl⟩)
  · norm_num
  · obtain ⟨⟨_, h₀, h₁⟩, _, _⟩ := mem_cutoff.mp hρ
    rw [abs_le]
    constructor <;> linarith

theorem stripPower_strict {u b : ℝ} (h : u < b) (hb : b ≤ 1 / 2) :
    stripPower b < stripPower u := by
  unfold stripPower
  rw [div_lt_div_iff₀ (by linarith : 0 < 3 / 2 - b) (by linarith : 0 < 3 / 2 - u)]
  linarith only [h]

theorem stripPower_witness {t : ℝ} (hD : 0 < maximalDisplacement)
    (ht : stripPower maximalDisplacement < t) :
    ∃ b, 0 ≤ b ∧ b < maximalDisplacement ∧ b < 1 / 2 ∧ stripPower b < t := by
  have hhalf := displacement_at_most_half
  have hc : ContinuousAt stripPower maximalDisplacement :=
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id)
      (by change (3 : ℝ) / 2 - maximalDisplacement ≠ 0; linarith)
  have h : ∀ᶠ b in 𝓝[<] maximalDisplacement, 0 < b ∧ b < maximalDisplacement ∧
      stripPower b < t := by
    have hi : Tendsto (fun b : ℝ => b) (𝓝[<] maximalDisplacement) (𝓝 maximalDisplacement) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hl : ∀ᶠ b in 𝓝[<] maximalDisplacement, b < maximalDisplacement := self_mem_nhdsWithin
    exact (hi.eventually_const_lt hD).and (hl.and ((hc.tendsto.comp hi).eventually_lt_const ht))
  obtain ⟨b, hb, hd, ht'⟩ := h.exists
  exact ⟨b, hb.le, hd, hd.trans_le hhalf, ht'⟩

theorem outlier_power {t : ℝ} (hD : 0 < maximalDisplacement)
    (ht : stripPower maximalDisplacement < t) :
    Summable (slopeWeight jumpOutlier t) := by
  obtain ⟨_, hb, hd, hu, ht'⟩ := stripPower_witness hD ht
  exact slopeWeight_summable (Eventually.of_forall fun _ => id) hb hd hu ht'

theorem transport_below_rate {j : ℕ} (hj : ¬ jumpOutlier j) (k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hr : u < slopeRate j) : SoftTransport j k 0 u (1 / 2) := by
  obtain ⟨h, huh, hh⟩ := exists_between hr
  exact transport_of_frequencies huh (by norm_num) (by norm_num)
    (Classical.byContradiction fun hn => hj ⟨k, 0, le_rfl, hu.trans_lt hr, hn⟩)
    (Classical.byContradiction fun hn => hj ⟨k, h, hu.trans huh.le, hh, hn⟩)

/-- A single exceptional set works for all compact sets and progressions.
The minimum window length is allowed to depend on j, k and the compact set. -/
theorem transport_compact {K : Set ℝ} (hc : IsCompact K)
    (hs : K ⊆ Set.Ico 0 maximalDisplacement) :
    ∀ᶠ j in atTop, ¬ jumpOutlier j → ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, ∀ d : ℕ → ℝ, (∀ i, d i ∈ K) →
        Plan (softSample j k a d) N (1 / 2) (ε * N) := by
  rcases K.eq_empty_or_nonempty with h | h
  · subst K
    exact Eventually.of_forall fun _ _ _ _ _ =>
      Eventually.of_forall fun _ _ _ hd => (hd 0).elim
  obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn h continuousOn_id
  filter_upwards [slopeRate_tendsto.eventually_const_lt (hs hu).2] with j hj
  intro he k ε hε
  filter_upwards [transport_below_rate he k (hs hu).1 hj ε hε] with N hn
  exact fun a d hd => hn a d (fun i => (hs (hd i)).1) (fun i => hmax (hd i))

/-- Includes failure of the coupling for any adaptive sampling in [0,u]. -/
def transportException (u : ℝ) (j : ℕ) : Prop :=
  ∃ k, ¬ SoftTransport j k 0 u (1 / 2)

theorem transport_power {d : ℕ → ℝ} {t : ℝ} (hD : 0 < maximalDisplacement)
    (hd : ∀ᶠ j in atTop, 0 ≤ d j ∧ d j < slopeRate j)
    (ht : stripPower maximalDisplacement < t) :
    Summable (slopeWeight (fun j => transportException (d j) j) t) := by
  obtain ⟨_, hb, hh, hu, ht'⟩ := stripPower_witness hD ht
  refine slopeWeight_summable ?_ hb hh hu ht'
  filter_upwards [hd] with j hj
  rintro ⟨k, hk⟩
  exact Classical.byContradiction fun hn => hk (transport_below_rate hn k hj.1 hj.2)

open scoped Classical in
theorem transport_count {d : ℕ → ℝ} {t : ℝ} (hD : 0 < maximalDisplacement)
    (hd : ∀ᶠ j in atTop, 0 ≤ d j ∧ d j < slopeRate j)
    (ht : stripPower maximalDisplacement < t) :
    Tendsto (fun M : ℕ => (((Finset.Icc M (M ^ 2)).filter
      (fun j => transportException (d j) j)).card : ℝ) / (2 * (M : ℝ)) ^ t) atTop (𝓝 0) := by
  obtain ⟨b, hb, hh, hu, ht'⟩ := stripPower_witness hD ht
  have hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < t := by
    rw [show 1 - (1 / 2 + b) = 1 / 2 - b by ring, show 2 - (1 / 2 + b) = 3 / 2 - b by ring]
    exact ht'
  obtain ⟨A, hA⟩ := eventually_atTop.mp hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (jumpOutlier_power_zero hb hh hu hq) (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop A] with M hM
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro j hj
  obtain ⟨hm, k, hk⟩ := Finset.mem_filter.mp hj
  obtain ⟨hn, hr⟩ := hA j (hM.trans (Finset.mem_Icc.mp hm).1)
  exact Finset.mem_filter.mpr ⟨hm, Classical.byContradiction fun h =>
    hk (transport_below_rate h k hn hr)⟩

/-- The correction reflects the actual right edge u, not the worst-case 1/2. -/
def softEdge (u : ℝ) (j : ℕ) : ℝ :=
  max 0 (u - (((22467 / 1000 : ℝ) ^ 2 - u - u ^ 2) / (4 * (j : ℝ))))

theorem softEdge_le {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1 / 2) (j : ℕ) : softEdge u j ≤ u := by
  exact max_le hu (sub_le_self _ (div_nonneg (by nlinarith) (by positivity)))

theorem rate_lt_softEdge {j : ℕ} (hj : 4 ≤ j) {u : ℝ} (hD : maximalDisplacement ≤ u)
    {z : ℂ} (hz : z ∈ modes j) : rate j z < softEdge u j := by
  rcases lt_or_ge (rate j z) 0 with h | h
  · exact h.trans_le (le_max_left _ _)
  obtain ⟨hx, hi, _⟩ := mem_cutoff.mp hz
  have hp := h.trans_lt (rate_lt hj hz)
  have ht : 22467 / 1000 < z.im := by
    by_contra! ht
    have he := (simple_critical_through_22467_div_1000 ⟨z, hx⟩
      (by change |z.im| ≤ _; rwa [abs_of_pos hi])).2
    change z.re = 1 / 2 at he
    linarith
  have hu := (le_abs_self _).trans ((displacement_le_maximal hz).trans hD)
  have hs : z.re ^ 2 ≤ (u + 1 / 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hj' : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  rw [rate, sub_eq_add_neg u, ← neg_div]
  have hs' := mul_pos (sub_pos.mpr ht) (show 0 < z.im + 22467 / 1000 by linarith)
  exact add_lt_add_of_le_of_lt hu ((div_lt_div_iff_of_pos_right (by positivity :
    0 < 4 * (j : ℝ))).mpr (by nlinarith only [hs, hs']))

/-- Exact absorption above the edge on each fixed progression. -/
theorem softEdge_absorption {j : ℕ} (hj : 4 ≤ j) (k : ℕ) {u : ℝ}
    (hD : maximalDisplacement ≤ u) :
    ∀ᶠ r in atTop, ∀ d ≥ softEdge u j, softAt (testValuation j k) d r = 1 := by
  obtain ⟨hv, hs⟩ := testValuation_spec hj k
  have ht := rise_small_of_rates hv hs (show 0 ≤ softEdge u j from le_max_left _ _)
    (fun _ hz => rate_lt_softEdge hj hD hz)
  filter_upwards [ht.eventually_lt_const zero_lt_one] with r hr
  rw [Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _), one_mul] at hr
  intro d hd
  apply softAt_one
  exact hr.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd
    ((Nat.cast_nonneg _).trans (le_runCenter _))))

def softStripBias (d : ℝ) (j : ℕ) : Prop :=
  4 ≤ j ∧ ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop, ∃ a : ℕ,
    δ * N < |(∑ i ∈ Finset.range N, softSample j k a (fun _ => d) i) - (1 / 2) * N|

theorem softStripBias_edge {j : ℕ} (hj : 4 ≤ j) {d u : ℝ}
    (hD : maximalDisplacement ≤ u) (hd : softEdge u j ≤ d) : softStripBias d j := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (softEdge_absorption hj 0 hD)
  refine ⟨hj, 0, 1 / 4, by norm_num, Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  refine ⟨R, lt_of_lt_of_le ?_ (le_abs_self _)⟩
  have he (i : ℕ) : softSample j 0 R (fun _ => d) i = 1 := hR (R + i) (by omega) d hd
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  linarith

theorem softStripBias_outlier {j : ℕ} {d : ℝ} (hn : 0 ≤ d) (hr : d < slopeRate j)
    (hb : softStripBias d j) : jumpOutlier j := by
  obtain ⟨_, k, δ, hδ, hk⟩ := hb
  by_contra hx
  obtain ⟨N, ⟨a, ha⟩, hN⟩ := (hk.and_eventually (transport_below_rate hx k hn hr δ hδ)).exists
  have h := (hN a (fun _ => d) (fun _ => hn) (fun _ => le_rfl)).test
    (softSample_bounds _ _ _ _) (fun x => x) (fun _ _ => le_rfl)
  apply ha.not_ge
  simpa only [show (1 : ℝ) / 2 * 0 + (1 - 1 / 2) * 1 = 1 / 2 by norm_num] using h

theorem softStripBias_power {d : ℕ → ℝ} {t : ℝ} (hD : 0 < maximalDisplacement)
    (hd : ∀ᶠ j in atTop, 0 ≤ d j ∧ d j < slopeRate j)
    (ht : stripPower maximalDisplacement < t) :
    Summable (slopeWeight (fun j => softStripBias (d j) j) t) := by
  obtain ⟨_, hb, hh, hu, ht'⟩ := stripPower_witness hD ht
  exact slopeWeight_summable (hd.mono fun _ hj => softStripBias_outlier hj.1 hj.2)
    hb hh hu ht'

/-- The threshold may approach u from below by the verified height correction.
Every power between the critical exponent and one works. -/
theorem softStripBias_iff {d : ℕ → ℝ} {u t : ℝ} (hu : 0 ≤ u)
    (hd : Tendsto d atTop (𝓝 u)) (hl : ∀ᶠ j in atTop, softEdge u j ≤ d j)
    (ht : stripPower u ≤ t) (ht' : t ≤ 1) :
    (¬ Summable (slopeWeight (fun j => softStripBias (d j) j) t)) ↔
      maximalDisplacement ≤ u := by
  constructor
  · intro h
    by_contra! hx
    obtain ⟨b, hb, hb'⟩ := exists_between hx
    refine h (softStripBias_power (hu.trans_lt hx) ?_
      ((stripPower_strict hx displacement_at_most_half).trans_le ht))
    filter_upwards [hl, hd.eventually_lt_const hb, slopeRate_tendsto.eventually_const_lt hb']
      with j hj hj' hj''
    exact ⟨(le_max_left _ _).trans hj, hj'.trans hj''⟩
  · intro h hs
    have eq : slopeWeight (fun j => softStripBias (d j) j) t =ᶠ[atTop]
        (fun j : ℕ => (j : ℝ) ^ (-t)) := by
      filter_upwards [hl, eventually_ge_atTop (4 : ℕ)] with j hj hj'
      exact if_pos (softStripBias_edge hj' h hj)
    exact (Real.summable_nat_rpow.mp ((summable_congr_atTop eq).mp hs)).not_ge (by linarith)

theorem continuous_strip_criterion {d : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u) (hh : u < 1 / 2)
    (hd : Tendsto d atTop (𝓝 u)) (hl : ∀ᶠ j in atTop, u ≤ d j) :
    (¬ Summable (slopeWeight (fun j => softStripBias (d j) j) (stripPower u))) ↔
      maximalDisplacement ≤ u := by
  refine softStripBias_iff hu hd (hl.mono fun j hj => (softEdge_le hu hh.le j).trans hj)
    le_rfl ?_
  unfold stripPower
  rw [div_le_iff₀ (by linarith : 0 < 3 / 2 - u)]
  linarith

#print axioms outlier_power
#print axioms transport_compact
#print axioms transport_count
#print axioms transport_power
#print axioms softEdge_absorption
#print axioms softStripBias_iff
#print axioms continuous_strip_criterion

end RiemannResearch.Analysis.PrimeRuns
