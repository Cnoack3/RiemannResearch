/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunSoftTransport
import RiemannResearch.Analysis.RunSoftStrip
import RiemannResearch.Analysis.RunSoftAbsorption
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
# Positive runs and lagged products of continuous readings

This uses the finite - progression criterion in RunIncrementSpectrum.
The two - window result transfers an existing joint statistic and imposes
no restriction on the lag. It supplies no factorization hypothesis.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate
open RiemannResearch.Analysis.EndpointTransport

/-- Arbitrarily small positive floors, one for each tested progression.
A slope needs only its first j + 1 progressions. -/
def softRuns (j : ℕ) (d : ℝ) : Prop :=
  ∀ k ≤ j, ∃ α : ℝ, 0 < α ∧ LongRuns (fun r => α ≤ softAt (testValuation j k) d r)

theorem softRuns_sparse {j : ℕ} {d b : ℝ} (hb : d < b) (h : softRuns j d) :
    SparseRises j b := by
  intro k hk
  obtain ⟨α, hα, ha⟩ := h k hk
  let v := testValuation j k
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const (sub_pos.mpr hb))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (he.eventually_lt_const hα)
  apply longRuns_iff_sparse_intervals.mp
  intro L
  obtain ⟨a, ha', hh⟩ := ha.after R L
  refine ⟨a, ?_⟩
  intro r hr hr' hx
  have h₁ := hR r (ha'.trans hr)
  change Real.exp (-(runCenter (runIndex v r) * (b - d))) < α at h₁
  have h₂ := softAt_upper v r d b
  rw [jumpFlag, if_pos hx, sub_self, zero_add] at h₂
  exact h₁.not_ge ((hh r hr hr').trans h₂)

theorem softRuns_iff_strip {u : ℝ} (hu : 0 ≤ u) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 u))
    (hl : ∀ᶠ j in atTop, softEdge u j ≤ d j) :
    (∃ᶠ j in atTop, softRuns j (d j)) ↔ maximalDisplacement ≤ u := by
  constructor
  · intro h
    let b := fun j : ℕ => max u (d j) + 1 / (j : ℝ)
    have ht : Tendsto b atTop (𝓝 u) := by
      have hw := ((tendsto_const_nhds (x := u)).max hd).add
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [max_self, add_zero] using hw
    have hb : ∀ᶠ j in atTop, u ≤ b j := Eventually.of_forall fun j =>
      (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
    apply (sparse_rises_iff_strip hu ht hb).mp
    apply (h.and_eventually (eventually_gt_atTop (0 : ℕ))).mono
    rintro j ⟨hj, hj'⟩
    exact softRuns_sparse ((le_max_right u (d j)).trans_lt
      (lt_add_of_pos_right _ (by positivity))) hj
  · intro h
    apply Eventually.frequently
    filter_upwards [hl, eventually_ge_atTop (4 : ℕ)] with j hj hj'
    intro k _
    obtain ⟨R, hR⟩ := eventually_atTop.mp (softEdge_absorption hj' k h)
    exact ⟨1, zero_lt_one, fun _ => ⟨R, fun n hn _ => (hR n hn _ hj).ge⟩⟩

theorem softAt_RH_iff :
    (∃ M : ℕ, ∀ v r : ℕ, M ≤ runIndex v r → ∀ d : ℝ, 0 ≤ d → softAt v d r = 1) ↔
      RiemannHypothesis := by
  constructor
  · rintro ⟨M, hM⟩
    have h := softRuns_iff_strip (u := 0) le_rfl (d := fun _ => 0)
      tendsto_const_nhds (Eventually.of_forall fun j => softEdge_le le_rfl (by norm_num) j)
    refine maximalDisplacement_eq_zero_iff_RH.mp (le_antisymm (h.mp ?_) maximalDisplacement_nonneg)
    apply Eventually.frequently
    filter_upwards with j
    intro k _
    refine ⟨1, zero_lt_one, fun _ => ⟨M, ?_⟩⟩
    intro r hr _
    exact (hM (testValuation j k) r ((by omega : M ≤ 2 * r + 1).trans (runIndex_lower _ _))
      0 le_rfl).ge
  · intro hr
    exact ⟨absorptionIndex, fun _ _ hm _ hd => softAt_absorbed hr
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm)) hd⟩

def hardSample (j k a i : ℕ) : ℝ := 1 - jumpFlag (testValuation j k) 0 (a + i)

theorem hardSample_bounds (j k a i : ℕ) :
    0 ≤ hardSample j k a i ∧ hardSample j k a i ≤ 1 := by
  unfold hardSample jumpFlag
  split <;> norm_num

theorem sample_distance {j : ℕ} (hj : ¬ jumpOutlier j) (k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hr : u < slopeRate j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, ∀ d : ℕ → ℝ, (∀ i, d i ∈ Set.Icc 0 u) →
      (∑ i ∈ Finset.range N, |softSample j k a d i - hardSample j k a i|) ≤ ε * N := by
  have h₀ : JumpFrequency j k 0 (1 / 2) :=
    Classical.byContradiction fun h => hj ⟨k, 0, le_rfl, hu.trans_lt hr, h⟩
  have hp : 0 < ε / 2 := by positivity
  filter_upwards [h₀ _ hp, transport_below_rate hj k hu hr _ hp] with N hn hn'
  intro a d hd
  have hl := fun i => (hd i).1
  have h := (hn' a d hl (fun i => (hd i).2)).test (softSample_bounds _ _ _ _)
    (fun x => x) (fun _ _ => le_rfl)
  unfold hardSample
  rw [softSample_exact _ _ _ _ hl]
  linarith only [(abs_le.mp h).2, (abs_le.mp (hn a)).2]

/-- The two starts are independent parameters, so their difference may depend on N.
The joint test can be chosen after both windows have been observed. -/
theorem joint_soft_transfer {j : ℕ} (hj : ¬ jumpOutlier j) (k m : ℕ) {u : ℝ}
    (hu : 0 ≤ u) (hr : u < slopeRate j) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a b : ℕ, ∀ d e : ℕ → ℝ,
      (∀ i, d i ∈ Set.Icc 0 u) → (∀ i, e i ∈ Set.Icc 0 u) →
      ∀ F : ℝ → ℝ → ℝ, (∀ x y z w : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
        z ∈ Set.Icc (0 : ℝ) 1 → w ∈ Set.Icc (0 : ℝ) 1 →
        |F x y - F z w| ≤ |x - z|+|y - w|) →
      |(∑ i ∈ Finset.range N, F (softSample j k a d i) (softSample j m b e i)) -
        ∑ i ∈ Finset.range N, F (hardSample j k a i) (hardSample j m b i)| ≤ ε * N := by
  have hp : 0 < ε / 2 := by positivity
  filter_upwards [sample_distance hj k hu hr hp, sample_distance hj m hu hr hp] with N h₁ h₂
  intro a b d e hd he' F hf
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.range N) (fun i _ => hf _ _ _ _
    (softSample_bounds j k a d i) (softSample_bounds j m b e i)
    (hardSample_bounds j k a i) (hardSample_bounds j m b i))).trans ?_
  rw [Finset.sum_add_distrib]
  linarith only [h₁ a d hd, h₂ b e he']

theorem product_lag_test (x y z w : ℝ) (_hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) (_hw : w ∈ Set.Icc (0 : ℝ) 1) :
    |x * y - z * w| ≤ |x - z|+|y - w| := by
  rw [show x * y - z * w = (x - z) * y + z * (y - w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hy.1, abs_of_nonneg hz.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hy.2)
    (mul_le_of_le_one_left (abs_nonneg _) hz.2)

#print axioms softRuns_iff_strip
#print axioms softAt_RH_iff
#print axioms joint_soft_transfer

end RiemannResearch.Analysis.PrimeRuns
