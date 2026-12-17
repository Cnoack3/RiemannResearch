/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunGapMass
import RiemannResearch.Analysis.RunPairMass
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunTrough
import RiemannResearch.Analysis.RunBlocks
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.ReflectedPassageGrowth
import Mathlib.Tactic.NormNum
import RiemannResearch.Analysis.RunTwoPositions
import RiemannResearch.Analysis.RunRiseExcess
import RiemannResearch.Analysis.RunSquareWindows
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.ActualZeroTailReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Fewer than one fifth large outgoing jumps

Use two independent progressions at each successful slope. If its first
leader persists to any later slope, it is unique here. Only the doubled
frequency can then exclude a valuation from the trough estimate.
-/

noncomputable section
open Filter Zeta23
open scoped Topology Classical
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate

/-- Half a unit for each strict exceedance. -/
def fifthCost (v : ℕ) (b : ℝ) (r : ℕ) : ℝ :=
  if Real.exp (runCenter (runIndex v r) * b) < riseAt v r then 1/2 else 0

def fifthBlocks (j : ℕ) (b : ℝ) (v : ℕ) : Prop :=
  0 < v ∧ 4 + (v + 1).factorization 2 = j ∧
    ∀ A K : ℕ, ∃ a N : ℕ, A ≤ a ∧ K ≤ N ∧
      (10:ℝ) * (∑ k ∈ Finset.range N, fifthCost v b (a+k)) < N

def fifthPass (d : ℕ → ℝ) (j : ℕ) : Prop :=
  ∃ v w : ℕ, v ≠ w ∧ fifthBlocks j (d j) v ∧ fifthBlocks j (d j) w

theorem fifthPass_exception {d : ℕ → ℝ} {j : ℕ} (hj : 4 ≤ j) (hb : 0 ≤ d j)
    (hp : d j < slopeRate j) (hw : fifthPass d j) : leaderException j := by
  refine ⟨hb.trans_lt hp, ?_⟩
  intro i hi z hz hz'
  exfalso
  obtain ⟨u,hu⟩ := slopeRate_attained (hb.trans_lt hp)
  obtain ⟨hu,heu⟩ := Finset.mem_filter.mp hu
  have hrate := hp.trans_le (heu.symm.le.trans (hz.2.1 u hu))
  have hsingle : leaders j (rate j z) = {z} := by
    ext w
    rw [leaders,Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => first_unique (by omega) hi hz hz' h.1 h.2, by
      rintro rfl
      exact ⟨hz.1,rfl⟩⟩
  have hne : (leaders j (rate j z)).Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz.1,rfl⟩⟩
  obtain ⟨B,hB,hg⟩ := leading_trough_mass_sharp (q := 10) (d := rate j z) hj
    (by rw [hsingle]; simp) hne
  have hmem (v : ℕ) (hv' : fifthBlocks j (d j) v) : v ∈ B := by
    by_contra hn
    obtain ⟨hv,hs,ht⟩ := hv'
    have hf : ∀ r, 0 ≤ fifthCost v (d j) r := by
      intro r
      unfold fifthCost
      split <;> norm_num
    have hpay : ∀ᶠ r : ℕ in atTop,
        leadingWave j (rate j z) (runCenter (runIndex v r)) < -(1/20:ℝ) →
          1/2 ≤ fifthCost v (d j) r := by
      have hl := rise_leaders hv hs (hb.trans hrate.le) hz.2.1
      have ht' := (runCenter_tendsto.comp (runIndex_tendsto v)).atTop_mul_const (sub_pos.mpr hrate)
      have he' := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht'
      filter_upwards [hl.eventually_const_lt (by norm_num : -(1/100:ℝ) < 0),
        he'.eventually_lt_const (by norm_num : (0:ℝ) < 1/100)] with r h₁ h₂ h₃
      let t := runCenter (runIndex v r)
      have hsmall : Real.exp (-(t * rate j z)) * Real.exp (t * d j) < 1/100 := by
        rw [← Real.exp_add,show -(t*rate j z)+t*d j = -(t*(rate j z-d j)) by ring]
        exact h₂
      change -(1/100:ℝ) < Real.exp (-(t * rate j z)) * riseAt v r +
        leadingWave j (rate j z) t at h₁
      change leadingWave j (rate j z) t < -(1/20:ℝ) at h₃
      have hjump : Real.exp (t * d j) < riseAt v r := by
        apply lt_of_mul_lt_mul_left _ (Real.exp_pos (-(t*rate j z))).le
        linarith only [h₁,hsmall,h₃]
      change Real.exp (runCenter (runIndex v r) * d j) < riseAt v r at hjump
      rw [fifthCost,if_pos hjump]
    obtain ⟨A,K,hAK⟩ := hg v hn _ hf hpay
    obtain ⟨a,N,ha,hN,hlt⟩ := ht A K
    have hge := hAK a N ha hN
    push_cast at hge
    exact hlt.not_ge hge
  obtain ⟨v,w,hvw,hv,hw⟩ := hw
  have hs : ({v,w} : Finset ℕ) ⊆ B := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hmem _ hv
    · exact hmem _ hw
  have hc := Finset.card_le_card hs
  rw [Finset.card_pair hvw] at hc
  omega

private theorem slopeMass_bound_of_eventually_leaderException {P : ℕ → Prop} {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1/2)
    (hd : u < maximalDisplacement) (h : ∀ᶠ j in atTop, P j → leaderException j) :
    ∃ C : ℝ, ∀ J, slopeMass P (3*(1/2-u)/(3/2-u)/2) J ≤ C := by
  have hden : 0 < 3/2-u := by linarith
  have hp : 0 < 3*(1/2-u)/(3/2-u)/2 := by
    have := sub_pos.mpr hu
    positivity
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd hu)
  obtain ⟨hd',hu'⟩ := lt_min_iff.mp hb'
  have hq : 3 * (1 - (1/2 + b)) / (2 - (1/2 + b)) < 3*(1/2-u)/(3/2-u) := by
    rw [div_lt_div_iff₀ (by linarith : 0 < 2 - (1/2 + b)) hden]
    linarith only [hb]
  obtain ⟨s,hs,hs'⟩ := exists_between hq
  refine slopeMass_bound_of_band (Q := leaderException) (s := s) hp (by linarith only [hs']) h ?_
  filter_upwards [(leaderExceptionBand_power_zero (h₀.trans hb.le) hd' hu' hs).eventually_le_const
    zero_lt_one, eventually_gt_atTop (0 : ℕ)] with M hm hm'
  exact (div_le_one (by positivity : (0:ℝ) < (2*(M:ℝ))^s)).mp hm

theorem fifthMass_iff_strip {u : ℝ} (h₀ : 0 ≤ u) (hu : u < 1/2)
    {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 u))
    (hl : ∀ᶠ j : ℕ in atTop, max 0 (u - (1012174/10000) / (j:ℝ)) ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (fifthPass d) (3*(1/2-u)/(3/2-u)/2) J) ↔
      maximalDisplacement ≤ u := by
  constructor
  · intro hm
    by_contra! hd
    obtain ⟨b,hb,hb'⟩ := exists_between hd
    have h : ∀ᶠ j in atTop, fifthPass d j → leaderException j := by
      filter_upwards [hl,ht.eventually_lt_const hb,slopeRate_tendsto.eventually_const_lt hb',
        eventually_ge_atTop (4:ℕ)] with j hj hu' hv h4
      exact fifthPass_exception h4 ((le_max_left _ _).trans hj) (hu'.trans hv)
    obtain ⟨C,hC⟩ := slopeMass_bound_of_eventually_leaderException h₀ hu hd h
    obtain ⟨J,hJ⟩ := hm C
    exact hJ.not_ge (hC J)
  · intro hd
    have hden : 0 < 3/2-u := by linarith
    have hp : 0 < 3*(1/2-u)/(3/2-u) :=
      div_pos (mul_pos (by norm_num) (sub_pos.mpr hu)) hden
    have hq : 3*(1/2-u)/(3/2-u) ≤ 1 := by
      rw [div_le_iff₀ hden]
      linarith
    refine slopeMass_unbounded_of_eventually (by positivity) (by linarith) ?_
    filter_upwards [hl,eventually_ge_atTop (4:ℕ)] with j hj hj'
    have hg (k : ℕ) : fifthBlocks j (d j) (testValuation j k) := by
      let v := testValuation j k
      obtain ⟨hv,hs⟩ := testValuation_spec hj' k
      refine ⟨hv,hs,?_⟩
      have hm : ∀ z ∈ modes j, rate j z < d j := by
        intro z hz
        exact (rate_lt_clipped hj' hz).trans_le
          ((max_le_max le_rfl (by linarith only [hd])).trans hj)
      obtain ⟨R,hR⟩ := eventually_atTop.mp
        ((rise_small_of_rates hv hs ((le_max_left _ _).trans hj) hm).eventually_lt_const zero_lt_one)
      intro A K
      refine ⟨A+R,K+1,by omega,by omega,?_⟩
      have he : (∑ i ∈ Finset.range (K+1), fifthCost v (d j) (A+R+i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hh := hR (A+R+i) (by omega)
        rw [Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _),one_mul] at hh
        rw [fifthCost, if_neg (not_lt.mpr hh.le)]
      rw [he,mul_zero]
      positivity
    exact ⟨_,_, (testValuation_strictMono j (show 0 < 1 by decide)).ne, hg 0,hg 1⟩

theorem fifthMass_iff_RH {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 0))
    (hl : ∀ᶠ j in atTop, 0 ≤ d j) :
    (∀ C : ℝ, ∃ J, C < slopeMass (fifthPass d) (1/2) J) ↔ RiemannHypothesis := by
  have h := fifthMass_iff_strip le_rfl (by norm_num) ht (by
    filter_upwards [hl] with j hj
    refine max_le hj ?_
    have : 0 ≤ (1012174/10000) / (j:ℝ) := by positivity
    linarith)
  have he : maximalDisplacement ≤ 0 ↔ RiemannHypothesis :=
    ⟨fun h' => maximalDisplacement_eq_zero_iff_RH.mp (le_antisymm h' maximalDisplacement_nonneg),
      fun h' => (maximalDisplacement_eq_zero_iff_RH.mpr h').le⟩
  norm_num at h
  exact h.trans he

theorem unit_fifth_iff_RH :
    (∀ C : ℝ, ∃ J, C < slopeMass (fifthPass (fun _ => 0)) (1/2) J) ↔ RiemannHypothesis :=
  fifthMass_iff_RH tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)

#print axioms fifthPass_exception
#print axioms fifthMass_iff_strip
#print axioms fifthMass_iff_RH
#print axioms unit_fifth_iff_RH

end RiemannResearch.Analysis.PrimeRuns
