/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.RunClippedSource
import RiemannResearch.Analysis.RunEdgeLeaderBand
import RiemannResearch.Analysis.RunForcedRise
import RiemannResearch.Analysis.RunProgressions
import RiemannResearch.Analysis.RunSmallValues
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.RunTrough
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Total frequency of unit jumps over many valuations

An allowance bounds the jump fraction on arbitrarily late long blocks.
Each valuation can choose its own endpoints. A positive displacement
forces polynomial growth of the total allowance throughout quadratic
bands, even if the valuations are chosen after the slope.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

def RiseAllowance (v : ℕ) (x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ A K : ℕ, ∃ a N : ℕ, A ≤ a ∧ K ≤ N ∧ 0 < N ∧
    2 * (∑ r ∈ Finset.range N, unitRiseCost (runIndex v (a+r))) ≤ x * N

def AggregateRise (M : ℕ) (L : ℝ) : Prop :=
  ∃ j ∈ Finset.Icc M (M^2), ∃ (V : Finset ℕ) (D : ℕ → ℝ),
    M ≤ V.card ∧ (∀ v ∈ V, 0 < v ∧ 4 + (v + 1).factorization 2 = j ∧ RiseAllowance v (D v)) ∧
    ∑ v ∈ V, D v ≤ L

/-- Charge the exceptional valuations once and all others by their allowances. -/
theorem rise_allowance_charge {j q : ℕ} (hj : 4 ≤ j) (hd : 0 < slopeRate j)
    (hq : 10 * (leaders j (slopeRate j)).card ≤ q)
    {V : Finset ℕ} {D : ℕ → ℝ}
    (hv : ∀ v ∈ V, 0 < v ∧ 4 + (v + 1).factorization 2 = j ∧ RiseAllowance v (D v)) :
    (V.card : ℝ) ≤ (q:ℝ) * (1 + ∑ v ∈ V, D v) := by
  have hf : ∀ n, 0 ≤ unitRiseCost n := by
    intro n
    unfold unitRiseCost
    split <;> norm_num
  obtain ⟨B,hB,hg⟩ := source_mass_of_leader_count hj hd hq hf (by
    filter_upwards [forcedRise_of_low (e := 1) (D := 2) (by decide) (by decide) 0] with n h hn
    have h' := h (by simpa only [mul_zero, Real.exp_zero] using hn)
    have hh := h'.2 1 (by decide)
    rw [mul_zero, Real.exp_zero] at hh
    rw [unitRiseCost, if_pos hh])
  have hi : (∑ _v ∈ V, (1:ℝ)) ≤
      ∑ v ∈ V, ((if v ∈ B then (1:ℝ) else 0) + (q:ℝ) * D v) := by
    apply Finset.sum_le_sum
    intro v hmem
    obtain ⟨_,hs,hx,hw⟩ := hv v hmem
    by_cases hb : v ∈ B
    · rw [if_pos hb]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hx)
    rw [if_neg hb, zero_add]
    obtain ⟨A,K,hAK⟩ := hg v hb hs
    obtain ⟨a,N,ha,hn,hpos,hcost⟩ := hw A K
    have hm := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) q)
    have hp : (0:ℝ) < N := by exact_mod_cast hpos
    apply le_of_mul_le_mul_right _ hp
    linarith only [hAK a N ha hn,hm,hp]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hi
  have hsub : V.filter (fun v => v ∈ B) ⊆ B := fun _ h => (Finset.mem_filter.mp h).2
  have hc : ((V.filter (fun v => v ∈ B)).card : ℝ) ≤ q :=
    Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by omega))
  linarith only [hc,hi]

/-- A power upper estimate at arbitrarily large band parameters excludes
every displacement strictly above b when the density exponent is below 1-δ. -/
theorem aggregateRise_strip {b δ : ℝ} (hb : 0 ≤ b) (hu : b < 1 / 2) (hp : 0 ≤ δ)
    (he : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < 1 - δ)
    (h : ∃ᶠ M : ℕ in atTop, AggregateRise M ((2 * (M : ℝ)) ^ δ)) :
    maximalDisplacement ≤ b := by
  classical
  by_contra! hd
  obtain ⟨A,hA⟩ := eventually_atTop.mp
    (slopeRate_tendsto.eventually_const_lt (hb.trans_lt hd))
  have ht := edgeLeaderBand_power_zero hb hd hu he
  obtain ⟨M,⟨j,hj,V,D,hm,hv,hL⟩,ha,h4,hc⟩ := (h.and_eventually
    ((eventually_ge_atTop A).and ((eventually_ge_atTop 4).and
      (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/40))))).exists
  have hl := (Finset.mem_Icc.mp hj).1
  have hi : leaders j (slopeRate j) ⊆ edgeLeaderBand M := by
    unfold edgeLeaderBand
    exact fun _ hz => Finset.mem_biUnion.mpr ⟨j,hj,hz⟩
  have hcharge := rise_allowance_charge (h4.trans hl) (hA j (ha.trans hl))
    (Nat.mul_le_mul_left 10 (Finset.card_le_card hi)) hv
  push_cast at hcharge
  have hM : (4:ℝ) ≤ M := by exact_mod_cast h4
  have hpos : 0 < 2 * (M : ℝ) := by linarith
  have hpow := Real.one_le_rpow (show (1:ℝ) ≤ 2*M by linarith) hp
  have hsmall := (div_lt_iff₀ (Real.rpow_pos_of_pos hpos (1-δ))).mp hc
  have hmul := mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hpos δ)
  rw [mul_assoc, ← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one] at hmul
  have hbound := mul_le_mul_of_nonneg_left
    (show 1 + ∑ v ∈ V, D v ≤ 2 * (2 * (M : ℝ)) ^ δ by linarith only [hL,hpow])
    (show 0 ≤ 10 * ((edgeLeaderBand M).card : ℝ) by positivity)
  have hcard : (M : ℝ) ≤ V.card := Nat.cast_le.mpr hm
  linarith only [hcharge,hcard,hbound,hmul]

theorem aggregateRise_iff_RH :
    (∀ δ : ℝ, 0 < δ → ∃ᶠ M : ℕ in atTop, AggregateRise M ((2 * (M : ℝ)) ^ δ)) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply maximalDisplacement_eq_zero_iff_RH.mp
    refine le_antisymm (le_of_not_gt fun hd => ?_) maximalDisplacement_nonneg
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hd (by norm_num : (0:ℝ) < 1 / 2))
    obtain ⟨hd',hu⟩ := lt_min_iff.mp hb'
    have hq : 3 * (1 - (1 / 2 + b)) / (2 - (1 / 2 + b)) < 1 := by
      rw [div_lt_iff₀ (by linarith : 0 < 2 - (1 / 2 + b))]
      linarith
    obtain ⟨s,hs,hs'⟩ := exists_between hq
    have hp := sub_pos.mpr hs'
    exact hd'.not_ge (aggregateRise_strip hb.le hu hp.le (by linarith only [hs]) (h _ hp))
  intro hr δ hδ
  have hq : ∀ᶠ j : ℕ in atTop, 10 * (leaders j (slopeRate j)).card ≤ 10*j := by
    filter_upwards [eventually_ge_atTop (11:ℕ)] with j hj
    have := leading_card_tenth hj (slopeRate_nonneg j)
    omega
  have hf := (unitRiseCost_budget_iff_RH (fun j => 10*j) hq).mpr hr
  apply Frequently.mono (hf.and_eventually (eventually_ge_atTop 1))
  rintro M ⟨⟨V,hV,hv⟩,hM⟩
  have hn : 0 < (Finset.powersetCard M V).card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos (by omega)
  obtain ⟨W,hW⟩ := Finset.card_pos.mp hn
  obtain ⟨hw,hwc⟩ := Finset.mem_powersetCard.mp hW
  have hp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨M,Finset.mem_Icc.mpr ⟨le_rfl,by nlinarith⟩,W,fun _ => 1/(M : ℝ),hwc.ge,?_,?_⟩
  · intro v hmem
    obtain ⟨hpos,hs,hr'⟩ := hv v (hw hmem)
    refine ⟨hpos,hs,by positivity,?_⟩
    intro A K
    obtain ⟨a,N,ha,hn,hl⟩ := hr' A (K+1)
    refine ⟨a,N,ha,by omega,by omega,?_⟩
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hp]
    push_cast at hl
    linarith only [hl, Nat.cast_nonneg (α := ℝ) N]
  · rw [Finset.sum_const, hwc, nsmul_eq_mul, one_div, mul_inv_cancel₀ hp.ne']
    exact Real.one_le_rpow (by linarith) hδ.le

#print axioms rise_allowance_charge
#print axioms aggregateRise_strip
#print axioms aggregateRise_iff_RH

end RiemannResearch.Analysis.PrimeRuns
