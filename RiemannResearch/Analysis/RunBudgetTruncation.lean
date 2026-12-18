/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunWeightedHalf
import RiemannResearch.Analysis.RunWindowPairs
import RiemannResearch.Analysis.RunBanachDensity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Quantitative truncation of the interval envelope

Lengths in [H,2H) suffice for replacing longer intervals without increasing
the minimum average. Interpolating with the cheaper component then absorbs
the extra cost. For a requested error δ in (0,1] it suffices to take
H ≥ 1/(εδ) and check lengths 1 through 2H-1. This bounds the error for
the finite budget ε. The search for starts remains unrestricted.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns

namespace JumpWindow

variable {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)

include hg in
theorem shorten {H : ℕ} (hh : 0 < H) (n : ℕ) (hn : H ≤ n) :
    ∃ i : ℕ, H ≤ i ∧ i < 2*H ∧ minFreq g i ≤ minFreq g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2*H
    · exact ⟨n,hn,h,le_rfl⟩
    let m := n - H
    have hm : H ≤ m := by unfold m; omega
    have he : H + m = n := by omega
    by_cases h' : minFreq g H ≤ minFreq g n
    · exact ⟨H,le_rfl,by omega,h'⟩
    obtain ⟨i,hi,hi',hc⟩ := ih m (by omega) hm
    refine ⟨i,hi,hi',hc.trans ?_⟩
    have hpos : 0 < (m:ℝ) := by exact_mod_cast hh.trans_le hm
    have hp : 0 < (n:ℝ) := by exact_mod_cast hh.trans_le hn
    have he' : (H:ℝ) + m = n := by exact_mod_cast he
    have h1 := (lt_div_iff₀ (by positivity : 0 < (H:ℝ))).mp (lt_of_not_ge h')
    have h2 : minFreq g n * n = blockMin g n := div_mul_cancel₀ _ hp.ne'
    have h3 := blockMin_superadd hg H m
    rw [he] at h3
    apply (div_le_iff₀ hpos).mpr
    linarith only [h1,h2,h3,congrArg (fun x : ℝ => minFreq g n * x) he']

def pairFloor (g : ℕ → ℝ) (H : ℕ) (ε b : ℝ) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → n < 2*H → m < 2*H →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * (1 / (n : ℝ)) + (1-t) * (1 / (m : ℝ)) ≤ ε →
      b ≤ t * minFreq g n + (1-t) * minFreq g m

include hg in
private theorem truncate_right {H : ℕ} (hh : 0 < H) {ε b : ℝ} (hε : 1 / (H : ℝ) ≤ ε)
    (hb : pairFloor g H ε b) {n m : ℕ} (hn : 0 < n) (hm : H ≤ m)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (h : t * (1 / (n : ℝ)) ≤ ε) :
    b - (1 / (H : ℝ)) / ε ≤ t * minFreq g n + (1-t) * minFreq g m := by
  have hp : 0 < ε := lt_of_lt_of_le (by positivity) hε
  let ρ := (1 / (H : ℝ)) / ε
  have hr : 0 ≤ ρ := by unfold ρ; positivity
  have hr' : ρ ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hε)
  have he : ρ * ε = 1 / (H : ℝ) := div_mul_cancel₀ _ hp.ne'
  have hcost (i : ℕ) (hi : H ≤ i) : 1 / (i : ℝ) ≤ 1 / (H : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hi)
  obtain ⟨i,hi,hi',hni,hci⟩ : ∃ i : ℕ, 0 < i ∧ i < 2*H ∧ minFreq g i ≤ minFreq g n ∧
      t * (1 / (i : ℝ)) ≤ ε := by
    by_cases hs : n < 2*H
    · exact ⟨n,hn,hs,le_rfl,h⟩
    obtain ⟨i,hi,hi',hni⟩ := shorten hg hh n (by omega)
    exact ⟨i,by omega,hi',hni,(mul_le_of_le_one_left (by positivity) hu).trans
      ((hcost i hi).trans hε)⟩
  obtain ⟨j,hj,hj',hmj⟩ := shorten hg hh m hm
  have htn : 0 ≤ (1-ρ)*t := mul_nonneg (by linarith) ht
  have htu : (1-ρ)*t ≤ 1 := (mul_le_of_le_one_left ht (by linarith)).trans hu
  have hle : (1-ρ)*t * (1 / (i : ℝ)) + (1-(1-ρ)*t) * (1 / (j : ℝ)) ≤ ε := by
    rw [mul_assoc]
    have ha := mul_le_mul_of_nonneg_left hci (sub_nonneg.mpr hr')
    have hc := (mul_le_of_le_one_left (by positivity : 0 ≤ 1 / (j : ℝ))
      (show 1-(1-ρ)*t ≤ 1 by linarith)).trans (hcost j hj)
    linarith only [ha,hc,he]
  have hb' := (hb i j hi (by omega) hi' hj' _ htn htu hle).trans
    (add_le_add (mul_le_mul_of_nonneg_left hni htn)
      (mul_le_mul_of_nonneg_left hmj (sub_nonneg.mpr htu)))
  have htr : ρ*t ≤ ρ := mul_le_of_le_one_right hr hu
  have herr := (mul_le_of_le_one_right (mul_nonneg hr ht)
    (show minFreq g m - minFreq g n ≤ 1 by
      linarith only [minFreq_le_one hg m,minFreq_nonneg hg n])).trans htr
  change b - ρ ≤ _
  linarith only [hb',herr]

include hg in
/-- Test just the length pairs below 2H. Every certified lower bound
loses at most 1/(H ε) when the length restriction is removed. -/
theorem budget_truncation {H : ℕ} (hh : 0 < H) {ε b : ℝ} (hε : 1 / (H : ℝ) ≤ ε)
    (hb : pairFloor g H ε b) : b - (1 / (H : ℝ)) / ε ≤ budgetMin g ε := by
  have hp : 0 < ε := lt_of_lt_of_le (by positivity) hε
  apply (le_budget_iff_two hg hp _).mpr
  intro n m hn hm t ht hu h
  by_cases hmr : H ≤ m
  · exact truncate_right hg hh hε hb hn hmr ht hu
      ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (by positivity))).trans h)
  by_cases hnr : H ≤ n
  · have hr := truncate_right hg hh hε hb hm hnr (sub_nonneg.mpr hu)
      (show 1-t ≤ 1 by linarith) ((le_add_of_nonneg_left (mul_nonneg ht (by positivity))).trans h)
    rw [sub_sub_cancel,add_comm] at hr
    exact hr
  exact (sub_le_self _ (by positivity)).trans (hb n m hn hm (by omega) (by omega) t ht hu h)

end JumpWindow

#print axioms JumpWindow.shorten
#print axioms JumpWindow.budget_truncation

end RiemannResearch.Analysis.PrimeRuns
