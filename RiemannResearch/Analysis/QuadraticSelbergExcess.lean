/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-!
# The exact threshold and a one-sided average test

The cap can be replaced by small positive parts on arbitrarily late
prefixes. Failure on all late dilation rows forces positive mean cost
through a finite counting argument.
-/

noncomputable section
open Filter Zeta23
open LiCriterion (NontrivialZero)
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

def totalCharge : ℝ := ∑' ρ : NontrivialZero, charge ρ

theorem threshold (he : Expansion) (B : ℝ) :
    DilationCap residual B ↔ totalCharge ≤ B := by
  have h := cap_transfer (B := B) charge_nonneg summable_charge.hasSum he
  exact ⟨h.1, fun hb => (h.2 hb).dilation⟩

def positiveCost (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, max (a j) 0

/-- One-sided saving on arbitrarily late prefixes, without prescribing
the dilation rows or the size of the needed sample. -/
def SmallMean (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, positiveCost a n ≤ ε * n

private theorem mass_mul_le (a : ℕ → ℝ) {r n M : ℕ} (hr : 0 < r) (hn : n * r ≤ M) :
    ∑ k ∈ Finset.range n, max (a (k * r)) 0 ≤ positiveCost a M := by
  classical
  have h : (Finset.range n).image (fun k => k * r) ⊆ Finset.range M := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr ((Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hk) hr).trans_le hn)
  have hi : Set.InjOn (fun k : ℕ => k * r) (Finset.range n) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hr he
  unfold positiveCost
  exact (Finset.sum_image hi).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => le_max_right _ _)

theorem smallMean_cap {a : ℕ → ℝ} (ha : SmallMean a) : DilationCap a 0 := by
  classical
  intro ε hε H N
  by_cases hH : H = 0
  · exact ⟨N + 1, by omega, fun r hr hrH => by omega⟩
  have hH' : 0 < H := Nat.pos_of_ne_zero hH
  have hHR : 0 < (H : ℝ) := by positivity
  by_contra! hc
  let δ := ε / (4 * (H : ℝ) ^ 2)
  obtain ⟨M, hm, hbig⟩ := ((ha δ (by unfold δ; positivity)).and_eventually
    (eventually_ge_atTop ((2 * (N + 2)) * H))).exists
  let n := M / H
  have hn : 2 * (N + 2) ≤ n := (Nat.le_div_iff_mul_le hH').mpr hbig
  have hM : M ≤ (n + 1) * H := (Nat.div_lt_iff_lt_mul hH').mp (Nat.lt_succ_self n) |>.le
  have hrow (k : ℕ) (hk : k ∈ Finset.Ico (N + 1) n) :
      ε ≤ ∑ r ∈ Finset.Icc 1 H, max (a (k * r)) 0 := by
    obtain ⟨r, hr, hrH, hv⟩ := hc k (Finset.mem_Ico.mp hk).1
    rw [zero_add] at hv
    exact (hv.le.trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun r => max (a (k * r)) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_Icc.mpr ⟨hr, hrH⟩))
  have hcost := Finset.sum_le_sum hrow
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Finset.sum_comm] at hcost
  have hu : (↑(n - (N + 1)) : ℝ) * ε ≤ (H : ℝ) * positiveCost a M := by
    apply hcost.trans
    suffices h : (∑ r ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Ico (N + 1) n, max (a (k * r)) 0) ≤
        ∑ _r ∈ Finset.Icc 1 H, positiveCost a M by simpa using h
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' := Finset.mem_Icc.mp hr
    apply le_trans _ (mass_mul_le a hr'.1 ((Nat.mul_le_mul_left n hr'.2).trans
      (Nat.div_mul_le_self M H)))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      (fun _ _ _ => le_max_right _ _)
  have hml : (M : ℝ) ≤ ((n : ℝ) + 1) * H := by exact_mod_cast hM
  have hnl : (n : ℝ) + 1 < 4 * (↑(n - (N + 1)) : ℝ) := by
    exact_mod_cast (show n + 1 < 4 * (n - (N + 1)) by omega)
  have hc' := hu.trans (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left hml (by unfold δ; positivity))) hHR.le)
  dsimp [δ] at hc'
  field_simp at hc'
  nlinarith

theorem upper_smallMean {a : ℕ → ℝ} (ha : Upper a 0) : SmallMean a := by
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.mp (ha (ε / 2) (half_pos hε))
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop m, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (positiveCost a m / (ε / 2)))] with n hn hcost
  have hb := (div_le_iff₀ (half_pos hε)).mp hcost
  have hu : ∑ j ∈ Finset.Ico m n, max (a j) 0 ≤ (n : ℝ) * (ε / 2) := by
    calc
      _ ≤ ∑ _j ∈ Finset.Ico m n, ε / 2 := by
        refine Finset.sum_le_sum fun j hj => max_le ?_ (half_pos hε).le
        simpa only [zero_add] using hm j (Finset.mem_Ico.mp hj).1
      _ = (↑(n - m) : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n m) (half_pos hε).le
  unfold positiveCost at *
  rw [← Finset.sum_range_add_sum_Ico _ hn]
  linarith

theorem smallMean_iff_simple (he : Expansion) :
    SmallMean residual ↔ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← cap_iff_simple he]
  exact ⟨smallMean_cap, fun h => upper_smallMean
    ((cap_transfer (B := 0) charge_nonneg summable_charge.hasSum he).2
      ((threshold he 0).mp h))⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.smallMean_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallMean_cap

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.smallMean_iff_simple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallMean_iff_simple

end RiemannResearch.Analysis.QuadraticSelbergWindow
