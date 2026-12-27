/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.RH.ParetoGramTransport
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms

/-!
# Jumps of the Pareto Gram nullity

The positive-height cutoff is inclusive. The nullity is constant to
the right of each height and its left jump at a positive zero is the
analytic multiplicity minus one. The neighborhoods used below come from
a finite window and do not require any uniform separation assumption.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 ActualZeroOrdinate SelbergSharp
open RiemannResearch.RH.Pareto.GramTransport

/-- Heights where a repeated root enters the positive cutoff. -/
def Jump (t : ℝ) : Prop :=
  ∃ ρ : ℂ, IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im = t ∧ zeroMult ρ ≠ 1

/-- Count lost directions once per distinct root. -/
theorem lost_sum (rh : RiemannHypothesis) (t : ℝ) :
    lost t = ∑ ρ ∈ cutoff t, (zeroMult ρ - 1) := by
  have h := eq_sub_iff_add_eq.mp (lost_identity rh t)
  rw [show Fintype.card (Roots t) = (cutoff t).card by simp [Roots]] at h
  have h₁ : lost t + (cutoff t).card = Ncount 0 t := by exact_mod_cast h
  have h₂ : (∑ ρ ∈ cutoff t, (zeroMult ρ - 1)) + (cutoff t).card = Ncount 0 t := by
    rw [count_eq_sum, show (cutoff t).card = ∑ _ρ ∈ cutoff t, (1 : ℕ) by simp,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ hρ => Nat.sub_add_cancel (multiplicity_pos hρ)
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

private theorem cutoff_le {s t : ℝ} (hst : s ≤ t) : cutoff s ⊆ cutoff t := by
  intro ρ hρ
  obtain ⟨hz,hp,hu⟩ := mem_cutoff.mp hρ
  exact mem_cutoff.mpr ⟨hz,hp,hu.trans hst⟩

theorem lost_mono (rh : RiemannHypothesis) : Monotone lost := by
  intro s t hst
  rw [lost_sum rh, lost_sum rh]
  exact Finset.sum_le_sum_of_subset_of_nonneg (cutoff_le hst) fun _ _ _ => Nat.zero_le _

private theorem stable (t : ℝ) (S : Finset ℂ) :
    ∀ᶠ s in 𝓝 t, ∀ ρ ∈ S, ρ.im ≠ t → (ρ.im ≤ s ↔ ρ.im ≤ t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S _ ih =>
    have ha : ∀ᶠ s in 𝓝 t, a.im ≠ t → (a.im ≤ s ↔ a.im ≤ t) := by
      rcases lt_trichotomy a.im t with h|h|h
      · filter_upwards [lt_mem_nhds h] with s hs _
        exact iff_of_true (le_of_lt hs) h.le
      · exact Eventually.of_forall fun _ hn => (hn h).elim
      · filter_upwards [gt_mem_nhds h] with s hs _
        exact iff_of_false (not_le_of_gt hs) h.not_ge
    filter_upwards [ha, ih] with s hs ht ρ hρ hn
    rcases Finset.mem_insert.mp hρ with rfl|hr
    · exact hs hn
    · exact ht ρ hr hn

private theorem fixed_window (rh : RiemannHypothesis) {s t : ℝ} (hst : s ≤ t) :
    lost s = ∑ ρ ∈ cutoff t, if ρ.im ≤ s then zeroMult ρ - 1 else 0 := by
  have he : (cutoff t).filter (fun ρ => ρ.im ≤ s) = cutoff s := by
    ext ρ
    rw [Finset.mem_filter]
    refine ⟨?_, fun hρ => ⟨cutoff_le hst hρ,(mem_cutoff.mp hρ).2.2⟩⟩
    rintro ⟨hρ,hu⟩
    obtain ⟨hz,hp,_⟩ := mem_cutoff.mp hρ
    exact mem_cutoff.mpr ⟨hz,hp,hu⟩
  rw [← Finset.sum_filter, he, lost_sum rh]

theorem right_lost (rh : RiemannHypothesis) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, lost s = lost t := by
  have ht : t < t + 1 := by linarith
  filter_upwards [(stable t (cutoff (t+1))).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds ht : ∀ᶠ s in 𝓝 t, s < t + 1).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hu hl
  rw [fixed_window rh hu.le, fixed_window rh ht.le]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  by_cases hm : ρ.im = t
  · rw [hm, if_pos (show t ≤ s from hl), if_pos le_rfl]
  · simp only [hs ρ hρ hm]

theorem locally_lost (rh : RiemannHypothesis) {t : ℝ} (ht : ¬ Jump t) :
    ∀ᶠ s in 𝓝 t, lost s = lost t := by
  have hu : t < t + 1 := by linarith
  filter_upwards [stable t (cutoff (t+1)), gt_mem_nhds hu] with s hs hb
  rw [fixed_window rh (le_of_lt hb), fixed_window rh hu.le]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  by_cases hm : ρ.im = t
  · obtain ⟨hz,hp,_⟩ := mem_cutoff.mp hρ
    have he : zeroMult ρ = 1 := by
      by_contra hn
      exact ht ⟨ρ,hz,hp,hm,hn⟩
    simp [he]
  · simp only [hs ρ hρ hm]

/-- The full jump comes from the unique root at this ordinate under RH. -/
theorem lost_jump_exact (rh : RiemannHypothesis) {ρ : ℂ}
    (hρ : IsNontrivialZero ρ) (hp : 0 < ρ.im) :
    ∀ᶠ s in 𝓝[<] ρ.im, lost ρ.im = lost s + (zeroMult ρ - 1) := by
  classical
  filter_upwards [(stable ρ.im (cutoff ρ.im)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hs hb
  change s < ρ.im at hb
  have he : cutoff ρ.im = insert ρ (cutoff s) := by
    ext σ
    rw [Finset.mem_insert]
    constructor
    · intro hσ
      obtain ⟨hz,hpos,hu⟩ := mem_cutoff.mp hσ
      by_cases hm : σ.im = ρ.im
      · exact Or.inl (Complex.ext ((RH_implies_on_line rh hz).trans
          (RH_implies_on_line rh hρ).symm) hm)
      · exact Or.inr (mem_cutoff.mpr ⟨hz,hpos,(hs σ hσ hm).mpr hu⟩)
    · rintro (rfl|hσ)
      · exact mem_cutoff.mpr ⟨hρ,hp,le_rfl⟩
      · exact cutoff_le hb.le hσ
  have hn : ρ ∉ cutoff s := fun h => hb.not_ge (mem_cutoff.mp h).2.2
  rw [lost_sum rh, lost_sum rh, he, Finset.sum_insert hn, add_comm]

theorem jump_lost (rh : RiemannHypothesis) {t : ℝ} (ht : Jump t) :
    ∀ᶠ s in 𝓝[<] t, lost s < lost t := by
  obtain ⟨ρ,hρ,hp,rfl,hm⟩ := ht
  have hpos := multiplicity_pos (mem_cutoff.mpr ⟨hρ,hp,le_rfl⟩)
  filter_upwards [lost_jump_exact rh hρ hp] with s hs
  omega

theorem exists_jump (rh : RiemannHypothesis) (hs : ¬ Simple) : ∃ t : ℝ, Jump t := by
  obtain ⟨T,hT⟩ := not_forall.mp (mt (simple_iff_lost rh).mpr hs)
  obtain ⟨ρ,hρ⟩ := not_forall.mp (mt (lost_zero_iff rh T).mpr hT)
  obtain ⟨hz,hm⟩ := Classical.not_imp.mp hρ
  obtain ⟨hroot,hpos,_⟩ := mem_cutoff.mp hz
  exact ⟨ρ.im,ρ,hroot,hpos,rfl,hm⟩

/-- The increase over a half-open window keeps every lost direction. -/
theorem lost_window (rh : RiemannHypothesis) {s t : ℝ} (hst : s ≤ t) :
    lost t = lost s + ∑ ρ ∈ cutoff t, if s < ρ.im then zeroMult ρ - 1 else 0 := by
  rw [fixed_window rh hst, lost_sum rh, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases h : ρ.im ≤ s
  · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
  · rw [if_neg h, if_pos (not_le.mp h), zero_add]

theorem lost_lt_iff (rh : RiemannHypothesis) {s t : ℝ} (hst : s ≤ t) :
    lost s < lost t ↔ ∃ γ ∈ Ioc s t, Jump γ := by
  rw [lost_window rh hst]
  constructor
  · intro h
    by_contra hn
    have hz : (∑ ρ ∈ cutoff t, if s < ρ.im then zeroMult ρ - 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro ρ hρ
      obtain ⟨hr,hp,hb⟩ := mem_cutoff.mp hρ
      split
      next hs =>
        have he : zeroMult ρ = 1 := by
          by_contra hm
          exact hn ⟨ρ.im, ⟨hs,hb⟩, ρ, hr, hp, rfl, hm⟩
        simp [he]
      next => rfl
    rw [hz, add_zero] at h
    exact (lt_irrefl _) h
  · rintro ⟨_,⟨hs,hb⟩,ρ,hr,hp,rfl,hm⟩
    have hρ := mem_cutoff.mpr ⟨hr,hp,hb⟩
    have hpos := multiplicity_pos hρ
    have hh := Finset.single_le_sum
      (f := fun σ : ℂ => if s < σ.im then zeroMult σ - 1 else 0)
      (fun _ _ => Nat.zero_le _) hρ
    rw [if_pos hs] at hh
    omega

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.Jump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Jump

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_sum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_sum

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_mono

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.right_lost'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms right_lost

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.locally_lost'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms locally_lost

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_jump_exact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_jump_exact

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.jump_lost'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jump_lost

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.exists_jump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_jump

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_window'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_window

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_lt_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_lt_iff

end RiemannResearch.Analysis.ParetoMultiplicity
