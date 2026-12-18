/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CommonEnsembleCut
import RiemannResearch.Analysis.TwinBlockCut
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Lean.Elab.Tactic.Omega

/-!
# The aligned shift-two test on the original prime window

Index an entire pair by its upper endpoint. Clipping before shifting
keeps the right-boundary term separate from the internal statistic.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.OneOrdinate.Common

def sites (x : ℝ) := (pairStarts (window x)).image fun p => p+2

def lower (x : ℝ) := (sites x).filter fun r => (r-2).Prime

def upper (x : ℝ) := (sites x).filter Nat.Prime

theorem sites_subset (x : ℝ) : sites x ⊆ window x := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
  exact (mem_filter.mp hp).2.2

theorem aligned (x : ℝ) :
    upper x ∩ lower x = (pairStarts (primeRows x)).image (fun p => p+2) := by
  apply Finset.ext
  intro r
  constructor
  · intro hr
    obtain ⟨hu,hl⟩ := mem_inter.mp hr
    obtain ⟨hs,hq⟩ := mem_filter.mp hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    have h4 : p.Prime := by simpa using (mem_filter.mp hl).2
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨h1,h4⟩,h2,
      mem_filter.mpr ⟨h3,hq⟩⟩,rfl⟩
  · intro hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    have hs : p+2 ∈ sites x :=
      mem_image_of_mem _ (pairStarts_mono (filter_subset _ _) hp)
    obtain ⟨ha,_,hb⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hs,(mem_filter.mp hb).2⟩,
      mem_filter.mpr ⟨hs,by simpa using (mem_filter.mp ha).2⟩⟩

theorem aligned_card (x : ℝ) :
    (upper x ∩ lower x).card = (pairStarts (primeRows x)).card := by
  rw [aligned,card_image_of_injective]
  intro p q he
  exact Nat.add_right_cancel he

def margin (x T : ℝ) (b : ℕ) := separates T (sites x) (lower x) (upper x) b

theorem internal_of_margin {x T : ℝ} {b : ℕ} (h : margin x T b) :
    b < (pairStarts (primeRows x)).card := by
  rw [← aligned_card]
  exact overlap_of_separation (filter_subset _ _) h

theorem eventually_margin_iff (rh : RiemannHypothesis) (x : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ b : ℕ,
      margin x T b ↔ b < (pairStarts (primeRows x)).card := by
  have hu (r : ℕ) (hr : r ∈ sites x) : 0 < r :=
    lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (sites_subset x hr)).1
  filter_upwards [eventually_common_cutoff_of_RH rh (sites x) hu] with T ht
  intro b
  rw [← aligned_card]
  exact ht _ (filter_subset _ _) _ (filter_subset _ _) b

theorem unbounded_twins_of_ensemble_margin
    (h : ∃ᶠ x : ℝ in atTop, ∃ T, margin x T 0) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  intro N
  obtain ⟨x,⟨T,hT⟩,hx⟩ := (h.and_eventually (eventually_ge_atTop (N:ℝ))).exists
  obtain ⟨p,hp⟩ := card_pos.mp (internal_of_margin hT)
  obtain ⟨ha,_,hb⟩ := mem_filter.mp hp
  exact ⟨p,lt_of_le_of_lt (Nat.le_floor hx) (mem_Ioc.mp (mem_filter.mp ha).1).1,
    (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩

theorem frequently_internal
    (h : ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime) :
    ∃ᶠ x : ℝ in atTop, 0 < (pairStarts (primeRows x)).card := by
  apply frequently_atTop.mpr
  intro X
  obtain ⟨p,hp,ha,hb⟩ := h (⌊X⌋₊+4)
  have h1 := prime_residue ha (by omega)
  have h2 := prime_residue hb (by omega)
  have hr : p % 6 = 5 := by omega
  let x : ℝ := (↑(p-1:ℕ) : ℝ)
  have hx : X ≤ x := (Nat.lt_floor_add_one X).le.trans (by
    unfold x
    exact_mod_cast (show ⌊X⌋₊ + 1 ≤ p-1 by omega))
  have hw : p ∈ window x ∧ p+2 ∈ window x := by
    have he : ⌊x⌋₊ = p-1 := Nat.floor_natCast _
    have hu : p+2 ≤ ⌊2*x⌋₊ := Nat.le_floor (by
      unfold x
      exact_mod_cast (show p+2 ≤ 2*(p-1) by omega))
    simp only [window,mem_Ioc,he]
    omega
  exact ⟨x,hx,card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hw.1,ha⟩,hr,
    mem_filter.mpr ⟨hw.2,hb⟩⟩⟩⟩

theorem unbounded_iff_margin (rh : RiemannHypothesis) :
    (∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime) ↔
    ∃ᶠ x : ℝ in atTop, ∃ T, margin x T 0 := by
  refine ⟨fun h => ?_,unbounded_twins_of_ensemble_margin⟩
  apply (frequently_internal h).mono
  intro x hx
  obtain ⟨T,hT⟩ := (eventually_margin_iff rh x).exists
  exact ⟨T,(hT 0).mpr hx⟩

#print axioms unbounded_iff_margin
#print axioms unbounded_twins_of_ensemble_margin

end RiemannResearch.Analysis.OneOrdinate.Common
