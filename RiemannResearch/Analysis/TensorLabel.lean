import RiemannResearch.Analysis.TensorRank
import RiemannResearch.Analysis.SquareCubeMass
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Lean.Elab.Tactic.Omega

/-!
# Shared labels for the two omission tests

Source: Square–Cube Mass, page 11, the single shared label construction.
The dummy and all inactive labels give the same output. Each joint output
uses a single input, so it records membership in the union of the tests.
The finite matrix ranks here are over the two-element field.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.StationaryTensor
open TwinPowerTransfer SquareCubeMass

abbrev BlockPoint (X : ℕ) := {n : ℕ // n ∈ block X}
abbrev BlockLabel (X : ℕ) := Option (BlockPoint X)

/-- Only prime starts may pass a test. -/
def omission (X a : ℕ) : Finset (BlockPoint X) :=
  univ.filter fun i => i.val.Prime ∧
    (i.val^3 + 2 * i.val^2).Coprime (withoutTest X a)

/-- The dummy represents a zero list. A surviving input has its own label. -/
def label (X a : ℕ) : BlockLabel X → BlockLabel X
  | none => none
  | some i => if i ∈ omission X a then some i else none

/-- Both coordinates use exactly the same original input. -/
def jointLabel (X a b : ℕ) (i : BlockLabel X) : BlockLabel X × BlockLabel X :=
  (label X a i, label X b i)

def labelRank (X a : ℕ) : ℕ := (copyMatrix (label X a)).rank
def jointRank (X a b : ℕ) : ℕ := (copyMatrix (jointLabel X a b)).rank

/-- The image has one element for each active input and one dummy output. -/
private theorem dummy_card {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (f : Option ι → κ)
    (hoff : ∀ i, i ∉ s → f (some i) = f none)
    (hon : ∀ i ∈ s, ∀ j, f (some i) = f j → some i = j) :
    (univ.image f).card = s.card + 1 := by
  let g : ι → κ := fun i => f (some i)
  have him : univ.image f = insert (f none) (s.image g) := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      cases j with
      | none => exact mem_insert_self _ _
      | some i =>
        by_cases hi : i ∈ s
        · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨i, hi, rfl⟩))
        · exact mem_insert.mpr (Or.inl (hoff i hi))
    · intro hy
      rcases mem_insert.mp hy with h | h
      · exact mem_image.mpr ⟨none, mem_univ _, h.symm⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨some i, mem_univ _, rfl⟩
  have hnew : f none ∉ s.image g := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    have hbad : some i = none := hon i hi none he
    cases hbad
  have hinj : Set.InjOn g (↑s : Set ι) := by
    intro i hi j _ he
    exact Option.some.inj (hon i hi (some j) he)
  rw [him, card_insert_of_notMem hnew, card_image_of_injOn hinj]

private theorem label_on {X a : ℕ} {i : BlockPoint X} (hi : i ∈ omission X a)
    (j : BlockLabel X) (he : label X a (some i) = label X a j) : some i = j := by
  cases j with
  | none => simp [label, hi] at he
  | some k =>
    by_cases hk : k ∈ omission X a
    · simpa only [label, if_pos hi, if_pos hk] using he
    · simp [label, hi, hk] at he

theorem label_rank (X a : ℕ) : labelRank X a = (omission X a).card + 1 := by
  rw [labelRank, copy_rank]
  refine dummy_card (omission X a) (label X a) ?_ ?_
  · intro i hi
    simp [label, hi]
  · intro i hi j he
    exact label_on hi j he

theorem joint_rank (X a b : ℕ) :
    jointRank X a b = (omission X a ∪ omission X b).card + 1 := by
  rw [jointRank, copy_rank]
  refine dummy_card (omission X a ∪ omission X b) (jointLabel X a b) ?_ ?_
  · intro i hi
    have ha : i ∉ omission X a := fun h => hi (mem_union.mpr (Or.inl h))
    have hb : i ∉ omission X b := fun h => hi (mem_union.mpr (Or.inr h))
    simp [jointLabel, label, ha, hb]
  · intro i hi j he
    rcases mem_union.mp hi with ha | hb
    · exact label_on ha j (congrArg Prod.fst he)
    · exact label_on hb j (congrArg Prod.snd he)

theorem omission_inter {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    (omission X a ∩ omission X b).card = TwinDelta.delta X := by
  change _ = ((block X).filter (fun n => n.Prime ∧ (n + 2).Prime)).card
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    obtain ⟨ha, hb⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨i.property, (SquareCubeMass.overlap hx i.property hab).mp
      ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩⟩
  · intro i _ j _ hij
    exact Subtype.ext hij
  · intro n hn
    obtain ⟨hblock, ht⟩ := mem_filter.mp hn
    obtain ⟨ha, hb⟩ := (SquareCubeMass.overlap hx hblock hab).mpr ht
    refine ⟨⟨n, hblock⟩, mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_filter.mpr ⟨mem_univ _, ht.1, ha⟩
    · exact mem_filter.mpr ⟨mem_univ _, ht.1, hb⟩

/-- The count is recovered from the ranks by inclusion–exclusion.
The additional one comes from the shared dummy. -/
theorem label_count {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    labelRank X a + labelRank X b = jointRank X a b + 1 + TwinDelta.delta X := by
  rw [label_rank, label_rank, joint_rank]
  have h := card_union_add_card_inter (omission X a) (omission X b)
  rw [omission_inter hx hab] at h
  omega

theorem label_strict_iff {X a b : ℕ} (hx : 3 ≤ X) (hab : a ≠ b) :
    jointRank X a b + 1 < labelRank X a + labelRank X b ↔ 0 < TwinDelta.delta X := by
  rw [label_count hx hab]
  omega

/-- info: 'RiemannResearch.Analysis.StationaryTensor.label_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms label_count

end RiemannResearch.Analysis.StationaryTensor
