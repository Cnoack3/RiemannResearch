import RiemannResearch.Analysis.JacobiMaskedCopy
import RiemannResearch.Analysis.TwinDeltaVariation
import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.LinearAlgebra.Matrix.Rank
import Lean.Elab.Tactic.Omega
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# The forbidden class in a product of residue groups

Source: the user's characteristic-two and Dedekind-GRH question.
In each odd prime factor the local unit group has even size and one
forbidden residue, namely minus two. The complement of a permutation
matrix is invertible modulo two. The exact global predicate cannot
factor through a group quotient which loses any residue coordinate.
The Galois application of this last fact uses Chebotarev on paper.
-/
namespace RiemannResearch.Analysis.PrimorialFrobeniusMask
open Finset

variable {α : Type} [Fintype α]

/-- The matrix with zeros on the diagonal and ones elsewhere. -/
def off (v : α → ZMod 2) (i : α) := (∑ j, v j) - v i

theorem invert (h : Even (Fintype.card α)) : Function.Involutive (off (α := α)) := by
  have dbl (a : ZMod 2) : a + a = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hc : (Fintype.card α : ZMod 2) = 0 := by
    obtain ⟨k,hk⟩ := h
    rw [hk,Nat.cast_add,dbl]
  intro v
  funext i
  simp only [off, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hc, zero_mul]
  calc
    _ = v i - ((∑ j, v j) + ∑ j, v j) := by ring
    _ = v i := by rw [dbl, sub_zero]

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)]

def allowed (b x : (i : ι) → G i) := ∀ i, x i ≠ b i

theorem trivial_stabilizer (b : (i : ι) → G i) (avoid : ∀ i, ∃ a, a ≠ b i)
    (d : (i : ι) → G i) (hd : ∀ x, allowed b x → allowed b (x * d)) : d = 1 := by
  classical
  choose a ha using avoid
  funext i
  change d i = 1
  by_contra h
  let x := Function.update a i (b i * (d i)⁻¹)
  have hx : allowed b x := by
    intro j
    by_cases e : j = i
    · subst j
      simp [x, h]
    simpa [x, e] using ha j
  apply hd x hx i
  simp [x]

/-- Any group label determining the full predicate determines every
coordinate, provided the original residue projection is onto. -/
theorem factor_kernel {H D : Type} [Group H] [Group D]
    (b : (i : ι) → G i) (avoid : ∀ i, ∃ a, a ≠ b i)
    (π : H →* ((i : ι) → G i)) (onto : Function.Surjective π)
    (ρ : H →* D) (f : D → Prop) (exact_mask : ∀ g, allowed b (π g) ↔ f (ρ g))
    {g : H} (hg : ρ g = 1) : π g = 1 := by
  apply trivial_stabilizer b avoid
  intro x hx
  obtain ⟨t,rfl⟩ := onto x
  rw [← map_mul, exact_mask, map_mul, hg, mul_one]
  exact (exact_mask t).mp hx


open TwinDelta TwinPowerTransfer CalibratedTwins Filter
open JacobiGap

/-- At a twin start one of the two adjacent block counts must be odd. -/
theorem odd_neighbor {p : ℕ} (hp : 3 < p) (h : p.Prime) (h' : (p+2).Prime) :
    delta (p-1) = delta p + 1 ∧ (delta (p-1) % 2 = 1 ∨ delta p % 2 = 1) := by
  have hd : down p = 1 := by
    rw [down_eq hp]
    simp [bit,h,h']
  unfold down at hd
  omega

theorem odd_cofinal : Twins ↔ ∃ᶠ X : ℕ in atTop, delta X % 2 = 1 := by
  constructor
  · rw [frequently_atTop]
    intro ht N
    obtain ⟨p,hp,h1,h2⟩ := ht (max N 3)
    rcases (odd_neighbor (by omega : 3 < p) h1 h2).2 with hl | hr
    · exact ⟨p-1,by omega,hl⟩
    · exact ⟨p,by omega,hr⟩
  · intro ho
    rw [← count_iff block_covers]
    exact ho.mono fun X hx => show 0 < delta X by omega

/-- Rank takes values in the naturals, including over the binary field. -/
theorem binary_rank (A : Finset ℕ) :
    ((labelMatrix (ZMod 2) (copiedLabel A)).rank -
      (labelMatrix (ZMod 2) (hiddenLabel A)).rank) % 4 = 2 ↔
        (A ∩ JacobiGap.shift A).card % 2 = 1 := by
  have h := rank_comparison (ZMod 2) A
  omega

/-- info: 'RiemannResearch.Analysis.PrimorialFrobeniusMask.invert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invert

/-- info: 'RiemannResearch.Analysis.PrimorialFrobeniusMask.trivial_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms trivial_stabilizer

/-- info: 'RiemannResearch.Analysis.PrimorialFrobeniusMask.factor_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms factor_kernel

/-- info: 'RiemannResearch.Analysis.PrimorialFrobeniusMask.odd_neighbor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms odd_neighbor

/-- info: 'RiemannResearch.Analysis.PrimorialFrobeniusMask.odd_cofinal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms odd_cofinal

/-- info: 'RiemannResearch.Analysis.PrimorialFrobeniusMask.binary_rank' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_rank

end RiemannResearch.Analysis.PrimorialFrobeniusMask
