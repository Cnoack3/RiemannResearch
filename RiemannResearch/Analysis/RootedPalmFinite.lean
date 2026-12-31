/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.WeightedSineFactorialTest
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Finite weighted inclusion-exclusion on occurrence labels

Source: user-provided argument in *Tilted Energy and the Five Goals*, §4.1.
The labels can carry equal weights. First forget the ordering of distinct
labels and count the orderings, then transfer the weighted list inequalities
to elementary symmetric sums over subsets.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.RootedPalm

open Classical in
/-- An ordered injective choice contributes once per ordering of its underlying set. -/
theorem ordered_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (k : ℕ) :
    (∑ f : Fin k → ι, if Function.Injective f ∧ ∀ j, f j ∈ s then
      ∏ j, w (f j) else 0) = (k.factorial : ℝ) * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i := by
  classical
  let labels (p : Σ t : Finset ι, Fin k ≃ t) : Fin k → ι := fun j => (p.2 j).val
  have himage (p : Σ t : Finset ι, Fin k ≃ t) : univ.image (labels p) = p.1 := by
    ext i
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact (p.2 j).property
    · intro hi
      obtain ⟨j, hj⟩ := p.2.surjective ⟨i, hi⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  rw [← sum_filter, mul_sum]
  symm
  calc
    _ = ∑ t ∈ s.powersetCard k, ∑ _e : Fin k ≃ t, ∏ i ∈ t, w i := by
      refine sum_congr rfl fun t ht => ?_
      have hc := (mem_powersetCard.mp ht).2
      let e : Fin k ≃ t := Fintype.equivOfCardEq (by simp [hc])
      rw [sum_const, card_univ, nsmul_eq_mul]
      simp [Fintype.card_equiv e]
    _ = ∑ p ∈ (s.powersetCard k).sigma (fun t => (univ : Finset (Fin k ≃ t))),
          ∏ i ∈ p.1, w i := by rw [sum_sigma]
    _ = _ := by
      refine sum_bij (fun p _ => labels p) ?_ ?_ ?_ ?_
      · intro p hp
        have hsub := (mem_powersetCard.mp (mem_sigma.mp hp).1).1
        exact mem_filter.mpr ⟨mem_univ _, Subtype.val_injective.comp p.2.injective,
          fun j => hsub (p.2 j).property⟩
      · rintro ⟨t, e⟩ _ ⟨u, d⟩ _ he
        have htu : t = u := (himage ⟨t, e⟩).symm.trans
          ((congrArg (fun f => univ.image f) he).trans (himage ⟨u, d⟩))
        subst u
        have hed : e = d := Equiv.ext fun j => Subtype.ext (congrFun he j)
        rw [hed]
      · intro f hf
        obtain ⟨hinj, hsub⟩ := (mem_filter.mp hf).2
        let t := univ.image f
        have ht : t ∈ s.powersetCard k := by
          refine mem_powersetCard.mpr ⟨?_, by simp [t, card_image_of_injective _ hinj]⟩
          intro i hi
          obtain ⟨j, _, rfl⟩ := mem_image.mp hi
          exact hsub j
        let g : Fin k → t := fun j => ⟨f j, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
        have hg : Function.Bijective g := by
          refine ⟨fun _ _ h => hinj (congrArg Subtype.val h), ?_⟩
          intro i
          obtain ⟨j, _, hj⟩ := mem_image.mp i.property
          exact ⟨j, Subtype.ext hj⟩
        exact ⟨⟨t, Equiv.ofBijective g hg⟩, mem_sigma.mpr ⟨ht, mem_univ _⟩, rfl⟩
      · intro p _
        have h : Function.Injective (labels p) := Subtype.val_injective.comp p.2.injective
        rw [← himage p, prod_image h.injOn]

open WeightedFactorialTest in
/-- Enumerate the labels before taking marks, so two equal marks contribute twice.
The insertion step follows `UnitProbe.exteriorMass_insert` for arbitrary labels. -/
private theorem list_of_marks {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ l : List ℝ, (∀ a ∈ l, a ∈ Set.Icc (0 : ℝ) 1) ∧
      survival l = (∏ i ∈ s, (1 - w i)) ∧
      ∀ k : ℕ, coefficient l k = ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, by simp [survival], ?_⟩
    rintro (_ | k)
    · simp [coefficient]
    · have he : (∅ : Finset ι).powersetCard (k+1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      simp [coefficient, he]
  | @insert i s hi ih =>
    obtain ⟨l, hl, hs, hc⟩ := ih
    refine ⟨w i :: l, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · exact hw i
      · exact hl _ h
    · rw [prod_insert hi, ← hs]
      simp [survival]
    · rintro (_ | k)
      · simp [coefficient]
      · rw [coefficient, hc, hc, powersetCard_succ_insert hi k, sum_union,
            sum_image, mul_sum]
        · congr 1
          refine sum_congr rfl fun t ht => ?_
          symm
          exact prod_insert (fun h => hi ((mem_powersetCard.mp ht).1 h))
        · exact insert_erase_invOn.2.injOn.mono fun t ht =>
            notMem_mono (mem_powersetCard.mp ht).1 hi
        · refine disjoint_left.mpr fun t ht hg => ?_
          obtain ⟨a, _, rfl⟩ := mem_image.mp hg
          exact hi ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))

/-- The sign of the remainder gives both Bonferroni inequalities.
Here `k` is the first omitted order. -/
theorem signed_remainder {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    (-1 : ℝ)^k * ((∏ i ∈ s, (1 - w i)) -
      ∑ j ∈ range k, (-1 : ℝ)^j * ∑ t ∈ s.powersetCard j, ∏ i ∈ t, w i) ∈
      Set.Icc 0 (∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i) := by
  obtain ⟨l, hl, hs, hc⟩ := list_of_marks s w hw
  simpa only [Set.mem_Icc, WeightedFactorialTest.truncation, hs, hc] using
    WeightedFactorialTest.weighted_bonferroni l hl k

end RiemannResearch.Analysis.RootedPalm
