/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinBlockOptimal
import RiemannResearch.Analysis.TwinKernelExcess
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# The exact two-price cut for a common ensemble

The lower prime support has already been shifted onto the upper sites.
Freeze this support A and optimize the full column score over k upper
sites subject to at most b overlaps. The same upper set is used for
the diagonal and every off-diagonal contribution.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.Common

def family (U A : Finset ℕ) (k b : ℕ) :=
  (U.powersetCard k).filter fun Y => (Y ∩ A).card ≤ b

theorem mem_family {U A Y : Finset ℕ} {k b : ℕ} :
    Y ∈ family U A k b ↔ (Y ⊆ U ∧ Y.card = k) ∧ (Y ∩ A).card ≤ b := by
  simp only [family,mem_filter,mem_powersetCard]

def price (U A : Finset ℕ) (k b : ℕ) (g : ℕ → ℝ) (t z : ℝ) :=
  cutSum U k g t + b*z - ∑ s ∈ U ∩ A, min z (max (g s-t) 0)

/-- The price also controls all selected shortfalls below the threshold. -/
theorem price_bound {U A Y : Finset ℕ} {k b : ℕ} (hy : Y ∈ family U A k b)
    (g : ℕ → ℝ) (t z : ℝ) (hz : 0 ≤ z) :
    (∑ s ∈ Y, g s) + (∑ s ∈ Y, max (t-g s) 0) ≤ price U A k b g t z := by
  obtain ⟨⟨hu,hk⟩,hb⟩ := mem_family.mp hy
  have hi : Y ∩ A ⊆ U ∩ A := by
    intro s hs
    obtain ⟨h1,h2⟩ := mem_inter.mp hs
    exact mem_inter.mpr ⟨hu h1,h2⟩
  have hd : (U ∩ A) \ (Y ∩ A) ⊆ U \ Y := by
    intro s hs
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
    obtain ⟨h3,h4⟩ := mem_inter.mp h1
    exact mem_sdiff.mpr ⟨h3,fun h => h2 (mem_inter.mpr ⟨h,h4⟩)⟩
  have h1 : (∑ s ∈ Y ∩ A, min z (max (g s-t) 0)) ≤ (b:ℝ)*z := by
    calc
      _ ≤ ∑ _s ∈ Y ∩ A, z := sum_le_sum fun _ _ => min_le_left _ _
      _ = ((Y ∩ A).card:ℝ)*z := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hz
  have h2 : (∑ s ∈ (U ∩ A) \ (Y ∩ A), min z (max (g s-t) 0)) ≤
      ∑ s ∈ U \ Y, max (g s-t) 0 := by
    calc
      _ ≤ ∑ s ∈ (U ∩ A) \ (Y ∩ A), max (g s-t) 0 :=
        sum_le_sum fun _ _ => min_le_right _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hd fun _ _ _ => le_max_right _ _
  rw [sum_sdiff_eq_sub hi] at h2
  have hc := cutSum_slack hu g t
  rw [hk] at hc
  unfold price
  linarith only [hc,h1,h2]

theorem sum_le_price {U A Y : Finset ℕ} {k b : ℕ} (hy : Y ∈ family U A k b)
    (g : ℕ → ℝ) (t z : ℝ) (hz : 0 ≤ z) :
    (∑ s ∈ Y, g s) ≤ price U A k b g t z :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)).trans
    (price_bound hy g t z hz)

/-- Retain the top b overlap scores. One subset works at every threshold. -/
theorem prune_overlap (U A : Finset ℕ) (g : ℕ → ℝ) (b : ℕ) :
    ∃ J ⊆ U ∩ A, J.card = min b (U ∩ A).card ∧
      ∀ k : ℕ, ∀ t : ℝ, ∃ z : ℝ, 0 ≤ z ∧
        price U A k b g t z = cutSum (U \ ((U ∩ A) \ J)) k g t := by
  let H := U ∩ A
  obtain ⟨J,hj,he,a,hlo,hhi⟩ := top_sites g H (min b H.card) (min_le_right _ _)
  refine ⟨J,hj,he,fun k t => ?_⟩
  let z := if b ≤ H.card then max (a-t) 0 else 0
  have hz : 0 ≤ z := by
    unfold z
    split
    · exact le_max_right _ _
    · exact le_rfl
  have h1 : (∑ s ∈ J, min z (max (g s-t) 0)) = (b:ℝ)*z := by
    by_cases hd : b ≤ H.card
    · rw [min_eq_left hd] at he
      rw [← he,← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro s hs
      unfold z
      rw [if_pos hd]
      exact min_eq_left (max_le_max (sub_le_sub (hlo s hs) le_rfl) le_rfl)
    · simp [z,hd]
  have h2 : (∑ s ∈ H \ J, min z (max (g s-t) 0)) =
      ∑ s ∈ H \ J, max (g s-t) 0 := by
    apply sum_congr rfl
    intro s hs
    have hd : b ≤ H.card := by
      by_contra! hn
      rw [min_eq_right hn.le] at he
      have hEq := eq_of_subset_of_card_le hj he.ge
      exact (mem_sdiff.mp hs).2 (hEq.symm ▸ (mem_sdiff.mp hs).1)
    unfold z
    rw [if_pos hd]
    exact min_eq_right (max_le_max (sub_le_sub (hhi s hs) le_rfl) le_rfl)
  rw [sum_sdiff_eq_sub hj,h1] at h2
  have hs : (U ∩ A) \ J ⊆ U :=
    fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1
  refine ⟨z,hz,?_⟩
  rw [price,cutSum,cutSum,sum_sdiff_eq_sub hs]
  unfold H at h2
  linarith only [h2]

theorem room {U A Y J : Finset ℕ} {k b : ℕ} (hy : Y ∈ family U A k b)
    (hj : J ⊆ U ∩ A) (he : J.card = min b (U ∩ A).card) :
    k ≤ (U \ ((U ∩ A) \ J)).card := by
  obtain ⟨⟨hu,hk⟩,hb⟩ := mem_family.mp hy
  have hi : Y ∩ A ⊆ U ∩ A := by
    intro s hs
    obtain ⟨h1,h2⟩ := mem_inter.mp hs
    exact mem_inter.mpr ⟨hu h1,h2⟩
  have hd : (U ∩ A) \ (Y ∩ A) ⊆ U \ Y := by
    intro s hs
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hs
    obtain ⟨h3,h4⟩ := mem_inter.mp h1
    exact mem_sdiff.mpr ⟨h3,fun h => h2 (mem_inter.mpr ⟨h,h4⟩)⟩
  have h1 := card_le_card hd
  have h2 := card_le_card hu
  rw [card_sdiff_of_subset hi,card_sdiff_of_subset hu] at h1
  have hs : (U ∩ A) \ J ⊆ U :=
    fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1
  rw [card_sdiff_of_subset hs,card_sdiff_of_subset hj]
  omega

/-- Both extrema are realized whenever the overlap budget is feasible. -/
theorem price_exact {U A : Finset ℕ} {k b : ℕ} (h : (family U A k b).Nonempty)
    (g : ℕ → ℝ) :
    ∃ Z ∈ family U A k b, ∃ t z : ℝ, 0 ≤ z ∧
      price U A k b g t z = (∑ s ∈ Z, g s) ∧
      (∀ Y ∈ family U A k b, (∑ s ∈ Y, g s) ≤ ∑ s ∈ Z, g s) ∧
      ∀ u w : ℝ, 0 ≤ w → (∑ s ∈ Z, g s) ≤ price U A k b g u w := by
  obtain ⟨Y,hy⟩ := h
  obtain ⟨J,hj,he,hp⟩ := prune_overlap U A g b
  obtain ⟨Z,hz,hk,t,hopt⟩ := attained_cutSum g _ k (room hy hj he)
  obtain ⟨z,hz',hprice⟩ := hp k t
  have hs : Z ∩ A ⊆ J := by
    intro s h
    obtain ⟨h1,h2⟩ := mem_inter.mp h
    obtain ⟨h3,h4⟩ := mem_sdiff.mp (hz h1)
    by_contra hn
    exact h4 (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h3,h2⟩,hn⟩)
  have hm : Z ∈ family U A k b :=
    mem_family.mpr ⟨⟨hz.trans sdiff_subset,hk⟩,
      (card_le_card hs).trans (he.le.trans (min_le_left _ _))⟩
  rw [hopt] at hprice
  refine ⟨Z,hm,t,z,hz',hprice,?_,sum_le_price hm g⟩
  intro X hx
  exact (sum_le_price hx g t z hz').trans hprice.le

/-- A guarded strict price certificate excludes exactly those budgets whose
entire feasible family falls strictly below the specified lower bound. -/
theorem price_exclusion_iff (U A : Finset ℕ) (k b : ℕ) (g : ℕ → ℝ) (L : ℝ) :
    ((family U A k b).Nonempty → ∃ t z : ℝ, 0 ≤ z ∧ price U A k b g t z < L) ↔
      ∀ Y ∈ family U A k b, (∑ s ∈ Y, g s) < L := by
  constructor
  · intro h Y hy
    obtain ⟨t,z,hz,hl⟩ := h ⟨Y,hy⟩
    exact (sum_le_price hy g t z hz).trans_lt hl
  · intro h hne
    obtain ⟨Z,hz,t,z,hz',he,_,_⟩ := price_exact hne g
    exact ⟨t,z,hz',he.le.trans_lt (h Z hz)⟩


/-- The prescribed set F is disjoint from the optional pool U.
The hypothesis on its own overlap prevents natural subtraction from
silently accepting a negative budget. -/
theorem forced_family {F U A : Finset ℕ} (hd : Disjoint F U) {k b : ℕ}
    (hk : F.card ≤ k) (hb : (F ∩ A).card ≤ b) (Z : Finset ℕ) :
    (Z ∈ family (F ∪ U) A k b ∧ F ⊆ Z) ↔
      ∃ Y ∈ family U A (k - F.card) (b - (F ∩ A).card), Z = F ∪ Y := by
  have aux (Y : Finset ℕ) (hy : Y ⊆ U) :
      F ∪ Y ∈ family (F ∪ U) A k b ↔
      Y ∈ family U A (k - F.card) (b - (F ∩ A).card) := by
    have hd' := hd.mono_right hy
    have he : (F ∪ Y) ∩ A = (F ∩ A) ∪ (Y ∩ A) := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi]
    have hi : Disjoint (F ∩ A) (Y ∩ A) := hd'.mono inter_subset_left inter_subset_left
    have hu : F ∪ Y ⊆ F ∪ U := union_subset subset_union_left (hy.trans subset_union_right)
    rw [mem_family,mem_family,card_union_of_disjoint hd',he,card_union_of_disjoint hi]
    simp only [hu,hy,true_and]
    omega
  constructor
  · rintro ⟨hz,hf⟩
    have hy : Z \ F ⊆ U := fun _ h =>
      (mem_union.mp ((mem_family.mp hz).1.1 (mem_sdiff.mp h).1)).resolve_left
        (mem_sdiff.mp h).2
    have he : Z = F ∪ (Z \ F) := by
      apply Finset.ext
      intro i
      by_cases h : i ∈ F
      · simp [h,hf h]
      · simp [h]
    exact ⟨_,(aux _ hy).mp (by rw [← he]; exact hz),he⟩
  · rintro ⟨Y,hy,rfl⟩
    exact ⟨(aux Y (mem_family.mp hy).1.1).mpr hy,subset_union_left⟩

/-- The maximizing competitor is shared across the whole height menu.
The coefficients need only be nonnegative. -/
theorem joint_height_cut_le {ι : Type*} (H : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ H, 0 ≤ w i) (g : ι → ℕ → ℝ) (t z : ι → ℝ)
    (hz : ∀ i ∈ H, 0 ≤ z i) {U A : Finset ℕ} {k b : ℕ}
    (hf : (family U A k b).Nonempty) :
    ∃ u v : ℝ, 0 ≤ v ∧
      price U A k b (fun s => ∑ i ∈ H, w i * g i s) u v ≤
        ∑ i ∈ H, w i * price U A k b (g i) (t i) (z i) := by
  obtain ⟨Y,hy,u,v,hv,he,_,_⟩ := price_exact hf (fun s => ∑ i ∈ H, w i * g i s)
  refine ⟨u,v,hv,?_⟩
  rw [he,sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_price hy _ _ _ (hz i hi)) (hw i hi)

#print axioms forced_family
#print axioms joint_height_cut_le

#print axioms price_exact
#print axioms price_exclusion_iff

end RiemannResearch.Analysis.OneOrdinate.Common
