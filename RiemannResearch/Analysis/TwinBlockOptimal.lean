/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinBlockCut
import RiemannResearch.Analysis.TwinKernelExcess
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Attainment of both prices in the modular cut

Each block meeting the optional columns contributes at most one charged
site. Keep only the best d such sites and optimize the remaining scores.
This is exact for an upper allowance on the number of collisions.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate

/-- Pick k sites separated from the remainder by a threshold, allowing ties. -/
theorem top_sites (v : ℕ → ℝ) (U : Finset ℕ) (k : ℕ) (hk : k ≤ U.card) :
    ∃ J ⊆ U, J.card = k ∧ ∃ t : ℝ, (∀ i ∈ J, t ≤ v i) ∧
      ∀ i ∈ U \ J, v i ≤ t := by
  induction k generalizing U with
  | zero =>
    by_cases h : U.Nonempty
    · obtain ⟨i,_,hi⟩ := exists_max_image U v h
      exact ⟨∅,empty_subset _,rfl,v i,by simp,fun j hj => hi j (mem_sdiff.mp hj).1⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,Subset.rfl,rfl,0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨p,hp,hmax⟩ := exists_max_image U v (card_pos.mp (by omega))
    have hc : k ≤ (U.erase p).card := by rw [card_erase_of_mem hp]; omega
    obtain ⟨J,hJ,hk',t,hlo,hhi⟩ := ih _ hc
    have hn : p ∉ J := fun h => (mem_erase.mp (hJ h)).1 rfl
    have hsub := hJ.trans (erase_subset p U)
    refine ⟨insert p J,insert_subset hp hsub,by rw [card_insert_of_notMem hn,hk'],
      min (v p) t,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hlo i hi)
    · intro i hi
      obtain ⟨hu,hout⟩ := mem_sdiff.mp hi
      have hn' : i ≠ p := fun he => hout (mem_insert.mpr (Or.inl he))
      exact le_min (hmax i hu) (hhi i (mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨hn',hu⟩,fun h => hout (mem_insert_of_mem h)⟩))

theorem attained_cutSum (v : ℕ → ℝ) (U : Finset ℕ) (k : ℕ) (hk : k ≤ U.card) :
    ∃ J ⊆ U, J.card = k ∧ ∃ t : ℝ, cutSum U k v t = ∑ s ∈ J, v s := by
  obtain ⟨J,hJ,hk',t,hl,hh⟩ := top_sites v U k hk
  refine ⟨J,hJ,hk',t,?_⟩
  rw [← hk',← sub_eq_zero,cutSum_slack hJ]
  have h1 : (∑ s ∈ J, max (t-v s) 0) = 0 :=
    sum_eq_zero fun s hs => max_eq_right (sub_nonpos.mpr (hl s hs))
  have h2 : (∑ s ∈ U \ J, max (v s-t) 0) = 0 :=
    sum_eq_zero fun s hs => max_eq_right (sub_nonpos.mpr (hh s hs))
  rw [h1,h2,add_zero]

def chargedSite (F : Finset ℕ) (v : ℕ → ℝ) (p : ℕ) :=
  if p ∈ F then p+2 else if p+2 ∈ F then p else if v p ≤ v (p+2) then p else p+2

def charged (F D : Finset ℕ) (v : ℕ → ℝ) :=
  (pairStarts (F ∪ D) \ pairStarts F).image (chargedSite F v)

theorem charged_endpoint (F : Finset ℕ) (v : ℕ → ℝ) (p : ℕ) :
    chargedSite F v p = p ∨ chargedSite F v p = p+2 := by
  unfold chargedSite
  split_ifs <;> simp

theorem charged_inj (F D : Finset ℕ) (v : ℕ → ℝ) :
    Set.InjOn (chargedSite F v) ↑(pairStarts (F ∪ D) \ pairStarts F) := by
  intro p hp q hq he
  have h1 := (mem_filter.mp (mem_sdiff.mp hp).1).2.1
  have h2 := (mem_filter.mp (mem_sdiff.mp hq).1).2.1
  have h3 := charged_endpoint F v p
  have h4 := charged_endpoint F v q
  omega

theorem charged_subset (F D : Finset ℕ) (v : ℕ → ℝ) :
    charged F D v ⊆ D := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hp
  obtain ⟨h1,hr,h2⟩ := mem_filter.mp hu
  by_cases hf : p ∈ F
  · have h : p+2 ∉ F := fun h => hn (mem_filter.mpr ⟨hf,hr,h⟩)
    rw [chargedSite,if_pos hf]
    exact (mem_union.mp h2).resolve_left h
  have hd := (mem_union.mp h1).resolve_left hf
  by_cases hf' : p+2 ∈ F
  · simpa [chargedSite,hf,hf'] using hd
  rw [chargedSite,if_neg hf,if_neg hf']
  split
  · exact hd
  · exact (mem_union.mp h2).resolve_left hf'

theorem charged_price (F D : Finset ℕ) (v : ℕ → ℝ) (t z : ℝ) :
    rebate F D v t z = (pairStarts F).card*z +
      ∑ s ∈ charged F D v, min z (max (v s-t) 0) := by
  let w := fun p => min (endpointPrice F v t z p) (endpointPrice F v t z (p+2))
  have h1 : (∑ p ∈ pairStarts F, w p) = (pairStarts F).card*z := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro p hp
    obtain ⟨ha,_,hb⟩ := mem_filter.mp hp
    simp [w,endpointPrice,ha,hb]
  have h2 : (∑ p ∈ pairStarts (F ∪ D) \ pairStarts F, w p) =
      ∑ s ∈ charged F D v, min z (max (v s-t) 0) := by
    rw [charged,sum_image (charged_inj F D v)]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hp
    by_cases h : p ∈ F
    · have h' : p+2 ∉ F := fun h' => hn (mem_filter.mpr ⟨h,(mem_filter.mp hu).2.1,h'⟩)
      simp [w,endpointPrice,chargedSite,h,h']
    by_cases h' : p+2 ∈ F
    · simp [w,endpointPrice,chargedSite,h,h']
    simp only [w,endpointPrice,chargedSite,if_neg h,if_neg h']
    split
    next hv =>
      exact min_eq_left (min_le_min le_rfl (max_le_max (sub_le_sub hv le_rfl) le_rfl))
    next hv =>
      exact min_eq_right (min_le_min le_rfl
        (max_le_max (sub_le_sub (le_of_not_ge hv) le_rfl) le_rfl))
  have hu : pairStarts F ⊆ pairStarts (F ∪ D) := pairStarts_mono subset_union_left
  rw [← h1,← h2,sum_sdiff_eq_sub hu,add_sub_cancel]
  <;> rfl


/-- Keep the best d charged sites, retaining every optional first gain. -/
theorem prune_charges (F D : Finset ℕ) (v : ℕ → ℝ) (d : ℕ) :
    ∃ J ⊆ charged F D v, J.card = min d (charged F D v).card ∧
      ∀ k : ℕ, ∀ t : ℝ, ∃ z : ℝ, 0 ≤ z ∧
        blockCut F D k ((pairStarts F).card + d) v t z =
          (∑ s ∈ F, v s) + cutSum (D \ (charged F D v \ J)) k v t := by
  let H := charged F D v
  obtain ⟨J,hj,he,a,hlo,hhi⟩ := top_sites v H (min d H.card) (min_le_right _ _)
  refine ⟨J,hj,he,fun k t => ?_⟩
  let z := if d ≤ H.card then max (a-t) 0 else 0
  have hz : 0 ≤ z := by
    unfold z
    split
    · exact le_max_right _ _
    · exact le_rfl
  have h1 : (∑ s ∈ J, min z (max (v s-t) 0)) = (d:ℝ)*z := by
    by_cases hd : d ≤ H.card
    · rw [min_eq_left hd] at he
      rw [← he,← nsmul_eq_mul,← sum_const]
      apply sum_congr rfl
      intro s hs
      unfold z
      rw [if_pos hd]
      exact min_eq_left (max_le_max (sub_le_sub (hlo s hs) le_rfl) le_rfl)
    · simp [z,hd]
  have h2 : (∑ s ∈ H \ J, min z (max (v s-t) 0)) =
      ∑ s ∈ H \ J, max (v s-t) 0 := by
    apply sum_congr rfl
    intro s hs
    have hd : d ≤ H.card := by
      by_contra! hn
      rw [min_eq_right hn.le] at he
      have hEq := eq_of_subset_of_card_le hj he.ge
      exact (mem_sdiff.mp hs).2 (hEq.symm ▸ (mem_sdiff.mp hs).1)
    unfold z
    rw [if_pos hd]
    exact min_eq_right (max_le_max (sub_le_sub (hhi s hs) le_rfl) le_rfl)
  rw [sum_sdiff_eq_sub hj,h1] at h2
  have hs : H \ J ⊆ D := (sdiff_subset).trans (charged_subset F D v)
  refine ⟨z,hz,?_⟩
  rw [blockCut,charged_price,cutSum,cutSum,Nat.cast_add,sum_sdiff_eq_sub hs]
  unfold H at h2
  linarith only [h2]

theorem kept_feasible {F D J T : Finset ℕ} {v : ℕ → ℝ}
    (ht : T ⊆ D \ (charged F D v \ J)) :
    (pairStarts (F ∪ T)).card ≤ (pairStarts F).card + J.card := by
  let E := pairStarts (F ∪ T) \ pairStarts F
  have htd : T ⊆ D := ht.trans sdiff_subset
  have he : E ⊆ pairStarts (F ∪ D) \ pairStarts F := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    have hsub : F ∪ T ⊆ F ∪ D := union_subset subset_union_left (htd.trans subset_union_right)
    exact mem_sdiff.mpr ⟨pairStarts_mono hsub h1,h2⟩
  have hi : Set.InjOn (chargedSite F v) ↑E :=
    fun _ hp _ hq => charged_inj F D v (he hp) (he hq)
  have hj : E.image (chargedSite F v) ⊆ J := by
    intro s hs
    have hm := charged_subset F T v hs
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    by_contra hn
    exact (mem_sdiff.mp (ht hm)).2 (mem_sdiff.mpr ⟨mem_image_of_mem _ (he hp),hn⟩)
  have hh := card_le_card hj
  rw [card_image_of_injOn hi] at hh
  have hu : pairStarts F ⊆ pairStarts (F ∪ T) := pairStarts_mono subset_union_left
  unfold E at hh
  rw [card_sdiff_of_subset hu] at hh
  omega

theorem sites_room {F D Z : Finset ℕ} (hf : F ⊆ Z) (hu : Z ⊆ F ∪ D) :
    (pairStarts (F ∪ D)).card ≤ (pairStarts Z).card + (D \ Z).card := by
  have h := rebate_le_missing hf hu (fun _ => 1) 0 1 zero_le_one
  have he (p : ℕ) : endpointPrice F (fun _ => 1) 0 1 p = 1 := by simp [endpointPrice]
  simp only [rebate,he,min_self,sum_const,nsmul_eq_mul,mul_one,sub_zero,
    max_eq_left zero_le_one] at h
  exact_mod_cast h

theorem enough_kept {F D J Z : Finset ℕ} {v : ℕ → ℝ} {d : ℕ}
    (hf : F ⊆ Z) (hu : Z ⊆ F ∪ D) (hm : (pairStarts Z).card ≤ (pairStarts F).card + d)
    (hj : J ⊆ charged F D v) (he : J.card = min d (charged F D v).card) :
    Z.card - F.card ≤ (D \ (charged F D v \ J)).card := by
  have h1 := sites_room hf hu
  have h2 : Z \ F ⊆ D :=
    fun _ h => (mem_union.mp (hu (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  have h3 : D \ Z ⊆ D \ (Z \ F) := by
    intro p hp
    obtain ⟨hd,hn⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨hd,fun h => hn (mem_sdiff.mp h).1⟩
  have h4 := card_le_card h3
  have h5 := card_le_card h2
  rw [card_sdiff_of_subset h2,card_sdiff_of_subset hf] at h4
  rw [card_sdiff_of_subset hf] at h5
  have h6 : (charged F D v).card = (pairStarts (F ∪ D)).card - (pairStarts F).card := by
    rw [charged,card_image_of_injOn (charged_inj F D v),
      card_sdiff_of_subset (pairStarts_mono subset_union_left)]
  have h7 : charged F D v \ J ⊆ D := sdiff_subset.trans (charged_subset F D v)
  rw [card_sdiff_of_subset h7,card_sdiff_of_subset hj]
  omega

/-- The penalized expression is attained, with no gap to the finite
primal problem. An empty family is deliberately excluded. -/
theorem blockCut_exact {F D : Finset ℕ} {n m : ℕ} (hd : Disjoint F D)
    (h : (columnFamily F D n m).Nonempty) (v : ℕ → ℝ) :
    ∃ Z ∈ columnFamily F D n m, ∃ t z : ℝ, 0 ≤ z ∧
      blockCut F D (n - F.card) m v t z = (∑ s ∈ Z, v s) ∧
      (∀ Y ∈ columnFamily F D n m, (∑ s ∈ Y, v s) ≤ ∑ s ∈ Z, v s) ∧
      ∀ a b : ℝ, 0 ≤ b → (∑ s ∈ Z, v s) ≤ blockCut F D (n - F.card) m v a b := by
  obtain ⟨X,hx⟩ := h
  obtain ⟨⟨hu,rfl⟩,hf,hm⟩ := mem_columnFamily.mp hx
  let d := m - (pairStarts F).card
  have hM : (pairStarts F).card + d = m :=
    Nat.add_sub_of_le ((card_le_card (pairStarts_mono hf)).trans hm)
  obtain ⟨J,hj,he,hp⟩ := prune_charges F D v d
  have hr := enough_kept hf hu (hm.trans hM.ge) hj he
  obtain ⟨T,ht,hn,t,hopt⟩ := attained_cutSum v _ _ hr
  obtain ⟨z,hz,hprice⟩ := hp (X.card - F.card) t
  have htd : T ⊆ D := ht.trans sdiff_subset
  have hdis : Disjoint F T := hd.mono_right htd
  have hcnt : (F ∪ T).card = X.card := by
    rw [card_union_of_disjoint hdis,hn,Nat.add_sub_of_le (card_le_card hf)]
  have hmem : F ∪ T ∈ columnFamily F D X.card m := by
    refine mem_columnFamily.mpr ⟨⟨union_subset subset_union_left
      (htd.trans subset_union_right),hcnt⟩,subset_union_left,?_⟩
    have hle := kept_feasible ht
    rw [he] at hle
    omega
  rw [hM,hopt,← sum_union hdis] at hprice
  refine ⟨F ∪ T,hmem,t,z,hz,hprice,?_,?_⟩
  · intro Y hy
    obtain ⟨⟨hy1,hy2⟩,hy3,hy4⟩ := mem_columnFamily.mp hy
    have hy5 := sum_le_blockCut hy3 hd hy1 hy4 v t z hz
    rw [hy2,hprice] at hy5
    exact hy5
  · intro a b hb
    obtain ⟨⟨h1,_⟩,h2,h3⟩ := mem_columnFamily.mp hmem
    have h4 := sum_le_blockCut h2 hd h1 h3 v a b hb
    rwa [hcnt] at h4

/-- The strict price certificate, with a separate feasibility guard,
is necessary and sufficient to rule out an upper allowance by one
scalar lower bound. Equality in the best cut cannot exclude the budget. -/
theorem blockCut_exclusion_iff {F D : Finset ℕ} {n m : ℕ} (hd : Disjoint F D)
    (v : ℕ → ℝ) (L : ℝ) :
    ((columnFamily F D n m).Nonempty →
      ∃ t z : ℝ, 0 ≤ z ∧ blockCut F D (n - F.card) m v t z < L) ↔
      ¬ ∃ Z ∈ columnFamily F D n m, L ≤ ∑ s ∈ Z, v s := by
  constructor
  · rintro h ⟨Z,hz,hl⟩
    obtain ⟨t,z,hz',hcut⟩ := h ⟨Z,hz⟩
    obtain ⟨⟨hu,he⟩,hf,hm⟩ := mem_columnFamily.mp hz
    have hh := sum_le_blockCut hf hd hu hm v t z hz'
    rw [he] at hh
    exact (not_le.mpr hcut) (hl.trans hh)
  · intro h hne
    obtain ⟨Z,hz,t,z,hz',he,_,_⟩ := blockCut_exact hd hne v
    refine ⟨t,z,hz',?_⟩
    rw [he]
    exact lt_of_not_ge fun hl => h ⟨Z,hz,hl⟩

#print axioms blockCut_exact
#print axioms blockCut_exclusion_iff

end RiemannResearch.Analysis.OneOrdinate
