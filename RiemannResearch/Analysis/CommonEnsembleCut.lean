/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CommonOverlap
import RiemannResearch.Analysis.CommonOrdinateGram
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Signed common-ensemble separation

Source: common ensemble handoff, sections 3 to 6. The oscillation test
compares competitors at fixed size after removing their shared sites.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace RiemannResearch.Analysis.OneOrdinate.Common
open Zeta23 ActualZeroOrdinate

def residual (T : ℝ) (A : Finset ℕ) (s : ℕ) :=
  score T A s - if s ∈ A then (1:ℝ) else 0

theorem shifted_cross_exact (T : ℝ) (A B : Finset ℕ) :
    cross T A B = ((B ∩ A).card : ℝ) + ∑ s ∈ B, residual T A s := by
  unfold cross residual
  rw [sum_sub_distrib,sum_boole,filter_mem_eq_inter]
  ring

theorem residual_eq {T : ℝ} (hn : 0 < Ncount 0 T) (A : Finset ℕ) (s : ℕ) :
    residual T A s = ∑ r ∈ A.erase s, entry T r s := by
  unfold residual score
  by_cases h : s ∈ A
  · rw [if_pos h,← add_sum_erase A (fun r => entry T r s) h,entry_self hn]
    ring
  · rw [if_neg h,sub_zero,erase_eq_of_notMem h]

/-- The price witnesses may depend on the collision allowance. -/
def separates (T : ℝ) (U A B : Finset ℕ) (b : ℕ) : Prop :=
  (family U A B.card b).Nonempty →
    ∃ t z : ℝ, 0 ≤ z ∧ price U A B.card b (score T A) t z < cross T A B

theorem separates_iff (T : ℝ) (U A B : Finset ℕ) (b : ℕ) :
    separates T U A B b ↔ ∀ Y ∈ family U A B.card b, cross T A Y < cross T A B :=
  price_exclusion_iff _ _ _ _ _ _

theorem overlap_of_separation {T : ℝ} {U A B : Finset ℕ} {b : ℕ}
    (hb : B ⊆ U) (h : separates T U A B b) : b < (B ∩ A).card := by
  by_contra! hn
  exact lt_irrefl _ ((separates_iff ..).mp h B (mem_family.mpr ⟨⟨hb,rfl⟩,hn⟩))

/-- Compare the observed support with one competitor. A common offset
in the off-diagonal score cancels exactly at equal cardinality. -/
theorem exchange {T : ℝ} {U A B Y : Finset ℕ} (hb : B ⊆ U) (hy : Y ⊆ U)
    (hk : Y.card = B.card) {c d : ℝ}
    (h : ∀ s ∈ U, c ≤ residual T A s ∧ residual T A s ≤ c + d) :
    cross T A Y - cross T A B ≤
      ((Y ∩ A).card : ℝ) - (B ∩ A).card + (Y \ B).card*d := by
  let v := residual T A
  have hd : (Y \ B).card = (B \ Y).card := by
    have h1 := card_sdiff_add_card_inter Y B
    have h2 := card_sdiff_add_card_inter B Y
    rw [inter_comm B Y] at h2
    omega
  have hu : (∑ s ∈ Y \ B, v s) ≤ (Y \ B).card*(c+d) := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := Y \ B) (f := v) (g := fun _ => c+d)
        (fun s hs => (h s (hy (mem_sdiff.mp hs).1)).2))
  have hl : (Y \ B).card*c ≤ ∑ s ∈ B \ Y, v s := by
    rw [hd]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := B \ Y) (f := fun _ => c) (g := v)
        (fun s hs => (h s (hb (mem_sdiff.mp hs).1)).1))
  have he : (∑ s ∈ Y \ B, v s) - (∑ s ∈ B \ Y, v s) =
      (∑ s ∈ Y, v s) - ∑ s ∈ B, v s := by
    have hs (D E : Finset ℕ) : D \ E = D \ (D ∩ E) := by
      ext i
      by_cases hi : i ∈ D <;> simp [hi]
    rw [hs Y B,hs B Y,sum_sdiff_eq_sub inter_subset_left,
      sum_sdiff_eq_sub inter_subset_left,inter_comm B Y]
    ring
  rw [shifted_cross_exact,shifted_cross_exact]
  unfold v at hu hl he
  linarith only [hu,hl,he]

theorem oscillation_test {T : ℝ} {U A B : Finset ℕ} (hb : B ⊆ U)
    {c d : ℝ} (hd : 0 ≤ d)
    (h : ∀ s ∈ U, c ≤ residual T A s ∧ residual T A s ≤ c + d)
    (hs : (min B.card (U \ B).card : ℕ) * d < 1) (b : ℕ) :
    separates T U A B b ↔ b < (B ∩ A).card := by
  refine ⟨overlap_of_separation hb,fun hi => (separates_iff ..).mpr ?_⟩
  intro Y hy
  obtain ⟨⟨hu,hk⟩,hm⟩ := mem_family.mp hy
  have hsub : Y \ B ⊆ U \ B := fun _ h' => mem_sdiff.mpr
    ⟨hu (mem_sdiff.mp h').1,(mem_sdiff.mp h').2⟩
  have hcard : (Y \ B).card ≤ min B.card (U \ B).card :=
    le_min ((card_le_card sdiff_subset).trans hk.le) (card_le_card hsub)
  have hgap : ((Y ∩ A).card : ℝ) + 1 ≤ (B ∩ A).card := by
    exact_mod_cast (show (Y ∩ A).card + 1 ≤ (B ∩ A).card by omega)
  have he : ((Y \ B).card:ℝ)*d < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hd) hs
  linarith only [exchange hb hu hk h,hgap,he]

def Small (T : ℝ) (U : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ r ∈ U, ∀ s ∈ U, r ≠ s → |entry T r s| ≤ δ

theorem residual_bound {T δ : ℝ} {A U : Finset ℕ} (ha : A ⊆ U)
    (hn : 0 < Ncount 0 T) (hδ : Small T U δ) {s : ℕ} (hs : s ∈ U) :
    |residual T A s| ≤ ((A.card : ℝ) - if s ∈ A then 1 else 0) * δ := by
  rw [residual_eq hn]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ A.erase s, δ :=
      sum_le_sum fun r hr => hδ r (ha (mem_erase.mp hr).2) s hs (mem_erase.mp hr).1
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      by_cases h : s ∈ A
      · rw [if_pos h,card_erase_of_mem h,Nat.cast_sub (card_pos.mpr ⟨s,h⟩),Nat.cast_one]
      · rw [if_neg h,erase_eq_of_notMem h,sub_zero]

theorem cross_error {T δ : ℝ} {A B U : Finset ℕ} (ha : A ⊆ U) (hb : B ⊆ U)
    (hn : 0 < Ncount 0 T) (hδ : Small T U δ) :
    |cross T A B - (B ∩ A).card| ≤
      ((A.card:ℝ)*B.card - (B ∩ A).card)*δ := by
  rw [shifted_cross_exact,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun s hs => residual_bound ha hn hδ (hb hs)).trans ?_
  rw [← sum_mul,sum_sub_distrib,sum_boole,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The factor is the smaller of the selected and unselected populations. -/
theorem cross_gt_iff_overlap {T δ : ℝ} {A B U : Finset ℕ} (ha : A ⊆ U) (hb : B ⊆ U)
    (hn : 0 < Ncount 0 T) (hd : 0 ≤ δ) (hδ : Small T U δ)
    (hl : 2*(A.card:ℝ)*↑(min B.card (U \ B).card)*δ < 1) (b : ℕ) :
    separates T U A B b ↔ b < (B ∩ A).card := by
  apply oscillation_test hb (c := -(A.card:ℝ)*δ) (d := 2*A.card*δ) (by positivity)
  · intro s hs
    have h := abs_le.mp (residual_bound ha hn hδ hs)
    split at h <;> constructor <;> linarith
  · linarith only [hl]

theorem eventually_small (rh : RiemannHypothesis) (U : Finset ℕ)
    (hu : ∀ r ∈ U, 0 < r) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, Small T U δ := by
  unfold Small
  apply (Finset.eventually_all U).mpr
  intro r hr
  apply (Finset.eventually_all U).mpr
  intro s hs
  rcases lt_trichotomy s r with h|h|h
  · have hh := (entry_limit_of_lt rh (hu s hs) h).abs
    rw [abs_zero] at hh
    exact (hh.eventually (gt_mem_nhds hd)).mono fun _ ht _ => ht.le
  · exact Eventually.of_forall fun _ hn => (hn h.symm).elim
  · have hh := (entry_limit_of_lt rh (hu r hr) h).abs
    rw [abs_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds hd)] with T ht
    intro _
    rw [entry_symm]
    exact ht.le

/-- One common height works for all support pairs and budgets. -/
theorem all_tests {T δ : ℝ} {U : Finset ℕ} (hn : 0 < Ncount 0 T) (hd : 0 ≤ δ)
    (hδ : Small T U δ) (hs : 2*(U.card:ℝ)*U.card*δ < 1) :
    ∀ A ⊆ U, ∀ B ⊆ U, ∀ b : ℕ, separates T U A B b ↔ b < (B ∩ A).card := by
  intro A ha B hb b
  apply cross_gt_iff_overlap ha hb hn hd hδ _ b
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hd) hs
  have h1 : (A.card:ℝ) ≤ U.card := by exact_mod_cast card_le_card ha
  have h2 : (↑(min B.card (U \ B).card):ℝ) ≤ U.card := by
    exact_mod_cast (min_le_left B.card (U \ B).card).trans (card_le_card hb)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
    (by positivity) (by positivity)

theorem eventually_common_cutoff_of_RH (rh : RiemannHypothesis) (U : Finset ℕ)
    (hu : ∀ r ∈ U, 0 < r) :
    ∀ᶠ T : ℝ in atTop, ∀ A ⊆ U, ∀ B ⊆ U, ∀ b : ℕ,
      separates T U A B b ↔ b < (B ∩ A).card := by
  let δ : ℝ := 1/(2*(U.card:ℝ)*U.card + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hs : 2*(U.card:ℝ)*U.card*δ < 1 := by
    unfold δ
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [eventually_count_pos,eventually_small rh U hu hd] with T hn hδ
  exact all_tests hn hd.le hδ hs

#print axioms cross_gt_iff_overlap
#print axioms eventually_common_cutoff_of_RH

end RiemannResearch.Analysis.OneOrdinate.Common
