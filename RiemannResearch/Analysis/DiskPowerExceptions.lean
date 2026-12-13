import RiemannResearch.Analysis.DiskPowerDetection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The cost of discarding arbitrary powers

A one-sided bound on the real power sum may fail at any set E of indices.
In the modulated disk inequality each discarded entry costs at most the
cardinality of the family. This estimates how many peaks must survive.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.DiskPowerDetection

/-- At most L repetitions of each nonnegative entry. -/
theorem triangle_le_sum (L : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    triangle L f ≤ (L : ℝ) * ∑ m ∈ Finset.Icc 1 L, f m := by
  calc
    _ ≤ ∑ _j ∈ Finset.range L, ∑ m ∈ Finset.Icc 1 L, f m := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hl := Finset.mem_range.mp hj
      calc
        _ = ∑ m ∈ (Finset.range j).image Nat.succ, f m :=
          (Finset.sum_image (f := f) (fun _ _ _ _ h => Nat.succ.inj h)).symm
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun m _ _ => hf m)
          intro m hm
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
          have := Finset.mem_range.mp hi
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable {ι : Type*} [Fintype ι]

/-- Retain the signed contribution from the complement before bounding
it by a common modulus. -/
theorem complement_split (s : Finset ι) (z : ι → ℂ) (m : ℕ) [DecidableEq ι] :
    (∑ j : ↥s, (z j ^ m).re) + (∑ j ∈ sᶜ, (z j ^ m).re) = ∑ j, (z j ^ m).re := by
  have h : (∑ j : ↥s, (z j ^ m).re) = ∑ j ∈ s, (z j ^ m).re :=
    Finset.sum_attach s (fun j => (z j ^ m).re)
  rw [h, Finset.sum_add_sum_compl]

theorem subset_sum_le (s : Finset ι) (z : ι → ℂ) (m : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hs : ∀ j, j ∉ s → ‖z j ^ m‖ ≤ r) :
    (∑ j : ↥s, (z j ^ m).re) ≤ (∑ j, (z j ^ m).re) + Fintype.card ι * r := by
  classical
  have hb : -(Fintype.card ι * r) ≤ ∑ j ∈ sᶜ, (z j ^ m).re := by
    calc
      _ ≤ -(((sᶜ : Finset ι).card : ℝ) * r) := neg_le_neg (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_univ _)) hr)
      _ = ∑ _j ∈ sᶜ, -r := by rw [Finset.sum_const, nsmul_eq_mul, mul_neg]
      _ ≤ _ := Finset.sum_le_sum fun j hj => (abs_le.mp
        ((Complex.abs_re_le_norm _).trans (hs j (Finset.mem_compl.mp hj)))).1
  linarith only [hb, complement_split s z m]

/-- If outside E all positive powers below L cost at most 1/16, then
L ≤ 8 N (1 + 2 |E|). The indices in E have no sign restriction. -/
theorem exceptional_power_budget (L : ℕ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (i : ι) (hi : ‖z i‖ = 1) (E : Finset ℕ)
    (h : ∀ m : ℕ, 0 < m → m < L → m ∉ E → (∑ j, (z j ^ m).re) ≤ 1 / 16) :
    (L : ℝ) ≤ 8 * Fintype.card ι * (1 + 2 * (E.card : ℝ)) := by
  by_cases hL : L = 0
  · rw [hL,Nat.cast_zero]
    positivity
  let N : ℝ := Fintype.card ι
  let f : ℕ → ℝ := fun m => if m ∈ E then N else 0
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hf (m : ℕ) : 0 ≤ f m := by
    unfold f
    split
    · exact hn
    · exact le_rfl
  have hb (m : ℕ) (hm : 0 < m) (hl : m < L) :
      (∑ j, (z j ^ m).re) ≤ 1 / 16 + f m := by
    by_cases he : m ∈ E
    · have hsum : (∑ j, (z j ^ m).re) ≤ ∑ _j : ι, (1:ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz j)))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
      rw [show f m = N from if_pos he]
      exact hsum.trans (le_add_of_nonneg_left (by norm_num))
    · rw [show f m = 0 from if_neg he, add_zero]
      exact h m hm hl he
  have he := envelope_cost L z hz i hi (fun m => 1/16 + f m)
    (fun m => add_nonneg (by norm_num) (hf m)) hb
  have hsum : (∑ m ∈ Finset.Icc 1 L, f m) ≤ (E.card : ℝ) * N := by
    rw [show (∑ m ∈ Finset.Icc 1 L, f m) =
      ∑ m ∈ (Finset.Icc 1 L).filter (fun m => m ∈ E), N by rw [Finset.sum_filter]]
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (fun m hm => (Finset.mem_filter.mp hm).2))) hn
  have ht := triangle_le_sum L (fun m => 1/16 + f m)
    (fun m => add_nonneg (by norm_num) (hf m))
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,
    nsmul_eq_mul] at ht
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
  apply le_of_mul_le_mul_left _ hp
  unfold N at hsum
  linarith only [he,ht,mul_le_mul_of_nonneg_left hsum hp.le]

#print axioms exceptional_power_budget

end RiemannResearch.Analysis.DiskPowerDetection
