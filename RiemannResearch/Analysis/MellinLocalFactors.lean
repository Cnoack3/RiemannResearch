import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite local densities for the gap two

The special factors at two are displayed explicitly in the pair density
and singular product. The lower bound compares with all integers from three
up to the maximum of the given set. No distribution theorem is used.
-/

noncomputable section
open Finset

namespace RiemannResearch.Analysis.MellinLocalFactors

def single (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)
def conditional (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)
def pair (p : ℕ) : ℝ := 1 - 2 / (p : ℝ)
def singular (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)^2

def V (P : Finset ℕ) := ∏ p ∈ P, single p
def V₁ (P : Finset ℕ) := ∏ p ∈ P.erase 2, conditional p
def V₂ (P : Finset ℕ) := (1/2 : ℝ) * ∏ p ∈ P.erase 2, pair p
def S (P : Finset ℕ) := (2 : ℝ) * ∏ p ∈ P.erase 2, singular p

variable {P : Finset ℕ}

theorem odd_ge_three (hp : ∀ p ∈ P, Nat.Prime p) {p : ℕ} (h : p ∈ P.erase 2) :
    3 ≤ p := by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp h
  have := (hp p hm).two_le
  omega

theorem local_eq {p : ℕ} (h : 3 ≤ p) :
    conditional p = single p * singular p ∧ pair p = single p * conditional p := by
  have hp : 3 ≤ (p : ℝ) := by exact_mod_cast h
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold conditional single singular pair
  constructor <;> field_simp <;> ring

theorem single_prod (h₂ : 2 ∈ P) : V P = 1 / 2 * ∏ p ∈ P.erase 2, single p := by
  rw [V, ← Finset.mul_prod_erase P single h₂]
  norm_num [single]

theorem conditional_eq (hp : ∀ p ∈ P, Nat.Prime p) (h₂ : 2 ∈ P) :
    V₁ P = V P * S P := by
  unfold V₁ S
  rw [single_prod h₂, Finset.prod_congr (rfl : P.erase 2 = P.erase 2)
    (fun p h => (local_eq (odd_ge_three hp h)).1), Finset.prod_mul_distrib]
  ring

theorem pair_eq (hp : ∀ p ∈ P, Nat.Prime p) (h₂ : 2 ∈ P) :
    V₂ P = V P ^ 2 * S P := by
  have he : V₂ P = V P * V₁ P := by
    unfold V₂ V₁
    rw [single_prod h₂, Finset.prod_congr (rfl : P.erase 2 = P.erase 2)
      (fun p h => (local_eq (odd_ge_three hp h)).2), Finset.prod_mul_distrib]
    ring
  rw [he, conditional_eq hp h₂]
  ring

theorem V_pos (hp : ∀ p ∈ P, Nat.Prime p) : 0 < V P := by
  refine Finset.prod_pos fun p hm => ?_
  have h : 1 < (p : ℝ) := by exact_mod_cast (hp p hm).one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : 0 < (p : ℝ))).mpr h)

theorem ratios (hp : ∀ p ∈ P, Nat.Prime p) (h₂ : 2 ∈ P) :
    V₁ P / V P = S P ∧ V₂ P / V P ^ 2 = S P ∧ V₂ P / V P = V₁ P := by
  have h := (V_pos hp).ne'
  rw [conditional_eq hp h₂, pair_eq hp h₂]
  constructor
  · exact mul_div_cancel_left₀ _ h
  constructor
  · exact mul_div_cancel_left₀ _ (pow_ne_zero 2 h)
  · field_simp

theorem singular_bounds {p : ℕ} (hp : 3 ≤ p) :
    0 ≤ singular p ∧ singular p ≤ 1 := by
  have h : 3 ≤ (p : ℝ) := by exact_mod_cast hp
  have ht : 1 ≤ ((p : ℝ) - 1)^2 := by nlinarith
  exact ⟨sub_nonneg.mpr (div_le_self zero_le_one ht),
    sub_le_self _ (by positivity)⟩

theorem telescope (n : ℕ) :
    (∏ p ∈ Finset.Icc 3 (n+2), singular p) =
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num [Finset.Icc_eq_empty_of_lt (by decide : (2 : ℕ) < 3)]
  | succ n ih =>
    have he : Finset.Icc 3 (n.succ + 2) = insert (n+3) (Finset.Icc 3 (n+2)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hx : n+3 ∉ Finset.Icc 3 (n+2) := by simp [Finset.mem_Icc]
    rw [he, Finset.prod_insert hx, ih, singular]
    push_cast
    rw [show (n : ℝ) + 3 - 1 = n + 2 by ring]
    field_simp
    ring

theorem product_mono {A B : Finset ℕ} (hs : A ⊆ B)
    (hb : ∀ p ∈ B, 3 ≤ p) :
    (∏ p ∈ B, singular p) ≤ ∏ p ∈ A, singular p := by
  have aux (T : Finset ℕ) (ht : T ⊆ B) : (∏ p ∈ T, singular p) ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      have hT : T ⊆ B := fun i hi => ht (Finset.mem_insert_of_mem hi)
      have h := singular_bounds (hb p (ht (Finset.mem_insert_self p T)))
      rw [Finset.prod_insert hp]
      exact (mul_le_of_le_one_right h.1 (ih hT)).trans h.2
  rw [← Finset.prod_sdiff hs]
  exact mul_le_of_le_one_left
    (Finset.prod_nonneg fun p h => (singular_bounds (hb p (hs h))).1)
    (aux _ (fun _ hm => (Finset.mem_sdiff.mp hm).1))

theorem S_lower (hp : ∀ p ∈ P, Nat.Prime p) : 1 ≤ S P := by
  let n := P.sup id
  have hsub : P.erase 2 ⊆ Finset.Icc 3 (n+2) := by
    intro p hm
    have hn : p ≤ n := Finset.le_sup (f := id) (Finset.mem_erase.mp hm).2
    exact Finset.mem_Icc.mpr ⟨odd_ge_three hp hm, by omega⟩
  have hm := product_mono hsub fun p h => (Finset.mem_Icc.mp h).1
  rw [telescope] at hm
  refine (show 1 ≤ 2 * (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) from ?_).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))
  field_simp
  linarith

theorem S_upper (hp : ∀ p ∈ P, Nat.Prime p) (h₃ : 3 ∈ P) : S P ≤ 3/2 := by
  have hsub : ({3} : Finset ℕ) ⊆ P.erase 2 :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨by decide, h₃⟩)
  have hm := product_mono hsub fun _ h => odd_ge_three hp h
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  norm_num [singular]

theorem bounds (hp : ∀ p ∈ P, Nat.Prime p) (h₃ : 3 ∈ P) : 1 ≤ S P ∧ S P ≤ 3/2 :=
  ⟨S_lower hp, S_upper hp h₃⟩

theorem density_pos (hp : ∀ p ∈ P, Nat.Prime p) (h₂ : 2 ∈ P) :
    0 < V P ∧ 0 < V₁ P ∧ 0 < V₂ P := by
  have hS := zero_lt_one.trans_le (S_lower hp)
  have hv := V_pos hp
  rw [conditional_eq hp h₂, pair_eq hp h₂]
  exact ⟨hv, mul_pos hv hS, mul_pos (pow_pos hv 2) hS⟩

/-- In particular the result holds at every prime cutoff at least three. -/
theorem cutoff (z : ℕ) (hz : 3 ≤ z) :
    let P := (Finset.range (z+1)).filter Nat.Prime
    V₁ P / V P = S P ∧ V₂ P / V P ^ 2 = S P ∧ 1 ≤ S P ∧ S P ≤ 3/2 := by
  intro P
  have hp : ∀ p ∈ P, Nat.Prime p := fun p h => (Finset.mem_filter.mp h).2
  have h₂ : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
  have h₃ : 3 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
  exact ⟨(ratios hp h₂).1, (ratios hp h₂).2.1, bounds hp h₃⟩

#print axioms cutoff

#print axioms ratios
#print axioms bounds

end RiemannResearch.Analysis.MellinLocalFactors
