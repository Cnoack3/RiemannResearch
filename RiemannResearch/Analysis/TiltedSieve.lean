/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted finite sieve for the moving primorial comparison

Source: THEOREM_CATALOG_TILTED_PRIME_ORDINATE_20261222.md, section 5.
Each local event can encode one or several forbidden residue classes.
Intersection errors are needed only through order K, including the
empty intersection. No independence of the actual events is assumed.
-/
noncomputable section
open Finset

namespace RiemannResearch.Analysis.TiltedSieve

variable {ι α : Type*} [DecidableEq ι]

def intersection (rows : Finset α) (bad : ι → α → ℝ) (w : α → ℝ) (T : Finset ι) :=
  ∑ x ∈ rows, w x * ∏ i ∈ T, bad i x

def survivors (rows : Finset α) (bad : ι → α → ℝ) (w : α → ℝ) (P : Finset ι) :=
  ∑ x ∈ rows, w x * ∏ i ∈ P, (1 - bad i x)

def budget (P : Finset ι) (K : ℕ) (E : Finset ι → ℝ) :=
  ∑ T ∈ P.powerset, if T.card ≤ K then E T else 0

def tail (B : ℝ) (K : ℕ) : ℝ := B^K / K.factorial

theorem budget_zero (P : Finset ι) (E : Finset ι → ℝ) : budget P 0 E = E ∅ := by
  simp [budget]

theorem budget_step {P : Finset ι} {i : ι} (hi : i ∉ P) (K : ℕ) (E : Finset ι → ℝ) :
    budget (insert i P) (K+1) E =
      budget P (K+1) E + budget P K (fun T => E (insert i T)) := by
  unfold budget
  rw [sum_powerset_insert hi]
  refine congrArg (_ + ·) (sum_congr rfl fun T hT => ?_)
  have hn : i ∉ T := fun h => hi ((mem_powerset.mp hT) h)
  simp only [card_insert_of_notMem hn, Nat.add_le_add_iff_right]

private theorem power_step {B u : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u) (k : ℕ) :
    B^(k+1) + ((k:ℝ)+1)*u*B^k ≤ (u+B)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hu hB)
    have hp : 0 ≤ ((k:ℝ)+1)*u^2*B^k := by positivity
    simp only [pow_succ, Nat.cast_succ] at h ⊢
    nlinarith only [h,hp]

theorem tail_step {B u : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u) (k : ℕ) :
    tail B (k+1) + u * tail B k ≤ tail (u+B) (k+1) := by
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  simp only [tail, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp
  <;> nlinarith only [power_step hB hu k]

private theorem complement_product (P : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ P, 0 ≤ r i ∧ r i ≤ 1) :
    0 ≤ (∏ i ∈ P, (1-r i)) ∧ (∏ i ∈ P, (1-r i)) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    have hj := hr i (mem_insert_self _ _)
    obtain ⟨h₀,h₁⟩ := ih fun j hj => hr j (mem_insert_of_mem hj)
    rw [prod_insert hi]
    exact ⟨mul_nonneg (sub_nonneg.mpr hj.2) h₀,
      (mul_le_of_le_one_left h₀ (sub_le_self _ hj.1)).trans h₁⟩

theorem survivors_step (rows : Finset α) (bad : ι → α → ℝ) (w : α → ℝ)
    {P : Finset ι} {i : ι} (hi : i ∉ P) :
    survivors rows bad w (insert i P) =
      survivors rows bad w P - survivors rows bad (fun x => w x * bad i x) P := by
  unfold survivors
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_insert hi]
  ring

private theorem order_zero (rows : Finset α) (bad : ι → α → ℝ) (d : ι → ℝ)
    (P : Finset ι) (w : α → ℝ) (N : ℝ) (E : Finset ι → ℝ)
    (hw : ∀ x ∈ rows, 0 ≤ w x) (hN : 0 ≤ N)
    (hb : ∀ i ∈ P, ∀ x ∈ rows, 0 ≤ bad i x ∧ bad i x ≤ 1)
    (hd : ∀ i ∈ P, 0 ≤ d i ∧ d i ≤ 1)
    (he : |intersection rows bad w ∅ - N * ∏ i ∈ (∅ : Finset ι), d i| ≤ E ∅) :
    |survivors rows bad w P - N * ∏ i ∈ P, (1 - d i)| ≤
      budget P 0 E + N * tail (∑ i ∈ P, d i) 0 := by
  simp only [intersection, prod_empty, mul_one] at he
  have he₀ := (abs_nonneg _).trans he
  have hp (x : α) (hx : x ∈ rows) :=
    complement_product P (fun i => bad i x) (fun i hi => hb i hi x hx)
  have hl : 0 ≤ survivors rows bad w P :=
    sum_nonneg fun x hx => mul_nonneg (hw x hx) (hp x hx).1
  have hu : survivors rows bad w P ≤ ∑ x ∈ rows, w x :=
    sum_le_sum fun x hx => mul_le_of_le_one_right (hw x hx) (hp x hx).2
  obtain ⟨h₀,h₁⟩ := complement_product P d hd
  rw [budget_zero, show tail (∑ i ∈ P, d i) 0 = 1 by simp [tail], mul_one, abs_le]
  rw [abs_le] at he
  constructor <;> linarith only [he₀,he.2,hl,hu,mul_nonneg hN h₀,
    mul_le_of_le_one_right hN h₁]

/-- Weighted Bonferroni comparison with the full error on intersections
of order at most K and a single model term B^K/K!. -/
theorem comparison (rows : Finset α) (bad : ι → α → ℝ) (d : ι → ℝ) (P : Finset ι) :
    ∀ (K : ℕ) (w : α → ℝ) (N : ℝ) (E : Finset ι → ℝ),
    (∀ x ∈ rows, 0 ≤ w x) → 0 ≤ N →
    (∀ i ∈ P, ∀ x ∈ rows, 0 ≤ bad i x ∧ bad i x ≤ 1) →
    (∀ i ∈ P, 0 ≤ d i ∧ d i ≤ 1) →
    (∀ T ⊆ P, T.card ≤ K →
      |intersection rows bad w T - N * ∏ i ∈ T, d i| ≤ E T) →
    |survivors rows bad w P - N * ∏ i ∈ P, (1 - d i)| ≤
      budget P K E + N * tail (∑ i ∈ P, d i) K := by
  induction P using Finset.induction_on with
  | empty =>
    intro K w N E hw hN hb hd he
    have h := he ∅ (empty_subset _) (by simp)
    simp only [intersection,prod_empty,mul_one] at h
    simp only [survivors,prod_empty,mul_one,budget,powerset_empty,sum_singleton,
      card_empty,Nat.zero_le,if_true,sum_empty]
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hN (by unfold tail; positivity)))
  | @insert i P hi ih =>
    intro K w N E hw hN hb hd he
    cases K with
    | zero =>
      exact order_zero rows bad d _ w N E hw hN hb hd (he ∅ (empty_subset _) (by simp))
    | succ k =>
      have hdi := (hd i (mem_insert_self _ _)).1
      have hb' : ∀ j ∈ P, ∀ x ∈ rows, 0 ≤ bad j x ∧ bad j x ≤ 1 :=
        fun j hj => hb j (mem_insert_of_mem hj)
      have hd' : ∀ j ∈ P, 0 ≤ d j ∧ d j ≤ 1 :=
        fun j hj => hd j (mem_insert_of_mem hj)
      have h₁ := ih (k+1) w N E hw hN hb' hd'
        (fun T hT hk => he T (hT.trans (subset_insert _ _)) hk)
      have h₂ := ih k (fun x => w x * bad i x) (N * d i) (fun T => E (insert i T))
        (fun x hx => mul_nonneg (hw x hx) (hb i (mem_insert_self _ _) x hx).1)
        (mul_nonneg hN hdi) hb' hd' (by
          intro T hT hk
          have hn : i ∉ T := fun h => hi (hT h)
          have h := he (insert i T) (insert_subset_insert i hT)
            (by rw [card_insert_of_notMem hn]; exact Nat.succ_le_succ hk)
          have hw' : intersection rows bad w (insert i T) =
              intersection rows bad (fun x => w x * bad i x) T := by
            unfold intersection
            exact sum_congr rfl fun x _ => by rw [prod_insert hn, mul_assoc]
          rw [hw',prod_insert hn,← mul_assoc] at h
          exact h)
      have heq : survivors rows bad w (insert i P) - N * ∏ j ∈ insert i P, (1-d j) =
          (survivors rows bad w P - N * ∏ j ∈ P, (1-d j)) -
          (survivors rows bad (fun x => w x * bad i x) P -
            N * d i * ∏ j ∈ P, (1-d j)) := by
        rw [survivors_step rows bad w hi, prod_insert hi]
        ring
      rw [heq, budget_step hi, sum_insert hi]
      refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
      have hB : 0 ≤ ∑ j ∈ P, d j := sum_nonneg fun j hj => (hd' j hj).1
      linarith only [mul_le_mul_of_nonneg_left (tail_step hB hdi k) hN]


/-- Sum of the errors through order K when each intersection of order m
uses at most R^m individual class estimates of size e. -/
theorem budget_le (P : Finset ι) (R : ℝ) (hR : 0 ≤ R) :
    ∀ (K : ℕ) (E : Finset ι → ℝ) (e : ℝ), 0 ≤ e →
    (∀ T ⊆ P, T.card ≤ K → E T ≤ e * R^T.card) →
    budget P K E ≤ e * (1 + R * (P.card : ℝ))^K := by
  induction P using Finset.induction_on with
  | empty =>
    intro K E e he hE
    simpa [budget] using hE ∅ (empty_subset _) (by simp)
  | @insert i P hi ih =>
    intro K E e he hE
    cases K with
    | zero =>
      simpa only [budget_zero, card_empty, pow_zero, mul_one] using
        hE ∅ (empty_subset _) (by simp)
    | succ k =>
      have h₁ := ih (k+1) E e he
        (fun T hT hk => hE T (hT.trans (subset_insert _ _)) hk)
      have h₂ := ih k (fun T => E (insert i T)) (e*R) (mul_nonneg he hR) (by
        intro T hT hk
        have hn : i ∉ T := fun h => hi (hT h)
        have h := hE (insert i T) (insert_subset_insert i hT)
          (by rw [card_insert_of_notMem hn]; exact Nat.succ_le_succ hk)
        rw [card_insert_of_notMem hn, pow_succ', ← mul_assoc] at h
        exact h)
      rw [budget_step hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      refine (add_le_add h₁ h₂).trans ?_
      let A := 1 + R * (P.card : ℝ)
      have hA : 0 ≤ A := by unfold A; positivity
      have hpow := pow_le_pow_left₀ hA (le_add_of_nonneg_right hR) k
      calc
        e * A^(k+1) + e * R * A^k = e * (A + R) * A^k := by ring
        _ ≤ e * (A + R) * (A + R)^k :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg he (add_nonneg hA hR))
        _ = e * (1 + R * ((P.card : ℝ) + 1))^(k+1) := by
          rw [show A + R = 1 + R * ((P.card : ℝ) + 1) by unfold A; ring, pow_succ]
          ring

end RiemannResearch.Analysis.TiltedSieve
