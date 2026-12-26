/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinThetaChen
import Mathlib.Data.Nat.Factors
import Mathlib.Data.List.Count
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# A two-threshold Chen weight

Adapted from the switching strategy of Lewulis, Lemma 1.5,
https://arxiv.org/pdf/1601.02873. The second threshold here is 7/24.
The correction for triples with zero small factors is essential.
We count factor occurrences, so the finite inequality includes repeats.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.TwinChenWeight
open TwinThetaChen

def small (x : ℕ) (l : List ℕ) : ℕ :=
  (l.filter (fun r => decide (r ^ 24 ≤ x ^ 7))).length

def cost (x : ℕ) (l : List ℕ) : ℕ :=
  3 * small x l + 7 * (l.length - small x l)

theorem small_le (x : ℕ) (l : List ℕ) : small x l ≤ l.length :=
  List.length_filter_le _ _

theorem factor_product {x : ℕ} (hx : 0 < x) (l : List ℕ)
    (h : ∀ r ∈ l, x ≤ r ^ 8) :
    x ^ cost x l ≤ l.prod ^ 24 ∧
      (small x l < l.length → x ^ cost x l < l.prod ^ 24) := by
  induction l with
  | nil => simp [cost, small]
  | cons r l ih =>
    obtain ⟨hw,hs⟩ := ih (fun p hp => h p (by simp [hp]))
    have hl := small_le x l
    rw [List.prod_cons, mul_pow]
    by_cases hr : r ^ 24 ≤ x ^ 7
    · have he : small x (r :: l) = small x l + 1 := by simp [small, hr]
      have hc : cost x (r :: l) = 3 + cost x l := by
        unfold cost
        rw [he, List.length_cons]
        omega
      have h3 : x ^ 3 ≤ r ^ 24 := by
        have hp := Nat.pow_le_pow_left (h r (by simp)) 3
        rw [← pow_mul] at hp
        exact hp
      rw [hc, pow_add, he, List.length_cons]
      refine ⟨Nat.mul_le_mul h3 hw, fun ht => ?_⟩
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (hs (by omega))
        (by positivity : 0 < x ^ 3)) (Nat.mul_le_mul_right _ h3)
    · have he : small x (r :: l) = small x l := by simp [small, hr]
      have hc : cost x (r :: l) = 7 + cost x l := by
        unfold cost
        rw [he, List.length_cons]
        omega
      rw [hc, pow_add]
      have ht := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hr)
        (by positivity : 0 < x ^ cost x l)) (Nat.mul_le_mul_left _ hw)
      exact ⟨ht.le, fun _ => ht⟩

theorem four_factors {x y : ℕ} (hy : 1 < y) (hyx : y ≤ x)
    (hr : ∀ r ∈ y.primeFactorsList, x ≤ r ^ 8)
    (h4 : 4 ≤ y.primeFactorsList.length) : 2 ≤ small x y.primeFactorsList := by
  by_contra! hn
  have hx : 0 < x := by omega
  have hcost : 24 ≤ cost x y.primeFactorsList := by unfold cost; omega
  have he := (factor_product hx _ hr).2 (by omega)
  rw [Nat.prod_primeFactorsList (by omega : y ≠ 0)] at he
  exact (not_lt.mpr ((Nat.pow_le_pow_left hyx 24).trans
    (Nat.pow_le_pow_right hx hcost))) he

variable (d : ℕ) [Fact d.Prime]

open scoped Classical in
def screened (X : ℕ) : Finset ℕ :=
  ((Ioc X (2 * X)).filter Nat.Prime).filter fun p =>
    p + 2 ≤ 2 * X ∧ (p + 2) % 18480 = 1 ∧ legendreSym d ((p + 2 : ℕ) : ℤ) = -1 ∧
    ∀ r ∈ (p + 2).primeFactorsList, 2 * X ≤ r ^ 8

def triples (X k : ℕ) :=
  (screened d X).filter fun p =>
    (p + 2).primeFactorsList.length = 3 ∧ small (2 * X) (p + 2).primeFactorsList = k

theorem switched_lower (X : ℕ) :
    ((screened d X).card : ℝ) -
      (∑ p ∈ screened d X, (small (2 * X) (p + 2).primeFactorsList : ℝ)) / 2 -
      (triples d X 1).card / 2 - (triples d X 0).card ≤ ((starts d X).card : ℝ) := by
  classical
  let S := screened d X
  let f (p : ℕ) := small (2 * X) (p + 2).primeFactorsList
  let g (p k : ℕ) := (p + 2).primeFactorsList.length = 3 ∧ f p = k
  have hi : (S.filter fun p => p ∈ starts d X) ⊆ starts d X :=
    fun _ h => (mem_filter.mp h).2
  have hcount : ((S.filter fun p => p ∈ starts d X).card : ℝ) ≤ (starts d X).card :=
    by exact_mod_cast card_le_card hi
  refine le_trans ?_ hcount
  have pt (p : ℕ) (hp : p ∈ S) :
      1 - (f p : ℝ) / 2 - (if g p 1 then (1 : ℝ) else 0) / 2 -
        (if g p 0 then (1 : ℝ) else 0) ≤ (if p ∈ starts d X then (1 : ℝ) else 0) := by
    obtain ⟨h,hy,hc,hl,hr⟩ := mem_filter.mp hp
    have hh : (p + 2).primeFactorsList.length ≠ 0 := by
      rw [Ne, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
      omega
    have hn : 0 ≤ (f p : ℝ) := by positivity
    by_cases ht : (p + 2).primeFactorsList.length ≤ 2
    · have hm : p ∈ starts d X := mem_filter.mpr ⟨h,hc,hl,by omega,
        fun r hmem => hy.trans (hr r hmem)⟩
      rw [if_pos hm]
      split_ifs <;> linarith
    by_cases hu : 2 ≤ f p
    · have h2 : (2 : ℝ) ≤ f p := by exact_mod_cast hu
      split_ifs <;> linarith
    have ht3 : (p + 2).primeFactorsList.length = 3 := by
      have h4 := four_factors (by omega : 1 < p + 2) hy hr
      unfold f at hu
      omega
    have hf : f p = 0 ∨ f p = 1 := by omega
    rcases hf with hf | hf <;> simp [g, ht3, hf] <;> split_ifs <;> norm_num
  have he := sum_le_sum pt
  simp only [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one,
    ← sum_filter] at he
  simpa [S, triples, f, g] using he

#print axioms four_factors
#print axioms switched_lower

end RiemannResearch.Analysis.TwinChenWeight
