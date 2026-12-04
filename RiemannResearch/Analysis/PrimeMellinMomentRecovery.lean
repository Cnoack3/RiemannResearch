/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeMellinJumps
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Lagrange

/-!
# Recovering the full finite mark distribution from powers of a single prime

Given two finite lists of weighted marks, testing monomials up to one less than
the cardinality of their union of distinct nodes tests all their Lagrange basis
polynomials. At a zeta ordinate the monomials are precisely the demodulated
jumps of the signed prefix at frequencies k log p. Equal moments therefore
force equality of the weight at each possible mark, including analytic orders.
-/

noncomputable section
open Zeta23 Polynomial
open scoped BigOperators Polynomial
namespace RiemannResearch.Analysis.PrimeMellinMomentRecovery

open PrimeMellinJumps ActualZeroOrdinate

/-- Pair a polynomial with a finite real weighted distribution through its monomial moments. -/
theorem polynomial_pairing {α : Type*} (s : Finset α) (x w : α → ℝ) (P : ℝ[X])
    {d : ℕ} (hd : P.natDegree < d) :
    ∑ i ∈ s, w i * P.eval (x i) =
      ∑ k ∈ Finset.range d, P.coeff k * ∑ i ∈ s, w i * x i ^ k := by
  classical
  simp_rw [Polynomial.eval_eq_sum_range' hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pair_basis {α : Type*} (s : Finset α) (x w : α → ℝ) (nodes : Finset ℝ)
    (hn : ∀ i ∈ s, x i ∈ nodes) {y : ℝ} (hy : y ∈ nodes) :
    ∑ i ∈ s, w i * (Lagrange.basis nodes id y).eval (x i) =
      ∑ i ∈ s, if x i = y then w i else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : x i = y
  · rw [if_pos he, he]
    have hself : (Lagrange.basis nodes (id : ℝ → ℝ) y).eval y = 1 := by
      simpa only [id_eq] using
        Lagrange.eval_basis_self (v := (id : ℝ → ℝ)) Function.injective_id.injOn hy
    rw [hself, mul_one]
  · rw [if_neg he]
    have hz : (Lagrange.basis nodes (id : ℝ → ℝ) y).eval (x i) = 0 := by
      simpa only [id_eq] using
        Lagrange.eval_basis_of_ne (v := (id : ℝ → ℝ)) (s := nodes) (Ne.symm he) (hn i hi)
    rw [hz, mul_zero]

/-- Finite moment uniqueness for two weighted lists, allowing repeated nodes in either list. -/
theorem finite_moments_determine_weights {α β : Type*} (s : Finset α) (t : Finset β)
    (x w : α → ℝ) (z v : β → ℝ) (nodes : Finset ℝ)
    (hx : ∀ i ∈ s, x i ∈ nodes) (hz : ∀ j ∈ t, z j ∈ nodes)
    (hm : ∀ k < nodes.card,
      ∑ i ∈ s, w i * x i ^ k = ∑ j ∈ t, v j * z j ^ k) (y : ℝ) :
    (∑ i ∈ s, if x i = y then w i else 0) =
      ∑ j ∈ t, if z j = y then v j else 0 := by
  classical
  by_cases hy : y ∈ nodes
  · let P : ℝ[X] := Lagrange.basis nodes id y
    have hinj : Set.InjOn (id : ℝ → ℝ) (nodes : Set ℝ) := Function.injective_id.injOn
    have hpos : 0 < nodes.card := Finset.card_pos.mpr ⟨y, hy⟩
    have hd : P.natDegree < nodes.card := by
      rw [show P = Lagrange.basis nodes id y from rfl, Lagrange.natDegree_basis hinj hy]
      omega
    rw [← pair_basis s x w nodes hx hy, ← pair_basis t z v nodes hz hy]
    change (∑ i ∈ s, w i * P.eval (x i)) = ∑ j ∈ t, v j * P.eval (z j)
    rw [polynomial_pairing s x w P hd, polynomial_pairing t z v P hd]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hm k (Finset.mem_range.mp hk)]
  · have hl : (∑ i ∈ s, if x i = y then w i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : x i ≠ y := fun he => hy (he ▸ hx i hi)
      exact if_neg hne
    have hr : (∑ j ∈ t, if z j = y then v j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : z j ≠ y := fun he => hy (he ▸ hz j hj)
      exact if_neg hne
    exact hl.trans hr.symm

/-- A finite candidate matching the required prime-power jumps has the actual multiplicity
at every marked position. The number of required moments counts distinct nodes in the union. -/
theorem matching_prime_jumps_identifies_marks {α : Type*} {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (t u : ℝ) (s : Finset α) (x w : α → ℝ) (nodes : Finset ℝ)
    (hactual : ∀ ρ ∈ ordinateFiber t, mark u ρ ∈ nodes) (hcandidate : ∀ i ∈ s, x i ∈ nodes)
    (hm : ∀ k < nodes.card, jumpMoment A t u k = ∑ i ∈ s, w i * x i ^ k) (y : ℝ) :
    (∑ ρ ∈ ordinateFiber t, if mark u ρ = y then (zeroMult ρ : ℝ) else 0) =
      ∑ i ∈ s, if x i = y then w i else 0 := by
  apply finite_moments_determine_weights (ordinateFiber t) s (mark u)
    (fun ρ => (zeroMult ρ : ℝ)) x w nodes hactual hcandidate _ y
  intro k hk
  rw [← jumpMoment_eq hA hb, hm k hk]

/-- A bound on the two support sizes removes the need to know either support in advance. -/
theorem bounded_moments_determine_weights {α β : Type*} (s : Finset α) (t : Finset β)
    (x w : α → ℝ) (z v : β → ℝ) {M : ℕ} (hs : s.card ≤ M) (ht : t.card ≤ M)
    (hm : ∀ k < 2 * M, ∑ i ∈ s, w i * x i ^ k = ∑ j ∈ t, v j * z j ^ k) (y : ℝ) :
    (∑ i ∈ s, if x i = y then w i else 0) =
      ∑ j ∈ t, if z j = y then v j else 0 := by
  classical
  let nodes := s.image x ∪ t.image z
  have hc : nodes.card ≤ 2*M := calc
    _ ≤ (s.image x).card + (t.image z).card := Finset.card_union_le _ _
    _ ≤ s.card+t.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2*M := by omega
  apply finite_moments_determine_weights s t x w z v nodes
  · exact fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  · exact fun j hj => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
  · exact fun k hk => hm k (hk.trans_le hc)

/-- Zeroth jump, as an integer observation. -/
def fiberOrder (t : ℝ) : ℕ := ∑ ρ ∈ ordinateFiber t, zeroMult ρ

theorem fiberOrder_eq_jumpZero {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (t u : ℝ) :
    (fiberOrder t:ℝ) = jumpMoment A t u 0 := by
  simp [fiberOrder,jumpMoment_eq hA hb]

theorem fiber_card_le_order (t : ℝ) : (ordinateFiber t).card ≤ fiberOrder t := by
  classical
  calc
    _ = ∑ ρ ∈ ordinateFiber t, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun ρ hρ => multiplicity_pos (Finset.mem_filter.mp hρ).1

/-- A known zeroth jump M makes the first 2M moments sufficient for every
candidate with at most M atoms, regardless of their proposed locations. -/
theorem first_twice_order_identifies_marks {α : Type*} {A : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (t u : ℝ) (s : Finset α) (x w : α → ℝ) (hs : s.card ≤ fiberOrder t)
    (hm : ∀ k < 2 * fiberOrder t, jumpMoment A t u k = ∑ i ∈ s, w i * x i ^ k) (y : ℝ) :
    (∑ ρ ∈ ordinateFiber t, if mark u ρ = y then (zeroMult ρ:ℝ) else 0) =
      ∑ i ∈ s, if x i = y then w i else 0 := by
  apply bounded_moments_determine_weights _ _ _ _ _ _ (fiber_card_le_order t) hs
  intro k hk
  rw [← jumpMoment_eq hA hb,hm k hk]

theorem mark_injective_on_fiber {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    Set.InjOn (mark u) (ordinateFiber t : Set ℂ) := by
  classical
  intro ρ hρ σ hσ he
  have himρ : ρ.im = t := (Finset.mem_filter.mp hρ).2
  have himσ : σ.im = t := (Finset.mem_filter.mp hσ).2
  have hm : u * (ρ.re - 1 / 2) = u * (σ.re - 1 / 2) := Real.exp_injective he
  have hr := mul_left_cancel₀ hu hm
  exact Complex.ext (by linarith) (himρ.trans himσ.symm)

/--
info: 'RiemannResearch.Analysis.PrimeMellinMomentRecovery.matching_prime_jumps_identifies_marks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matching_prime_jumps_identifies_marks

end RiemannResearch.Analysis.PrimeMellinMomentRecovery
