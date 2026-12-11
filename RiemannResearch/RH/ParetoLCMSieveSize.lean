import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Size of the complete sieve expansion

The number of terms in inclusion–exclusion grows more slowly than every
positive power of the product of the earlier integers, uniformly in their
choice. This module states the bound with integer powers and an explicit
constant. It uses no prime number theorem.
-/

namespace RiemannResearch.RH.DivisorLogMesh

open scoped BigOperators

/-- Small integers contribute at most a fixed factor. Every remaining
integer in the finite set is large enough to pay for one factor of R. -/
theorem threshold_pow_card_le_product (s : Finset ℕ) (R : ℕ) (hR : 0 < R)
    (hs : ∀ p ∈ s, 0 < p) : R ^ s.card ≤ R ^ R * ∏ p ∈ s, p := by
  have hfilter : s.filter (fun p => p < R) ⊆ Finset.range R :=
    fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hcard : (s.filter (fun p => p < R)).card ≤ R := by
    simpa using Finset.card_le_card hfilter
  calc
    R ^ s.card = ∏ _p ∈ s, R := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ s, ((if p < R then R else 1) * p) := by
      apply Finset.prod_le_prod'
      intro p hp
      by_cases h : p < R
      · simpa [h] using Nat.le_mul_of_pos_right R (hs p hp)
      · simpa [h] using Nat.le_of_not_gt h
    _ = (∏ p ∈ s, (if p < R then R else 1)) * ∏ p ∈ s, p := Finset.prod_mul_distrib
    _ = R ^ (s.filter (fun p => p < R)).card * ∏ p ∈ s, p := by
      rw [← Finset.prod_filter, Finset.prod_const]
    _ ≤ R ^ R * ∏ p ∈ s, p :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hR hcard)

/-- Taking R=b^k bounds the kth power of b^ω(Q) by an explicit
constant times Q. In particular the CRT rounding cost for any fixed
number of forbidden classes is subpolynomial in Q. -/
theorem prime_sieve_term_count (Q b k : ℕ) (hQ : 0 < Q) (hb : 0 < b) :
    (b ^ Q.primeFactors.card) ^ k ≤ (b^k) ^ (b^k) * Q := by
  have H := threshold_pow_card_le_product Q.primeFactors (b^k) (pow_pos hb k)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
  have hp : (∏ p ∈ Q.primeFactors, p) ≤ Q :=
    Nat.le_of_dvd hQ (Nat.prod_primeFactors_dvd Q)
  calc
    (b ^ Q.primeFactors.card) ^ k = (b^k) ^ Q.primeFactors.card := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (b^k) ^ (b^k) * ∏ p ∈ Q.primeFactors, p := H
    _ ≤ (b^k) ^ (b^k) * Q := Nat.mul_le_mul_left _ hp

end RiemannResearch.RH.DivisorLogMesh
