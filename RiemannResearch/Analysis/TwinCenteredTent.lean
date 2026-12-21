/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinLiouvilleOddSquare
import RiemannResearch.Analysis.TwinLiouvilleVote
import RiemannResearch.Analysis.TwinLiouvillePowers
import RiemannResearch.Analysis.TwinSieveExcess
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A centered tent on distinct prime divisors at shift two

Take the difference of two first-power charges with u² = zv. On screened
odd composite rows below z²u and z⁵ the full charge counting occurrences
is exactly log(n/z³). The missing copies give a nonnegative tent with a
two-form sieve bound. This controls the positive excess independently.
The lower bound for signed credit remains open.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {p z u v M R : ℕ} {x L : ℝ} {y : ℕ → ℝ}

/-- Only first powers occur in the two inner divisor sums. -/
def centeredTent (z u v : ℕ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  oddSurvivor z y p *
    (1 - (factorCharge v (p+2) - 2 * factorCharge u (p+2)) /
      (Real.log (p+2 : ℕ) - 3 * Real.log z))

private lemma extend_copies (hk : hits z p = 0) (hu : 0 < u) (huv : u ≤ v) :
    occurrenceCharge u (p+2).primeFactorsList - factorCharge u (p+2) =
      ∑ q ∈ band z v, extraCopies q (p+2) * max (Real.log u - Real.log q) 0 := by
  have hs : band z u ⊆ band z v := by
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,hb.trans huv⟩,hp⟩
  rw [occurrenceCharge_survivor hk u, ← sum_subset hs (f := fun q =>
    extraCopies q (p+2) * max (Real.log u - Real.log q) 0) ?_]
  · apply sum_congr rfl
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    rw [max_eq_left (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
      (Nat.cast_le.mpr (mem_Ioc.mp hi).2)))]
  · intro q hq hn
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    have h : u < q := lt_of_not_ge fun h =>
      hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,h⟩,hp⟩)
    rw [max_eq_right (sub_nonpos.mpr (Real.log_le_log (Nat.cast_pos.mpr hu)
      (Nat.cast_le.mpr h.le))),mul_zero]

/-- The exact loss from counting distinct factors instead of occurrences. -/
theorem centeredTent_copies (hk : hits z p = 0) (hu : 0 < u) (huv : u ≤ v)
    (he : Real.log v + Real.log z = 2 * Real.log u) :
    (occurrenceCharge v (p+2).primeFactorsList - factorCharge v (p+2)) -
      2 * (occurrenceCharge u (p+2).primeFactorsList - factorCharge u (p+2)) =
      ∑ q ∈ band z v, extraCopies q (p+2) *
        min (Real.log q - Real.log z) (Real.log v - Real.log q) := by
  rw [occurrenceCharge_survivor hk v, extend_copies hk hu huv,
    Finset.mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  have ht : Real.log v - Real.log q - 2 * max (Real.log u - Real.log q) 0 =
      min (Real.log q - Real.log z) (Real.log v - Real.log q) := by
    rcases le_total (Real.log q) (Real.log u) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),min_eq_left (by linarith only [he,h])]
      linarith
    · rw [max_eq_right (sub_nonpos.mpr h),min_eq_right (by linarith only [he,h])]
      ring
  rw [← ht]
  ring

/-- Exact row identity, including primes, repeated triples and cubes. -/
theorem centeredTent_row (hz : 2 ≤ z) (hzu : z ≤ u) (huv : u ≤ v)
    (he : Real.log v + Real.log z = 2 * Real.log u)
    (h5 : p+2 ≤ z^5) (h2 : p+2 ≤ z^2*u) (hv : v < p+2)
    (hd : 0 < Real.log (p+2 : ℕ) - 3 * Real.log z) (y : ℕ → ℝ) :
    (centeredTent z u v y p - y p * primeBit (p+2)) *
        (Real.log (p+2 : ℕ) - 3 * Real.log z) =
      ∑ q ∈ band z v, oddSurvivor z y p * extraCopies q (p+2) *
        min (Real.log q - Real.log z) (Real.log v - Real.log q) := by
  have hu : 0 < u := by omega
  by_cases hk : hits z p = 0 ∧ (p+2).primeFactorsList.length % 2 = 1
  · simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← centeredTent_copies hk.1 hu huv he]
    have ho : occurrenceCharge v (p+2).primeFactorsList -
        2 * occurrenceCharge u (p+2).primeFactorsList =
        (1 - primeBit (p+2)) * (Real.log (p+2 : ℕ) - 3 * Real.log z) := by
      by_cases hc : (p+2).Prime
      · have hzero (b : ℕ) (hb : 0 < b) (hb' : b ≤ v) :
            occurrenceCharge b (p+2).primeFactorsList = 0 := by
          have hh := Real.log_le_log (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr (hb'.trans hv.le))
          simp only [Nat.cast_add,Nat.cast_ofNat] at hh
          simp [Nat.primeFactorsList_prime hc,occurrenceCharge,max_eq_right (sub_nonpos.mpr hh)]
        rw [primeBit,if_pos hc,hzero v (hu.trans_le huv) le_rfl,hzero u hu huv]
        ring
      · rw [primeBit,if_neg hc,(occurrenceCharge_triple hz h5 h2 hk.1 hc hk.2).2,
          (occurrenceCharge_triple hz h5 (h2.trans (Nat.mul_le_mul_left _ huv)) hk.1 hc hk.2).2]
        linarith
    rw [centeredTent,oddSurvivor,if_pos hk,sub_mul,mul_assoc (y p) (1 - _),
      sub_mul,one_mul,div_mul_cancel₀ _ hd.ne']
    linear_combination -y p * ho
  · have hc : ¬ (p+2).Prime := by
      intro h
      exact hk ⟨hits_zero (by omega : z < p+2) h,by simp [Nat.primeFactorsList_prime h]⟩
    simp [centeredTent,oddSurvivor,hk,primeBit,hc]

/-- Uniform positive excess bound with no twin-count hypothesis. -/
theorem centeredTent_cost {D : ℕ} (hr : 2 ≤ R) (hrz : R ≤ z)
    (hzu : z ≤ u) (huv : u ≤ v) (hv : v = z * 2^D)
    (he : Real.log v + Real.log z = 2 * Real.log u)
    (h5 : M ≤ z^5) (h2 : M ≤ z^2*u) (hL : 0 < L)
    (hn : ∀ p ∈ primeRows x, v < p+2 ∧ p+2 ≤ M ∧ L ≤ Real.log (p+2 : ℕ) - 3 * Real.log z)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    L * cost x (centeredTent z u v y) ≤
      Real.log 2 * Real.log 4 / Real.log z *
        (4 * ((M : ℝ) * (squareSieveLoss R z + 1 / z)) / z) := by
  let f := fun q => ∑ p ∈ primeRows x, oddSurvivor z y p * extraCopies q (p+2)
  have hb := band_tent_bound (hr.trans hrz) hv f
    (A := (M : ℝ) * (squareSieveLoss R z + 1 / z)) (B := 0)
    (by unfold squareSieveLoss; positivity) le_rfl
    (fun q hq => by
      obtain ⟨hi,hqp⟩ := mem_filter.mp hq
      rw [add_zero]
      exact oddSquareRows_copies hr hrz hqp (mem_Ioc.mp hi).1 (fun p hp => (hn p hp).2.1) hy)
  rw [mul_zero,zero_mul,add_zero] at hb
  refine le_trans ?_ hb
  unfold f
  simp_rw [Finset.sum_mul]
  rw [sum_comm (s := band z v),cost,Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hvp,hM,hl⟩ := hn p hp
  have hd := hL.trans_le hl
  have hnn : 0 ≤ ∑ q ∈ band z v, oddSurvivor z y p * extraCopies q (p+2) *
      min (Real.log q - Real.log z) (Real.log v - Real.log q) := by
    apply sum_nonneg
    intro q hq
    obtain ⟨hi,hqp⟩ := mem_filter.mp hq
    obtain ⟨ha,hb'⟩ := mem_Ioc.mp hi
    have h0 : 0 ≤ oddSurvivor z y p := by
      unfold oddSurvivor
      split
      · exact (hy p hp).1
      · exact le_rfl
    exact mul_nonneg (mul_nonneg h0 (Nat.cast_nonneg _))
      (le_min (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega))
        (Nat.cast_le.mpr ha.le))) (sub_nonneg.mpr
          (Real.log_le_log (Nat.cast_pos.mpr hqp.pos) (Nat.cast_le.mpr hb'))))
  rw [excess]
  rcases le_total (centeredTent z u v y p - primeBit (p+2)) 0 with h|h
  · rw [max_eq_right h,mul_zero]
    exact hnn
  rw [max_eq_left h,mul_comm L,← centeredTent_row (hr.trans hrz) hzu huv he
    (hM.trans h5) (hM.trans h2) hvp hd y]
  have hbit : 0 ≤ primeBit (p+2) := by unfold primeBit; split <;> norm_num
  exact (mul_le_mul_of_nonneg_left hl h).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left
      (mul_le_of_le_one_left hbit (hy p hp).2) _) hd.le)

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.centeredTent_copies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centeredTent_copies

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.centeredTent_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centeredTent_row

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.centeredTent_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centeredTent_cost

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
