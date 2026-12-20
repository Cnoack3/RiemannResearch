/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSquareMask
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Data.Nat.Squarefree

/-!
# Discrete logarithmic thresholds and congruence masks

Source: the user's perfect-square mask and mod-eight alternative. The only
threshold condition needed here is that the cube of every prime above t
exceeds the partner. This allows rounding down to the last eligible prime.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {x : ℝ} {z t u p : ℕ} {L : ℝ} {y : ℕ → ℝ}

/-- If all prime divisors exceed t, the cube test leaves only primes,
distinct semiprimes or a pure prime square. The last is vetoed by the weight. -/
theorem logVote_excess_zero_of_prime_cubes (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hsize : ∀ q : ℕ, q.Prime → t < q → p + 2 < q ^ 3)
    (hy : 0 ≤ y p ∧ y p ≤ 1)
    (hveto : ∀ q : ℕ, q.Prime → t < q → p + 2 = q * q → y p = 0) :
    excess (logVote z u L y) p = 0 := by
  suffices hv : logVote z u L y p ≤ primeBit (p + 2) by
    exact max_eq_right (sub_nonpos.mpr hv)
  have hb : 0 ≤ primeBit (p + 2) := by unfold primeBit; split <;> norm_num
  by_cases hz : hits z p = 0
  swap
  · simpa [logVote, hz] using hb
  rw [logVote, if_pos hz]
  by_cases hp : (p + 2).Prime
  · have hw : logReading u L y p ≤ 1 :=
      (mul_le_of_le_one_right hy.1
        (sub_le_self _ (div_nonneg (charge_nonneg _ _) hL.le))).trans hy.2
    rw [primeBit, if_pos hp, moebius_apply_prime hp]
    push_cast
    linarith only [hw]
  by_cases hl : factorCharge u (p + 2) < L
  · have large : ∀ q : ℕ, q.Prime → q ∣ p + 2 → t < q :=
      fun _ hq hd => factorCharge_deficit_rough hu htL hl hq hd
    have hmin := Nat.minFac_prime (show p + 2 ≠ 1 by omega)
    have hcube := hsize _ hmin (large _ hmin (Nat.minFac_dvd _))
    rcases moebius_eq_or (p + 2) with hm | hm | hm
    · have hs : ¬ Squarefree (p + 2) :=
        fun h => moebius_ne_zero_iff_squarefree.mpr h hm
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨q, hq, hd⟩ := hs
      have hqd := (dvd_mul_right q q).trans hd
      obtain ⟨k, he⟩ := hd
      have hk : k = 1 := by
        by_contra hk
        have hk0 : 0 < k := by
          by_contra! hk0
          rw [show k = 0 by omega, mul_zero] at he
          omega
        have ha := Nat.minFac_le_of_dvd hq.two_le hqd
        have hk' : k ∣ p + 2 := ⟨q * q, he.trans (mul_comm _ _)⟩
        have hb' := Nat.minFac_le_of_dvd (show 2 ≤ k by omega) hk'
        apply (not_le_of_gt hcube)
        rw [pow_succ, pow_two]
        exact (Nat.mul_le_mul (Nat.mul_le_mul ha ha) hb').trans_eq he.symm
      have hv := hveto q hq (large q hq hqd) (by simpa [hk] using he)
      simpa [logReading, hv] using hb
    · simpa [hm] using hb
    · exact False.elim ((not_le_of_gt hcube)
        (Nat.minFac_cube_le_of_moebius_neg (by omega) hp hm))
  · have hs : logReading u L y p ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hy.1 (sub_nonpos.mpr
        ((le_div_iff₀ hL).mpr (by rw [one_mul]; exact le_of_not_gt hl)))
    have hmu : 0 ≤ 1 - (μ (p + 2) : ℝ) := by
      rcases moebius_eq_or (p + 2) with h | h | h <;> norm_num [h]
    exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs hmu)
      (by norm_num : (0 : ℝ) ≤ 2)).trans hb

/-- The largest prime q with q³ ≤ M can serve as t for a uniform bound M.
This result needs no separate three-logarithm hypothesis. -/
theorem squareMask_cost_zero_of_prime_cubes
    (hu : 0 < u) (hL : 0 < L) (htL : L ≤ Real.log u - Real.log t)
    (hsize : ∀ p ∈ primeRows x, ∀ q : ℕ, q.Prime → t < q → p + 2 < q ^ 3)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (logVote z u L (squareMask y)) = 0 := by
  unfold cost
  apply sum_eq_zero
  intro p hp
  apply logVote_excess_zero_of_prime_cubes hu hL htL (hsize p hp) (squareMask_bounds (hy p hp))
  intro q _ _ he
  have hs : ∃ a : ℕ, p + 2 = a * a := ⟨q, he⟩
  simp [squareMask, hs]

private theorem cube_not_square {q : ℕ} (hq : q.Prime) (he : p + 2 = q ^ 3) :
    ¬ ∃ a : ℕ, p + 2 = a * a := by
  rintro ⟨a, ha⟩
  have hqa : q ∣ a * a := by
    rw [← ha, he]
    exact dvd_pow_self q (by decide)
  obtain ⟨k, hk⟩ := (hq.dvd_mul.mp hqa).elim id id
  have hkq : q = k * k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq.pos hq.pos)
    calc
      q * q * q = p + 2 := by rw [he]; ring
      _ = q * q * (k * k) := by rw [ha, hk]; ring
  rcases hq.eq_one_or_self_of_dvd k ⟨k, hkq⟩ with h | h
  · rw [h, one_mul] at hkq
    exact hq.ne_one hkq
  · rw [h] at hkq
    nlinarith [hq.two_le]

/-- On a surviving pure prime cube the square mask fails precisely above
the one-factor logarithmic endpoint. This theorem does not require p prime. -/
theorem squareMask_cube_excess_iff {q : ℕ} (hq : q.Prime) (he : p + 2 = q ^ 3)
    (hz : z < q) (hL : 0 < L) (hy : 0 < y p) :
    0 < excess (logVote z u L (squareMask y)) p ↔ Real.log u - Real.log q < L := by
  have only_q (a : ℕ) (ha : a.Prime) (hd : a ∣ p + 2) : a = q := by
    rw [he] at hd
    exact (hq.eq_one_or_self_of_dvd a (ha.dvd_of_dvd_pow hd)).resolve_left ha.ne_one
  have hk : hits z p = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a h
    obtain ⟨hi, ha, hd⟩ := mem_filter.mp h
    exact (not_le_of_gt hz) ((only_q a ha hd) ▸ (mem_Icc.mp hi).2)
  have hm : μ (p + 2) = 0 := by
    rw [he, moebius_apply_prime_pow hq (by decide : (3 : ℕ) ≠ 0)]
    norm_num
  have hc : ¬ (p + 2).Prime := by
    intro h
    rw [moebius_apply_prime h] at hm
    norm_num at hm
  have hv : squareMask y p = y p := by simp [squareMask, cube_not_square hq he]
  have hcharge : factorCharge u (p + 2) < L ↔ Real.log u - Real.log q < L := by
    by_cases hqu : q ≤ u
    · have hs : ((band 1 u).filter fun a => a ∣ p + 2) = {q} := by
        ext a
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨ha, hd⟩
          exact only_q a (mem_filter.mp ha).2 hd
        · rintro rfl
          exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt, hqu⟩, hq⟩,
            by rw [he]; exact dvd_pow_self _ (by decide)⟩
      rw [factorCharge, hs, sum_singleton]
    · have hs : ((band 1 u).filter fun a => a ∣ p + 2) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a h
        obtain ⟨hi, hd⟩ := mem_filter.mp h
        obtain ⟨hi, ha⟩ := mem_filter.mp hi
        exact hqu ((only_q a ha hd) ▸ (mem_Ioc.mp hi).2)
      have hlog : Real.log u ≤ Real.log q := by
        by_cases hu : u = 0
        · rw [hu, Nat.cast_zero, Real.log_zero]
          exact Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
        exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu))
          (Nat.cast_le.mpr (le_of_not_ge hqu))
      rw [factorCharge, hs, sum_empty]
      exact iff_of_true hL (by linarith only [hL, hlog])
  simp only [excess, primeBit, if_neg hc, sub_zero, logVote, if_pos hk,
    logReading, hv, hm, Int.cast_zero, mul_one, lt_max_iff, lt_self_iff_false, or_false]
  rw [div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    mul_pos_iff_of_pos_left hy, sub_pos, div_lt_one hL]
  exact hcharge

/-- Delete the single residue class seven modulo eight. -/
def modEightMask (y : ℕ → ℝ) (p : ℕ) : ℝ := if p % 8 = 7 then 0 else y p

private theorem square_residue_eight {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (he : p + 2 = q * q) : p % 8 = 7 := by
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hres : (p + 2) % 8 = 1 := by
    rw [he, Nat.mul_mod]
    rcases (show q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 by omega) with
      h | h | h | h <;> rw [h] <;> decide
  omega

theorem modEightMask_cost_zero
    (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L) (htL : L ≤ Real.log u - Real.log t)
    (hsize : ∀ p ∈ primeRows x, ∀ q : ℕ, q.Prime → t < q → p + 2 < q ^ 3)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (logVote z u L (modEightMask y)) = 0 := by
  unfold cost
  apply sum_eq_zero
  intro p hp
  apply logVote_excess_zero_of_prime_cubes hu hL htL (hsize p hp)
  · unfold modEightMask
    split
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hy p hp
  · intro q hq hqt he
    exact if_pos (square_residue_eight hq (ht.trans_lt hqt) he)

/-- A genuine twin removed by the congruence-only rule. -/
theorem modEightMask_loses_twin :
    Nat.Prime 71 ∧ Nat.Prime (71 + 2) ∧ modEightMask (fun _ => 1) 71 = 0 ∧
      squareMask (fun _ => 1) 71 = 1 := by
  have h : Nat.Prime (71 + 2) := by decide
  exact ⟨by decide, h, if_pos (by decide), squareMask_prime _ h⟩

/-- Keep the row if at least one modulus rules out a square partner. -/
def residueMask (mods : Finset ℕ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if ∀ r ∈ mods, ∃ a ∈ range r, (p + 2) % r = (a * a) % r then 0 else y p

theorem residueMask_cost_zero (mods : Finset ℕ) (hmods : ∀ r ∈ mods, 0 < r)
    (hu : 0 < u) (hL : 0 < L) (htL : L ≤ Real.log u - Real.log t)
    (hsize : ∀ p ∈ primeRows x, ∀ q : ℕ, q.Prime → t < q → p + 2 < q ^ 3)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (logVote z u L (residueMask mods y)) = 0 := by
  unfold cost
  apply sum_eq_zero
  intro p hp
  apply logVote_excess_zero_of_prime_cubes hu hL htL (hsize p hp)
  · unfold residueMask
    split
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hy p hp
  · intro q _ _ he
    apply if_pos
    intro r hr
    exact ⟨q % r, mem_range.mpr (Nat.mod_lt q (hmods r hr)), by rw [he, Nat.mul_mod q q]⟩

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMask_cube_excess_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMask_cube_excess_iff

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_excess_zero_of_prime_cubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_excess_zero_of_prime_cubes

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMask_cost_zero_of_prime_cubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMask_cost_zero_of_prime_cubes

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.modEightMask_cost_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modEightMask_cost_zero

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.modEightMask_loses_twin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modEightMask_loses_twin

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.residueMask_cost_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms residueMask_cost_zero

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
