/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSquareMask
import RiemannResearch.Analysis.TwinSquareMaskExpansion
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinSieveExcess
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.TwinMobiusRate
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# One-sided loss from masking shifted squares

TwinSquareMask.md, sections 5 and 8, motivates the exact signed balance.
Only positive contributions lost to the mask require an upper bound.
In the cubic range these come from prime roots strictly above t.
No estimate of positive signed credit is assumed.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {x L : ℝ} {z u t B : ℕ} {y : ℕ → ℝ}

private lemma square_row {p : ℕ} (hs : ∃ a : ℕ, p + 2 = a * a) :
    2 * excess (logVote z u L y) p =
      if hits z p = 0 then max (logReading u L y p) 0 else 0 := by
  have hc : ¬ (p + 2).Prime := fun hp => prime_partner_not_square hp hs
  by_cases hk : hits z p = 0
  · simp only [excess, primeBit, if_neg hc, logVote, if_pos hk,
      moebius_square_partner hs, Int.cast_zero, sub_zero, mul_one]
    rcases le_total (logReading u L y p) 0 with h | h
    · rw [max_eq_right (show logReading u L y p / 2 ≤ 0 by linarith),
        max_eq_right h, mul_zero]
    · rw [max_eq_left (div_nonneg h (by norm_num : (0 : ℝ) ≤ 2)), max_eq_left h]
      ring
  · simp [excess, primeBit, hc, logVote, hk]

open Classical in
/-- Twice the unmasked cost accounts for the positive part of the
deleted sum. Negative square readings are returned with positive sign. -/
theorem squareMaskedSigned_balance (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ t * t * t)
    (hnL : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    squareMaskedSigned x z u L y + 2 * cost x (logVote z u L y) =
      signedRough x z (logReading u L y) +
        ∑ p ∈ primeRows x, if hits z p = 0 ∧ (∃ a : ℕ, p + 2 = a * a)
          then max (-logReading u L y p) 0 else 0 := by
  rw [squareMaskedSigned_square_subtraction, sub_add_eq_add_sub, add_sub_assoc,
    cost, Finset.mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  by_cases hs : ∃ a : ℕ, p + 2 = a * a
  · rw [square_row hs]
    by_cases hk : hits z p = 0
    · rw [if_pos hk, if_pos ⟨hk,hs⟩, if_pos ⟨hk,hs⟩]
      rcases le_total (logReading u L y p) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_self]
    · simp [hk]
  · have he := squareMask_excess_zero (z := z) ht hu hL htL (hn p hp) (hnL p hp) (hy p hp)
    rw [excess, logVote_squareMask, squareMask, if_neg hs] at he
    simp [hs, excess, he]

/-- Reindex all positive leakage by prime roots. Neither the primality
of q²−2 nor the outer screen is dropped. -/
theorem logVote_prime_root_exact (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ t * t * t)
    (hnL : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hB : ∀ p ∈ primeRows x, p + 2 ≤ B * B)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    2 * cost x (logVote z u L y) =
      ∑ q ∈ band t B, if q * q - 2 ∈ primeRows x ∧ hits z (q * q - 2) = 0
        then max (logReading u L y (q * q - 2)) 0 else 0 := by
  let f := fun q : ℕ => q * q - 2
  let g := fun p : ℕ => 2 * excess (logVote z u L y) p
  let S := (band t B).image f
  have hs (q : ℕ) (hq : q ∈ band t B) : f q + 2 = q*q := by
    have h := (mem_filter.mp hq).2.two_le
    exact Nat.sub_add_cancel (by nlinarith)
  have hi : Set.InjOn f (↑(band t B) : Set ℕ) := by
    intro q hq b hb he
    have h : q*q = b*b := by rw [← hs q hq, ← hs b hb, he]
    exact le_antisymm (Nat.mul_self_le_mul_self_iff.mp h.le)
      (Nat.mul_self_le_mul_self_iff.mp h.ge)
  have hz (p : ℕ) (hp : p ∈ primeRows x) (hout : p ∉ S) : g p = 0 := by
    have hh : ¬ 0 < excess (logVote z u L y) p := by
      intro he
      obtain ⟨q,hq,hqt,eq⟩ := logVote_excess_pure_square ht hu hL htL
        (hn p hp) (hnL p hp) (hy p hp) he
      have hqb := Nat.mul_self_le_mul_self_iff.mp (eq.symm.trans_le (hB p hp))
      exact hout (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqt,hqb⟩,hq⟩,
        by change q * q - 2 = p; omega⟩)
    have he : excess (logVote z u L y) p = 0 :=
      le_antisymm (le_of_not_gt hh) (le_max_right _ _)
    exact mul_eq_zero_of_right _ he
  rw [cost, Finset.mul_sum]
  calc
    _ = ∑ p ∈ (primeRows x ∩ S), g p := by
      symm
      apply sum_subset inter_subset_left
      intro p hp h
      exact hz p hp (fun h' => h (mem_inter.mpr ⟨hp,h'⟩))
    _ = ∑ p ∈ S, if p ∈ primeRows x then g p else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    _ = ∑ q ∈ band t B, if f q ∈ primeRows x then g (f q) else 0 := by
      unfold S
      rw [sum_image hi]
    _ = _ := by
      apply sum_congr rfl
      intro q hq
      have he : ∃ a : ℕ, f q + 2 = a * a := ⟨q,hs q hq⟩
      unfold g
      rw [square_row he]
      by_cases hp : q * q - 2 ∈ primeRows x <;> simp [f,hp]

/-- The linear error from the square mask is one-sided and bounded by
a prime count, even when there are negative square votes. -/
theorem logVote_cost_prime_cap (z : ℕ) (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ t * t * t)
    (hnL : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hB : ∀ p ∈ primeRows x, p + 2 ≤ B * B)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    2 * cost x (logVote z u L y) ≤ ((band t B).card : ℝ) := by
  rw [logVote_prime_root_exact ht hu hL htL hn hnL hB hy]
  calc
    _ ≤ ∑ _q ∈ band t B, (1 : ℝ) := by
      apply sum_le_sum
      intro q _
      split
      · rename_i h
        have hw := hy _ h.1
        exact max_le ((mul_le_of_le_one_right hw.1
          (sub_le_self _ (div_nonneg (charge_nonneg _ _) hL.le))).trans hw.2)
          (by norm_num)
      · norm_num
    _ = _ := by simp

private lemma cover (t B : ℕ) (ht : 0 < t) (h : t ≤ B) :
    ∃ d : ℕ, B ≤ t * 2 ^ d ∧ t * 2 ^ d ≤ 2 * B := by
  induction B with
  | zero => omega
  | succ b ih =>
    by_cases hb : t ≤ b
    · obtain ⟨d,hd,he⟩ := ih hb
      by_cases h' : b+1 ≤ t * 2 ^ d
      · exact ⟨d,h',by omega⟩
      · exact ⟨d+1,by rw [pow_succ, ← mul_assoc]; omega,
          by rw [pow_succ, ← mul_assoc]; omega⟩
    · exact ⟨0,by simp; omega,by simp; omega⟩

private lemma band_cap {t B : ℕ} (ht : 2 ≤ t) (h : t ≤ B) :
    ((band t B).card : ℝ) ≤ Real.log 4 / Real.log t * (2 * B) := by
  obtain ⟨d,hd,he⟩ := cover t B (by omega) h
  have hs : band t B ⊆ band t (t * 2 ^ d) := by
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2.trans hd⟩,hp⟩
  have hb := band_reciprocal_bound ht (v := t * 2 ^ d) (D := d) rfl
    (fun _ => 1) (A := 0) (B := 1) le_rfl (by norm_num) (by intros; simp)
  simp only [sum_const,nsmul_eq_mul,mul_one,mul_zero,zero_div,zero_add,one_mul] at hb
  have hl : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  refine (Nat.cast_le.mpr (card_le_card hs)).trans (hb.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.log_nonneg (by norm_num)) hl.le)
  exact_mod_cast he

/-- No restriction on the screen z and no dyadic assumption on m. -/
theorem sixth_power_mask_loss {m : ℕ} (z : ℕ) (hm : 2 ≤ m)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ m ^ 6)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    signedRough x z (logReading (m ^ 3) (Real.log m) y) -
        squareMaskedSigned x z (m ^ 3) (Real.log m) y ≤
      Real.log 4 / Real.log m * (m : ℝ) ^ 3 := by
  classical
  have hm0 : 0 < m := by omega
  have hl := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : 1 < (m : ℝ))
  have h2 : Real.log (↑(m ^ 2) : ℝ) = 2 * Real.log m := by
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have h3 : Real.log (↑(m ^ 3) : ℝ) = 3 * Real.log m := by
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have h6 : Real.log (↑(m ^ 6) : ℝ) = 6 * Real.log m := by
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have ht : 2 ≤ m ^ 2 := by nlinarith
  have htL : Real.log m ≤ Real.log (↑(m ^ 3) : ℝ) - Real.log (↑(m ^ 2) : ℝ) := by
    rw [h3,h2]
    linarith
  have hM : ∀ p ∈ primeRows x, p + 2 ≤ m ^ 2 * m ^ 2 * m ^ 2 :=
    fun p hp => (hn p hp).trans_eq (by ring)
  have hN : ∀ p ∈ primeRows x, Real.log m ≤
      3 * Real.log (↑(m ^ 3) : ℝ) - Real.log (p + 2 : ℕ) := by
    intro p hp
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < p + 2))
      (Nat.cast_le.mpr (hn p hp))
    rw [h6] at hlog
    rw [h3]
    linarith only [hl,hlog]
  have hB : ∀ p ∈ primeRows x, p + 2 ≤ m ^ 3 * m ^ 3 :=
    fun p hp => (hn p hp).trans_eq (by ring)
  have he := squareMaskedSigned_balance (z := z) ht (by positivity : 0 < m ^ 3)
    hl htL hM hN hy
  have hc := logVote_cost_prime_cap z ht (by positivity : 0 < m ^ 3) hl htL hM hN hB hy
  have hb := band_cap ht (Nat.pow_le_pow_right hm0 (show 2 ≤ (3 : ℕ) by decide))
  rw [h2, Nat.cast_pow] at hb
  have ha : Real.log 4 / (2 * Real.log m) * (2 * (m : ℝ) ^ 3) =
      Real.log 4 / Real.log m * (m : ℝ) ^ 3 := by ring
  rw [ha] at hb
  have hj : 0 ≤ ∑ p ∈ primeRows x,
      if hits z p = 0 ∧ (∃ a : ℕ, p + 2 = a * a)
        then max (-logReading (m ^ 3) (Real.log m) y p) 0 else 0 := by
    apply sum_nonneg
    intro p _
    split
    · exact le_max_right _ _
    · exact le_rfl
  linarith only [he,hc,hb,hj]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_balance

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_prime_root_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_prime_root_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_prime_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_prime_cap

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.sixth_power_mask_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sixth_power_mask_loss

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
