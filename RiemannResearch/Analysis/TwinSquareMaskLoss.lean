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
import Mathlib.Data.Nat.Prime.Basic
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
# Signed effect of masking shifted squares

TwinSquareMask.md, sections 5 and 8, motivates the exact signed balance.
Positive contributions lost in the cubic range come from prime roots above t.
For high screens we also sum the negative part below t by partial summation.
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

private lemma prime_square_reading {m p q : ℕ} (hm : 2 ≤ m)
    (he : p + 2 = q * q) (hq : q.Prime) (hu : q ≤ m ^ 3) (y : ℕ → ℝ) :
    -logReading (m ^ 3) (Real.log m) y p * Real.log m =
      y p * (Real.log (↑(m ^ 2) : ℝ) - Real.log q) := by
  have hf : ((band 1 (m ^ 3)).filter fun a => a ∣ p + 2) = {q} := by
    ext a
    rw [mem_filter, mem_singleton, he]
    constructor
    · rintro ⟨ha,hd⟩
      have hp := (mem_filter.mp ha).2
      exact (hq.eq_one_or_self_of_dvd a ((hp.dvd_mul.mp hd).elim id id)).resolve_left hp.ne_one
    · rintro rfl
      exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt, hu⟩,hq⟩, dvd_mul_right _ _⟩
  have hl := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : 1 < (m : ℝ))
  rw [logReading, factorCharge, hf, sum_singleton, neg_mul, mul_assoc, sub_mul,
    div_mul_cancel₀ _ hl.ne']
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  ring

/-- A surviving square has a prime root once the square of the screen
covers all possible roots. -/
private lemma screened_root {m p q : ℕ} (hz : m ^ 3 ≤ z ^ 2)
    (hn : p + 2 ≤ m ^ 6) (hk : hits z p = 0) (he : p + 2 = q * q) :
    q.Prime ∧ z < q ∧ q ≤ m ^ 3 := by
  have hu : q ≤ m ^ 3 := Nat.mul_self_le_mul_self_iff.mp
    (he.symm.trans_le (hn.trans_eq (by ring)))
  have hq : 1 < q := by
    by_contra! h
    have h' := Nat.mul_le_mul h h
    omega
  have large (a : ℕ) (ha : a.Prime) (hd : a ∣ q) : z < a := by
    by_contra! h
    have hh : 0 < hits z p := card_pos.mpr ⟨a, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨ha.two_le, h⟩, ha, by rw [he]; exact dvd_mul_of_dvd_left hd q⟩⟩
    omega
  have hp : q.Prime := by
    by_contra hc
    have h := large _ (Nat.minFac_prime hq.ne') (Nat.minFac_dvd q)
    have hle := (Nat.minFac_sq_le_self (by omega : 0 < q) hc).trans (hu.trans hz)
    rw [pow_two, pow_two] at hle
    exact h.not_ge (Nat.mul_self_le_mul_self_iff.mp hle)
  exact ⟨hp,large _ hp (dvd_refl _),hu⟩

private lemma root_screen {p q : ℕ} (hq : q.Prime) (hz : z < q)
    (he : p + 2 = q * q) : hits z p = 0 := by
  by_contra hn
  have h := Nat.pos_of_ne_zero hn
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((Icc 2 z).filter
    fun a => a.Prime ∧ a ∣ p + 2).card from h)
  obtain ⟨hi,hp,hd⟩ := mem_filter.mp ha
  rw [he] at hd
  have heq := (hq.eq_one_or_self_of_dvd a ((hp.dvd_mul.mp hd).elim id id)).resolve_left hp.ne_one
  exact hz.not_ge (heq ▸ (mem_Icc.mp hi).2)

/-- Exact upward correction to the signed balance. The screen is automatic
on these prime roots. The shifted prime row test is retained. -/
theorem sixth_power_mask_correction {m : ℕ} (hm : 2 ≤ m) (hz : m ^ 3 ≤ z ^ 2)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ m ^ 6)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    (squareMaskedSigned x z (m ^ 3) (Real.log m) y +
      2 * cost x (logVote z (m ^ 3) (Real.log m) y) -
      signedRough x z (logReading (m ^ 3) (Real.log m) y)) * Real.log m =
    ∑ q ∈ band z (m ^ 2), if q * q - 2 ∈ primeRows x then
      y (q * q - 2) * (Real.log (↑(m ^ 2) : ℝ) - Real.log q) else 0 := by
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
  have he := squareMaskedSigned_balance (z := z) ht (by positivity : 0 < m ^ 3)
    hl htL hM hN hy
  rw [he, add_sub_cancel_left, Finset.sum_mul]
  let f := fun q : ℕ => q * q - 2
  let S := (band z (m ^ 2)).image f
  let g := fun p : ℕ => (if hits z p = 0 ∧ (∃ a : ℕ, p + 2 = a * a)
    then max (-logReading (m ^ 3) (Real.log m) y p) 0 else 0) * Real.log m
  have hs (q : ℕ) (hq : q ∈ band z (m ^ 2)) : f q + 2 = q*q := by
    have h := (mem_filter.mp hq).2.two_le
    exact Nat.sub_add_cancel (by nlinarith)
  have hi : Set.InjOn f (↑(band z (m ^ 2)) : Set ℕ) := by
    intro q hq b hb e
    have h : q*q = b*b := by rw [← hs q hq, ← hs b hb, e]
    exact le_antisymm (Nat.mul_self_le_mul_self_iff.mp h.le)
      (Nat.mul_self_le_mul_self_iff.mp h.ge)
  have hout (p : ℕ) (hp : p ∈ primeRows x) (ho : p ∉ S) : g p = 0 := by
    unfold g
    split
    · rename_i h
      obtain ⟨hk,q,eq⟩ := h
      obtain ⟨hq,hzq,hu⟩ := screened_root hz (hn p hp) hk eq
      have hle : m ^ 2 ≤ q := by
        by_contra! h
        exact ho (mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzq,h.le⟩,hq⟩,
          by change q * q - 2 = p; omega⟩)
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (by positivity : 0 < m ^ 2))
        (Nat.cast_le.mpr hle)
      have hr := prime_square_reading hm eq hq hu y
      have hnon := mul_nonpos_of_nonneg_of_nonpos (hy p hp).1 (sub_nonpos.mpr hlog)
      have hneg : -logReading (m ^ 3) (Real.log m) y p ≤ 0 :=
        le_of_mul_le_mul_right (by rw [zero_mul]; exact hr.trans_le hnon) hl
      rw [max_eq_right hneg, zero_mul]
    · exact zero_mul _
  change ∑ p ∈ primeRows x, g p = _
  calc
    _ = ∑ p ∈ (primeRows x ∩ S), g p := by
      symm
      apply sum_subset inter_subset_left
      intro p hp h
      exact hout p hp (fun h' => h (mem_inter.mpr ⟨hp,h'⟩))
    _ = ∑ p ∈ S, if p ∈ primeRows x then g p else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    _ = ∑ q ∈ band z (m ^ 2), if f q ∈ primeRows x then g (f q) else 0 := by
      unfold S
      rw [sum_image hi]
    _ = _ := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨hi',hp⟩ := mem_filter.mp hq
      obtain ⟨hlo,hup⟩ := mem_Ioc.mp hi'
      by_cases h : f q ∈ primeRows x
      · have heq := hs q hq
        have hk := root_screen hp hlo heq
        have hu := hup.trans (Nat.pow_le_pow_right hm0 (show 2 ≤ (3 : ℕ) by decide))
        have hr := prime_square_reading hm heq hp hu y
        have hlog := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hup)
        have hnon := mul_nonneg (hy _ h).1 (sub_nonneg.mpr hlog)
        have hpos : 0 ≤ -logReading (m ^ 3) (Real.log m) y (f q) :=
          le_of_mul_le_mul_right (by rw [zero_mul]; exact hnon.trans_eq hr.symm) hl
        simp only [if_pos h, if_pos (show q * q - 2 ∈ primeRows x from h)]
        unfold g
        rw [if_pos (And.intro hk (show ∃ a : ℕ, f q + 2 = a * a from ⟨q,heq⟩)),
          max_eq_left hpos]
        exact hr
      · simp [show q * q - 2 ∉ primeRows x from h, f]

/-- Partial summation of the prime count. Increasing the upper endpoint
by one costs at most the previous count times the reciprocal endpoint.
The first possible prime contributes zero at the endpoint z+1. -/
theorem band_log_gap_cap (hz : 2 ≤ z) (B : ℕ) :
    (∑ q ∈ band z B, (Real.log B - Real.log q)) ≤
      Real.log 4 / Real.log z * (2 * (↑(B - (z+1)) : ℝ)) := by
  have hl := Real.log_pos (by exact_mod_cast (show 1 < z by omega) : 1 < (z : ℝ))
  have hc := div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) hl.le
  induction B with
  | zero => simp [band]
  | succ b ih =>
    by_cases hb : z+1 ≤ b
    · have hb0 : 0 < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs : band z b ⊆ band z (b+1) := by
        intro q hq
        obtain ⟨hi,hp⟩ := mem_filter.mp hq
        obtain ⟨ha,hh⟩ := mem_Ioc.mp hi
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,by omega⟩,hp⟩
      have hd : Real.log (↑(b+1) : ℝ) - Real.log b ≤ 1 / b := by
        rw [← Real.log_div (by positivity : (↑(b+1) : ℝ) ≠ 0) hb0.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        rw [Nat.cast_add, Nat.cast_one, add_div, div_self hb0.ne']
        linarith
      have hi := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (band z b).card)
      have hu := mul_le_mul_of_nonneg_right (band_cap hz (show z ≤ b by omega))
        (by positivity : (0 : ℝ) ≤ 1 / b)
      have he : Real.log 4 / Real.log z * (2 * b) * (1 / b) =
          Real.log 4 / Real.log z * 2 := by
        rw [mul_one_div, ← mul_assoc, mul_div_cancel_right₀ _ hb0.ne']
      rw [he] at hu
      calc
        _ = ∑ q ∈ band z b, (Real.log (↑(b+1) : ℝ) - Real.log q) := by
          symm
          apply sum_subset hs
          intro q hq hn
          obtain ⟨hi',hp⟩ := mem_filter.mp hq
          obtain ⟨ha,hh⟩ := mem_Ioc.mp hi'
          have hne : ¬ q ≤ b := fun h => hn (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,h⟩,hp⟩)
          rw [show q = b + 1 by omega, sub_self]
        _ = (∑ q ∈ band z b, (Real.log b - Real.log q)) +
            (↑(band z b).card : ℝ) * (Real.log (↑(b+1) : ℝ) - Real.log b) := by
          rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
          apply sum_congr rfl
          intro q _
          ring
        _ ≤ _ := by
          refine (add_le_add ih (hi.trans hu)).trans_eq ?_
          rw [show b.succ - (z+1) = (b - (z+1)) + 1 by omega, Nat.cast_add, Nat.cast_one]
          ring
    · have hem : (∑ q ∈ band z b.succ, (Real.log b.succ - Real.log q)) = 0 := by
        apply sum_eq_zero
        intro q hq
        obtain ⟨ha,hh⟩ := mem_Ioc.mp (mem_filter.mp hq).1
        rw [show q = b.succ by omega, sub_self]
      rw [hem]
      exact mul_nonneg hc (by positivity)

/-- The upward correction saves two logarithms for z² ≥ m³. -/
theorem sixth_power_mask_gain {m : ℕ} (hm : 2 ≤ m) (hz : m ^ 3 ≤ z ^ 2)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ m ^ 6)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    squareMaskedSigned x z (m ^ 3) (Real.log m) y +
      2 * cost x (logVote z (m ^ 3) (Real.log m) y) -
      signedRough x z (logReading (m ^ 3) (Real.log m) y) ≤
      (Real.log 4 / Real.log z * (2 * (↑(m ^ 2 - (z+1) : ℕ) : ℝ))) / Real.log m := by
  have hl := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : 1 < (m : ℝ))
  have hz2 : 2 ≤ z := by
    have h8 := Nat.pow_le_pow_left hm 3
    by_contra! h
    have h1 := Nat.pow_le_pow_left (show z ≤ 1 by omega) 2
    omega
  rw [le_div_iff₀ hl, sixth_power_mask_correction hm hz hn hy]
  have hc := band_log_gap_cap hz2 (m ^ 2)
  refine le_trans ?_ hc
  apply sum_le_sum
  intro q hq
  obtain ⟨hi,hp⟩ := mem_filter.mp hq
  have hh := sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
    (Nat.cast_le.mpr (mem_Ioc.mp hi).2))
  split
  · rename_i h
    exact mul_le_of_le_one_left hh (hy _ h).2
  · exact hh

/-- On the upper window the mask removes exactly twice the original cost. -/
theorem sixth_power_mask_upper_window {m : ℕ} (hm : 2 ≤ m) (hz : m ^ 3 ≤ z ^ 2)
    (hn : ∀ p ∈ primeRows x, m ^ 4 ≤ p + 2 ∧ p + 2 ≤ m ^ 6)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    squareMaskedSigned x z (m ^ 3) (Real.log m) y +
      2 * cost x (logVote z (m ^ 3) (Real.log m) y) =
      signedRough x z (logReading (m ^ 3) (Real.log m) y) := by
  have hl := Real.log_pos (by exact_mod_cast (show 1 < m by omega) : 1 < (m : ℝ))
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ hl.ne'
  rw [zero_mul, sixth_power_mask_correction hm hz (fun p hp => (hn p hp).2) hy]
  apply sum_eq_zero
  intro q hq
  obtain ⟨hi,hp⟩ := mem_filter.mp hq
  split
  · rename_i h
    have hlow := (hn _ h).1
    rw [Nat.sub_add_cancel (by nlinarith [hp.two_le] : 2 ≤ q*q)] at hlow
    have hle : m ^ 2 ≤ q :=
      Nat.mul_self_le_mul_self_iff.mp ((show m ^ 2 * m ^ 2 = m ^ 4 by ring).trans_le hlow)
    rw [le_antisymm (mem_Ioc.mp hi).2 hle, sub_self, mul_zero]
  · rfl

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.sixth_power_mask_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sixth_power_mask_correction

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.band_log_gap_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_log_gap_cap

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.sixth_power_mask_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sixth_power_mask_gain

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.sixth_power_mask_upper_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sixth_power_mask_upper_window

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
