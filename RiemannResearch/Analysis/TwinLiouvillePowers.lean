/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinLiouvilleVote
import RiemannResearch.Analysis.TwinSieveExcess
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinSurvivorSieve
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Dropping higher powers in the Liouville reading

Keep the parity of the full factor list, but charge only distinct primes.
The error is bounded by counting divisibility by all powers starting at the
square. The additional log saving uses the existing prime band estimate.
The shift is two throughout. Positivity of the signed sum remains open.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

variable {p z u q M : ℕ} {x L : ℝ} {y : ℕ → ℝ}

/-- The number of occurrences after the first. -/
def extraCopies (q n : ℕ) : ℝ := ((n.factorization q - 1 : ℕ) : ℝ)

private lemma charge_count (u : ℕ) (l : List ℕ) (hp : ∀ a ∈ l, Nat.Prime a) :
    occurrenceCharge u l =
      ∑ q ∈ band 1 u, (l.count q : ℝ) * (Real.log u - Real.log q) := by
  induction l with
  | nil => simp [occurrenceCharge]
  | cons a l ih =>
    have ha := hp a (by simp)
    have ht : ∀ b ∈ l, Nat.Prime b := fun b hb => hp b (by simp [hb])
    have hc (q : ℕ) : ((a :: l).count q : ℝ) * (Real.log u - Real.log q) =
        (if q = a then Real.log u - Real.log q else 0) +
          (l.count q : ℝ) * (Real.log u - Real.log q) := by
      by_cases h : q = a
      · subst q
        simp [add_mul, add_comm]
      · simp [h, Ne.symm h]
    have he : occurrenceCharge u (a :: l) =
        max (Real.log u - Real.log a) 0 + occurrenceCharge u l := by
      simp [occurrenceCharge]
    rw [he, ih ht]
    simp_rw [hc]
    rw [sum_add_distrib, sum_ite_eq']
    by_cases h : a ≤ u
    · have hm : a ∈ band 1 u := mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha.one_lt,h⟩,ha⟩
      rw [if_pos hm, max_eq_left (sub_nonneg.mpr
        (Real.log_le_log (Nat.cast_pos.mpr ha.pos) (Nat.cast_le.mpr h)))]
    · have hm : a ∉ band 1 u := fun hh => h (mem_Ioc.mp (mem_filter.mp hh).1).2
      have hu : Real.log u ≤ Real.log a := by
        by_cases hu : u = 0
        · simpa [hu] using Real.log_nonneg (Nat.one_le_cast.mpr ha.pos)
        exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
      rw [if_neg hm, max_eq_right (sub_nonpos.mpr hu)]

/-- Exact loss in charge on survivors, before averaging. -/
theorem occurrenceCharge_survivor (hk : hits z p = 0) (u : ℕ) :
    occurrenceCharge u (p + 2).primeFactorsList - factorCharge u (p + 2) =
    ∑ q ∈ band z u, extraCopies q (p + 2) * (Real.log u - Real.log q) := by
  have hb : band z u ⊆ band 1 u := by
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.one_lt,(mem_Ioc.mp hi).2⟩,hp⟩
  rw [charge_count _ _ (fun _ h => Nat.prime_of_mem_primeFactorsList h),
    factorCharge, sum_filter, ← sum_sub_distrib]
  have he (q : ℕ) (hq : q ∈ band 1 u) :
      ((p + 2).primeFactorsList.count q : ℝ) * (Real.log u - Real.log q) -
        (if q ∣ p + 2 then Real.log u - Real.log q else 0) =
        extraCopies q (p + 2) * (Real.log u - Real.log q) := by
    have hp := (mem_filter.mp hq).2
    have hd : q ∣ p + 2 ↔ 1 ≤ (p + 2).factorization q := by
      simpa only [pow_one] using
        (hp.pow_dvd_iff_le_factorization (k := 1) (by omega : p + 2 ≠ 0))
    rw [Nat.primeFactorsList_count_eq, extraCopies]
    split
    · rename_i h
      rw [Nat.cast_sub (hd.mp h), Nat.cast_one, sub_mul, one_mul]
    · rename_i h
      have hn : (p + 2).factorization q = 0 := by
        have := mt hd.mpr h
        omega
      simp [hn]
  refine (sum_congr rfl he).trans (sum_subset hb ?_).symm
  intro q hq hn
  obtain ⟨hi,hp⟩ := mem_filter.mp hq
  have h : ¬ q ∣ p + 2 := fun hd => hn (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨survivor_factor_gt hk hp hd,(mem_Ioc.mp hi).2⟩,hp⟩)
  have h0 : (p + 2).factorization q = 0 := by
    by_contra hh
    apply h
    rw [← pow_one q]
    exact (hp.pow_dvd_iff_le_factorization (by omega : p + 2 ≠ 0)).mpr (by omega)
  simp [extraCopies,h0]

private lemma copies_powers {n N : ℕ} (hp : q.Prime) (hn : n ≠ 0)
    (hN : n.factorization q ≤ N) :
    extraCopies q n = ∑ j ∈ range N, if q^(j+2) ∣ n then (1 : ℝ) else 0 := by
  have h : (range N).filter (fun j => q^(j+2) ∣ n) = range (n.factorization q - 1) := by
    ext j
    rw [mem_filter, mem_range, mem_range, hp.pow_dvd_iff_le_factorization hn]
    omega
  rw [← sum_filter,h,sum_const,card_range,nsmul_eq_mul,mul_one]
  rfl

private lemma multiples_bound {d : ℕ} (hd : 0 < d)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    (∑ p ∈ primeRows x, if d ∣ p + 2 then (1 : ℝ) else 0) ≤ (M : ℝ) / d := by
  have hs : (primeRows x).filter (fun p => d ∣ p + 2) ⊆
      (Icc 1 (M/d)).image (fun k => d*k - 2) := by
    intro p hp
    obtain ⟨hr,k,hk⟩ := mem_filter.mp hp
    have hpos : 1 ≤ k := by
      by_contra! h
      simp [show k = 0 by omega] at hk
    have hu : k ≤ M/d := (Nat.le_div_iff_mul_le hd).mpr
      ((mul_comm k d).trans_le (hk.symm.trans_le (hn p hr)))
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hpos,hu⟩,by omega⟩
  have hc := (card_le_card hs).trans card_image_le
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,le_div_iff₀ (Nat.cast_pos.mpr hd)]
  have hc' : ((primeRows x).filter (fun p => d ∣ p + 2)).card ≤ M/d := hc
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hc'

private lemma geometric_cap (N : ℕ) (hq : 1 < (q : ℝ)) (M : ℕ) :
    (∑ j ∈ range N, (M : ℝ) / (q : ℝ)^(j+2)) ≤ M / ((q : ℝ) * (q-1)) := by
  have hq0 : 0 < (q : ℝ) := by linarith
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have he : (∑ j ∈ range N, (M : ℝ) / (q : ℝ)^(j+2)) +
      M / ((q : ℝ)^N * q * (q-1)) = M / ((q : ℝ) * (q-1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, add_assoc, ← ih]
      congr 1
      rw [pow_add, pow_succ]
      field_simp
      ring
  exact (le_add_of_nonneg_right (by positivity)).trans_eq he

/-- Sum the whole tower of repeated occurrences on actual prime rows. -/
theorem extraCopies_bound (hq : q.Prime) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    (∑ p ∈ primeRows x, extraCopies q (p + 2)) ≤ M / ((q : ℝ) * (q-1)) := by
  let N := ∑ p ∈ primeRows x, (p + 2).factorization q
  have hN (p) (hp : p ∈ primeRows x) : (p + 2).factorization q ≤ N :=
    single_le_sum (f := fun p => (p + 2).factorization q) (fun _ _ => Nat.zero_le _) hp
  have ht : (∑ p ∈ primeRows x, extraCopies q (p + 2)) =
      ∑ p ∈ primeRows x, ∑ j ∈ range N, if q^(j+2) ∣ p + 2 then (1 : ℝ) else 0 :=
    sum_congr rfl (fun p hp => copies_powers hq (by omega) (hN p hp))
  rw [ht,sum_comm]
  refine le_trans ?_ (geometric_cap N (Nat.one_lt_cast.mpr hq.one_lt) M)
  apply sum_le_sum
  intro j _
  simpa only [Nat.cast_pow] using multiples_bound (pow_pos hq.pos (j+2)) hn

/-- After isolating the square, bound all contributions from cubes and above.
This also pays for prime powers whose cofactors have repeated factors. -/
theorem extraCopies_tail_bound (hq : q.Prime) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    (∑ p ∈ primeRows x, (extraCopies q (p + 2) -
      (if q*q ∣ p + 2 then (1 : ℝ) else 0))) ≤ (M : ℝ) / (q : ℝ)^2 / (q-1) := by
  let N := ∑ p ∈ primeRows x, (p + 2).factorization q
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have ht (p : ℕ) (hp : p ∈ primeRows x) :
      extraCopies q (p + 2) - (if q*q ∣ p + 2 then (1 : ℝ) else 0) =
      ∑ j ∈ range N, if q^(j+1+2) ∣ p + 2 then (1 : ℝ) else 0 := by
    have hN : (p + 2).factorization q ≤ N :=
      single_le_sum (f := fun p => (p + 2).factorization q) (fun _ _ => Nat.zero_le _) hp
    rw [copies_powers hq (by omega) (Nat.le_succ_of_le hN), sum_range_succ',
      Nat.zero_add, pow_two, add_sub_cancel_right]
  rw [sum_congr rfl ht, sum_comm]
  calc
    _ ≤ ∑ j ∈ range N, (M : ℝ) / (q : ℝ)^(j+1+2) := by
      apply sum_le_sum
      intro j _
      simpa only [Nat.cast_pow] using multiples_bound (pow_pos hq.pos (j+1+2)) hn
    _ = (∑ j ∈ range N, (M : ℝ) / (q : ℝ)^(j+2)) / q := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro j _
      rw [show j+1+2 = j+2+1 by omega, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ ((M : ℝ) / ((q : ℝ) * (q-1))) / q :=
      div_le_div_of_nonneg_right (geometric_cap N (Nat.one_lt_cast.mpr hq.one_lt) M) hq0.le
    _ = _ := by
      simp only [sq, div_eq_mul_inv, mul_inv_rev]
      ring

/-- The outer screen and Liouville parity remain inside each progression. -/
def oddSurvivor (z : ℕ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if hits z p = 0 ∧ (p + 2).primeFactorsList.length % 2 = 1 then y p else 0

/-- A signed credit using only first powers in the inner progression sums. -/
theorem oddSurvivor_expansion (x : ℝ) (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) :
    credit x (oddSurvivor z (logReading u L y)) = credit x (oddSurvivor z y) -
      ∑ q ∈ band 1 u, (Real.log u - Real.log q) / L *
        credit x (oddSurvivor z (fun p => if q ∣ p + 2 then y p else 0)) := by
  unfold credit
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := band 1 u), ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hk : hits z p = 0 ∧ (p + 2).primeFactorsList.length % 2 = 1
  · simp only [oddSurvivor,if_pos hk,logReading,factorCharge,sum_filter]
    rw [mul_sub, mul_one, Finset.sum_div, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro q _
    split <;> ring
  · simp only [oddSurvivor,if_neg hk,mul_zero,sum_const_zero,sub_zero]

/-- Exact credit increment from charging a prime only once. -/
theorem oddSurvivor_correction (hL : 0 < L) (u : ℕ) (x : ℝ) (y : ℕ → ℝ) :
    (credit x (oddSurvivor z (logReading u L y)) - credit x (liouvilleVote z u L y)) * L =
      ∑ q ∈ band z u, (∑ p ∈ primeRows x, oddSurvivor z y p * extraCopies q (p + 2)) *
        (Real.log u - Real.log q) := by
  simp_rw [Finset.sum_mul]
  rw [sum_comm (s := band z u),credit,credit,← sum_sub_distrib,Finset.sum_mul]
  apply sum_congr rfl
  intro p _
  by_cases hk : hits z p = 0 ∧ (p + 2).primeFactorsList.length % 2 = 1
  · simp only [oddSurvivor,liouvilleVote,if_pos hk,logReading]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← occurrenceCharge_survivor hk.1 u]
    field_simp
    ring
  · simp only [oddSurvivor,liouvilleVote,if_neg hk,zero_mul,sub_zero,sum_const_zero]

private lemma copies_band (hz : 2 ≤ z) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) (u : ℕ) :
    (∑ q ∈ band z u, ∑ p ∈ primeRows x, extraCopies q (p + 2)) ≤
      Real.log 4 / Real.log z * (4 * M / z) := by
  let v := z * 2^u
  have huv : u ≤ v := (Nat.lt_two_pow_self (n := u)).le.trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hs : band z u ⊆ band z v := by
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hr.trans huv⟩,hp⟩
  let f := fun q => ∑ p ∈ primeRows x, extraCopies q (p + 2)
  have hcap (q : ℕ) (hq : q ∈ band z v) :
      f q ≤ 2 * (M : ℝ) / (q : ℝ)^2 + 0 := by
    have hp := (mem_filter.mp hq).2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
    have hq0 : 0 < (q : ℝ) := by linarith
    have hq1 : 0 < (q : ℝ) - 1 := by linarith
    refine (extraCopies_bound hp hn).trans ?_
    rw [add_zero,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hq0.le)
      (sub_nonneg.mpr hq2)]
  have h := band_reciprocal_bound hz (D := u) (v := v) rfl f
    (by positivity : (0 : ℝ) ≤ 2 * M) (le_refl 0) hcap
  have hpos (q : ℕ) (_ : q ∈ band z v) (_ : q ∉ band z u) : 0 ≤ f q :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine (sum_le_sum_of_subset_of_nonneg hs hpos).trans (h.trans_eq ?_)
  ring

/-- Uniform bound for the entire signed credit change. No upper bound
on the number of prime factors and no squarefree restriction. -/
theorem oddSurvivor_loss (hz : 2 ≤ z) (hu : z ≤ u) (hL : 0 < L)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    credit x (oddSurvivor z (logReading u L y)) - credit x (liouvilleVote z u L y) ≤
      Real.log 4 / Real.log z * (4 * M / z) * (Real.log u - Real.log z) / L := by
  rw [le_div_iff₀ hL,oddSurvivor_correction hL]
  have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < z)) (Nat.cast_le.mpr hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (copies_band hz hn u) (sub_nonneg.mpr hl))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro q hq
  obtain ⟨hi,hp⟩ := mem_filter.mp hq
  obtain ⟨hlq,hqu⟩ := mem_Ioc.mp hi
  apply mul_le_mul
  · apply sum_le_sum
    intro p hp'
    apply mul_le_of_le_one_left (Nat.cast_nonneg _)
    unfold oddSurvivor
    split
    · exact (hy p hp').2
    · exact zero_le_one
  · exact sub_le_sub_left (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < z))
      (Nat.cast_le.mpr hlq.le)) _
  · exact sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hqu))
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- The same error controls the positive excess, including repeated odd composites. -/
theorem oddSurvivor_cost (hz : 2 ≤ z) (hu : z ≤ u) (hL : 0 < L)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (oddSurvivor z (logReading u L y)) ≤
      credit x (oddSurvivor z (logReading u L y)) - credit x (liouvilleVote z u L y) ∧
    credit x (oddSurvivor z (logReading u L y)) - credit x (liouvilleVote z u L y) ≤
      Real.log 4 / Real.log z * (4 * M / z) * (Real.log u - Real.log z) / L := by
  refine ⟨?_,oddSurvivor_loss hz hu hL (fun p hp => (hn p hp).1) hy⟩
  have hc := liouvilleVote_cost_zero z (by omega : 0 < u) hL (fun p hp => (hn p hp).2) hy
  have hm (p) (hp : p ∈ primeRows x) : liouvilleVote z u L y p ≤
      oddSurvivor z (logReading u L y) p := by
    unfold liouvilleVote oddSurvivor logReading
    split
    · rename_i h
      apply mul_le_mul_of_nonneg_left _ (hy p hp).1
      apply sub_le_sub_left
      apply div_le_div_of_nonneg_right _ hL.le
      apply sub_nonneg.mp
      rw [occurrenceCharge_survivor h.1]
      apply sum_nonneg
      intro q hq
      obtain ⟨hi,hpq⟩ := mem_filter.mp hq
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr
        (Real.log_le_log (Nat.cast_pos.mpr hpq.pos) (Nat.cast_le.mpr (mem_Ioc.mp hi).2)))
    · exact le_rfl
  have hs : credit x (liouvilleVote z u L y) - cost x (liouvilleVote z u L y) ≤
      credit x (oddSurvivor z (logReading u L y)) - cost x (oddSurvivor z (logReading u L y)) := by
    rw [surplus_exact,surplus_exact]
    exact sum_le_sum fun p hp => min_le_min (hm p hp) le_rfl
  linarith only [hs,hc]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.occurrenceCharge_survivor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms occurrenceCharge_survivor

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.extraCopies_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extraCopies_bound

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_expansion

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_correction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_correction

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_loss

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.oddSurvivor_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oddSurvivor_cost

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.extraCopies_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extraCopies_tail_bound

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
