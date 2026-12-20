/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSurvivorSieve
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Data.Nat.Factors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A multiplicity-counted logarithmic minorant at shift two

Adapt the logarithmic reading in TwinLogTransfer.md to the negative
Liouville sign. Both the parity test and the charge use the whole factor
list. This treats cubes and repeated triples without a square error.
Signed positivity on unbounded prime windows remains open.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {z u M R p : ℕ} {L x : ℝ} {y : ℕ → ℝ}

/-- Each occurrence, including every repeated factor, pays its own charge. -/
def occurrenceCharge (u : ℕ) (l : List ℕ) : ℝ :=
  (l.map fun (q : ℕ) => max (Real.log u - Real.log q) 0).sum

/-- Keep the negative Liouville sign after screening at z. -/
def liouvilleVote (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if hits z p = 0 ∧ (p + 2).primeFactorsList.length % 2 = 1 then
    y p * (1 - occurrenceCharge u (p + 2).primeFactorsList / L)
  else 0

private lemma product_floor {b : ℕ} {l : List ℕ} (h : ∀ q ∈ l, b ≤ q) :
    b ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ, mul_comm, List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- Exact truncation loss for arbitrary positive factors. -/
theorem occurrenceCharge_exact (u : ℕ) (l : List ℕ) (hl : ∀ q ∈ l, 0 < q) :
    occurrenceCharge u l = (l.length : ℝ) * Real.log u - Real.log l.prod +
      (l.map fun (q : ℕ) => max (Real.log q - Real.log u) 0).sum := by
  induction l with
  | nil => simp [occurrenceCharge]
  | cons q l ih =>
    have hq := hl q (by simp)
    have ht : ∀ a ∈ l, 0 < a := fun a ha => hl a (by simp [ha])
    have hprod : 0 < l.prod := by
      have h := product_floor (b := 1) (l := l) (fun a ha => ht a ha)
      rw [one_pow] at h
      omega
    have he : occurrenceCharge u (q :: l) =
        max (Real.log u - Real.log q) 0 + occurrenceCharge u l := by
      simp [occurrenceCharge]
    rw [he, ih ht, List.prod_cons, Nat.cast_mul,
      Real.log_mul (Nat.cast_pos.mpr hq).ne' (Nat.cast_pos.mpr hprod).ne',
      List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    rcases le_total (Real.log u) (Real.log q) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring

private lemma odd_composite_length (hc : ¬ (p + 2).Prime)
    (ho : (p + 2).primeFactorsList.length % 2 = 1) :
    3 ≤ (p + 2).primeFactorsList.length := by
  have hn : (p + 2).primeFactorsList.length ≠ 1 := by
    intro h
    obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp h
    have hp := Nat.prime_of_mem_primeFactorsList
      (show q ∈ (p + 2).primeFactorsList by simp [hq])
    have he := Nat.prod_primeFactorsList (by omega : p + 2 ≠ 0)
    simp only [hq, List.prod_cons, List.prod_nil, mul_one] at he
    exact hc (he ▸ hp)
  omega

private lemma occurrence_nonneg (u : ℕ) (l : List ℕ) : 0 ≤ occurrenceCharge u l := by
  induction l with
  | nil => simp [occurrenceCharge]
  | cons q l ih =>
    simpa only [occurrenceCharge,List.map_cons,List.sum_cons] using
      add_nonneg (le_max_right (Real.log u - Real.log q) 0) ih

private lemma excessLogs_nonneg (u : ℕ) (l : List ℕ) :
    0 ≤ (l.map fun (q : ℕ) => max (Real.log q - Real.log u) 0).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (le_max_right _ _) ih

/-- No lower bound on the roughness cutoff and no squarefree restriction. -/
theorem liouvilleVote_cost_zero (z : ℕ) (hu : 0 < u) (hL : 0 < L)
    (hn : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (liouvilleVote z u L y) = 0 := by
  apply sum_eq_zero
  intro p hp
  rw [excess]
  apply max_eq_right
  apply sub_nonpos.mpr
  by_cases hc : (p + 2).Prime
  · rw [primeBit, if_pos hc, liouvilleVote]
    split
    · exact (mul_le_of_le_one_right (hy p hp).1
        (sub_le_self _ (div_nonneg (occurrence_nonneg _ _) hL.le))).trans (hy p hp).2
    · exact zero_le_one
  rw [primeBit, if_neg hc, liouvilleVote]
  split
  · rename_i h
    have hl : (3 : ℝ) ≤ (p + 2).primeFactorsList.length := by
      exact_mod_cast odd_composite_length hc h.2
    have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    have he := occurrenceCharge_exact u (p + 2).primeFactorsList
      (fun _ hq => (Nat.prime_of_mem_primeFactorsList hq).pos)
    rw [Nat.prod_primeFactorsList (by omega : p + 2 ≠ 0)] at he
    apply mul_nonpos_of_nonneg_of_nonpos (hy p hp).1
    apply sub_nonpos.mpr
    rw [le_div_iff₀ hL, one_mul, he]
    exact (hn p hp).trans ((sub_le_sub (mul_le_mul_of_nonneg_right hl
      (Real.log_nonneg hu1)) le_rfl).trans
      (le_add_of_nonneg_right (excessLogs_nonneg _ _)))
  · exact le_rfl

private lemma triple_ceiling {l : List ℕ} (hz : 0 < z) (hl : l.length = 3)
    (h : ∀ q ∈ l, z ≤ q) (hb : l.prod ≤ z ^ 2 * u) :
    ∀ q ∈ l, q ≤ u := by
  match l with
  | [] => simp at hl
  | [_] => simp at hl
  | [_,_] => simp at hl
  | [a,b,c] =>
    have ha := h a (by simp)
    have hb' := h b (by simp)
    have hc := h c (by simp)
    simp only [List.prod_cons,List.prod_nil,mul_one] at hb
    intro q hq
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < z ^ 2)
    refine le_trans ?_ hb
    rw [pow_two]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with hq | hq | hq <;> subst q
    · rw [mul_comm (z*z)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hb' hc)
    · rw [mul_assoc, mul_comm z b]
      exact Nat.mul_le_mul ha (Nat.mul_le_mul_left _ hc)
    · rw [mul_assoc]
      exact Nat.mul_le_mul ha (Nat.mul_le_mul_right _ hb')
  | _ :: _ :: _ :: _ :: _ => simp at hl

/-- The triple may have one, two or three distinct prime factors. -/
theorem occurrenceCharge_triple (hz : 2 ≤ z) (h5 : p + 2 ≤ z ^ 5)
    (h2 : p + 2 ≤ z ^ 2 * u) (hk : hits z p = 0)
    (hc : ¬ (p + 2).Prime) (ho : (p + 2).primeFactorsList.length % 2 = 1) :
    (p + 2).primeFactorsList.length = 3 ∧
    occurrenceCharge u (p + 2).primeFactorsList =
      3 * Real.log u - Real.log (p + 2 : ℕ) := by
  let l := (p + 2).primeFactorsList
  have he : l.prod = p + 2 := Nat.prod_primeFactorsList (by omega)
  have hgt : ∀ q ∈ l, z + 1 ≤ q := fun _ hq =>
    survivor_factor_gt hk (Nat.prime_of_mem_primeFactorsList hq)
      (Nat.dvd_of_mem_primeFactorsList hq)
  have hlow : 3 ≤ l.length := odd_composite_length hc ho
  have hodd : l.length % 2 = 1 := ho
  have hl : l.length = 3 := by
    by_contra h
    have hpow : z ^ 5 < (z+1) ^ 5 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hb := Nat.pow_le_pow_right (by omega : 0 < z+1) (show 5 ≤ l.length by omega)
    exact hpow.not_ge (hb.trans ((product_floor hgt).trans (he.trans_le h5)))
  have hu := triple_ceiling (by omega : 0 < z) hl
    (fun q hq => (Nat.le_succ z).trans (hgt q hq)) (he.trans_le h2)
  have hp : ∀ q ∈ l, 0 < q := fun q hq => (Nat.prime_of_mem_primeFactorsList hq).pos
  have hzero : (l.map fun (q : ℕ) => max (Real.log q - Real.log u) 0).sum = 0 := by
    have allzero : ∀ t : List ℕ, (∀ q ∈ t, q ∈ l) →
        (t.map fun (q : ℕ) => max (Real.log q - Real.log u) 0).sum = 0 := by
      intro t
      induction t with
      | nil => simp
      | cons q t ih =>
        intro h
        have hq := h q (by simp)
        have hlog := Real.log_le_log (Nat.cast_pos.mpr (hp q hq)) (Nat.cast_le.mpr (hu q hq))
        rw [List.map_cons, List.sum_cons, max_eq_right (sub_nonpos.mpr hlog), zero_add]
        exact ih fun a ha => h a (by simp [ha])
    exact allzero _ (fun _ h => h)
  refine ⟨hl,?_⟩
  change occurrenceCharge u l = _
  rw [occurrenceCharge_exact u l hp, hl, he, hzero, add_zero, Nat.cast_ofNat]

/-- Exact lost credit. Under the two size bounds the loss is a logarithmic
distance from the upper endpoint on surviving composite odd rows. -/
theorem liouvilleVote_balance (hz : 2 ≤ z) (hM : 0 < M)
    (h5 : M ≤ z ^ 5) (h2 : M ≤ z ^ 2 * u)
    (hn : ∀ p ∈ primeRows x, z < p + 2 ∧ u < p + 2 ∧ p + 2 ≤ M)
    (hL : 0 < L) (he : L = 3 * Real.log u - Real.log M) (y : ℕ → ℝ) :
    ((∑ p ∈ primeRows x, y p * primeBit (p + 2)) - credit x (liouvilleVote z u L y)) * L =
      ∑ p ∈ primeRows x, if hits z p = 0 ∧ (p + 2).primeFactorsList.length % 2 = 1 ∧
          ¬ (p + 2).Prime then y p * (Real.log M - Real.log (p + 2 : ℕ)) else 0 := by
  rw [credit, ← sum_sub_distrib, Finset.sum_mul]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hZ,hU,hN⟩ := hn p hp
  by_cases hc : (p + 2).Prime
  · have hu : 0 < u := Nat.pos_of_ne_zero (by
      intro h
      rw [h,mul_zero] at h2
      omega)
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr hU.le)
    simp only [Nat.cast_add, Nat.cast_ofNat] at hlog
    simp [liouvilleVote,primeBit,hc,hits_zero hZ hc,Nat.primeFactorsList_prime hc,
      occurrenceCharge,max_eq_right (sub_nonpos.mpr hlog)]
  rw [primeBit, if_neg hc, mul_zero, liouvilleVote]
  by_cases h : hits z p = 0 ∧ (p + 2).primeFactorsList.length % 2 = 1
  · rw [if_pos h, if_pos ⟨h.1,h.2,hc⟩,
      (occurrenceCharge_triple hz (hN.trans h5) (hN.trans h2) h.1 hc h.2).2,
      zero_sub, neg_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ hL.ne', he]
    ring
  · rw [if_neg h, if_neg (fun hh => h ⟨hh.1,hh.2.1⟩), sub_self, zero_mul]

/-- Uniform one-sided approximation. No additive prime-square term.
The parameter D bounds the logarithmic width of the window. -/
theorem liouvilleVote_transfer {D : ℝ} (hr : 2 ≤ R) (hrz : R ≤ z) (hM : 0 < M)
    (h5 : M ≤ z ^ 5) (h2 : M ≤ z ^ 2 * u) (hD : 0 ≤ D)
    (hn : ∀ p ∈ primeRows x, R < p ∧ z < p + 2 ∧ u < p + 2 ∧ p + 2 ≤ M ∧
      Real.log M - Real.log (p + 2 : ℕ) ≤ D)
    (hL : 0 < L) (he : L = 3 * Real.log u - Real.log M)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    let gap := (∑ p ∈ primeRows x, y p * primeBit (p + 2)) - credit x (liouvilleVote z u L y)
    0 ≤ gap ∧ gap ≤
      (64 * (M : ℝ) / (Real.log R)^2 +
        2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4) * D / L := by
  dsimp only
  have hn' (p) (hp : p ∈ primeRows x) : z < p + 2 ∧ u < p + 2 ∧ p + 2 ≤ M :=
    ⟨(hn p hp).2.1,(hn p hp).2.2.1,(hn p hp).2.2.2.1⟩
  have hb := liouvilleVote_balance (hr.trans hrz) hM h5 h2 hn' hL he y
  have hs := survivorRows_log_bound hr hrz (fun p hp => ⟨(hn p hp).1,(hn' p hp).2.2⟩)
  have hdiff (p) (hp : p ∈ primeRows x) : 0 ≤ Real.log M - Real.log (p + 2 : ℕ) :=
    sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < p + 2))
      (Nat.cast_le.mpr (hn' p hp).2.2))
  constructor
  · apply le_of_mul_le_mul_right _ hL
    rw [zero_mul,hb]
    apply sum_nonneg
    intro p hp
    split
    · exact mul_nonneg (hy p hp).1 (hdiff p hp)
    · exact le_rfl
  · rw [le_div_iff₀ hL,hb]
    have hc : (∑ p ∈ primeRows x, if hits z p = 0 then D else 0) =
        (↑(survivorRows x z).card : ℝ) * D := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    refine le_trans ?_ (hc.trans_le (mul_le_mul_of_nonneg_right hs hD))
    apply sum_le_sum
    intro p hp
    by_cases hk : hits z p = 0
    · rw [if_pos hk]
      split
      · exact (mul_le_of_le_one_left (hdiff p hp) (hy p hp).2).trans (hn p hp).2.2.2.2
      · exact hD
    · simp [hk]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.occurrenceCharge_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms occurrenceCharge_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.liouvilleVote_cost_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liouvilleVote_cost_zero

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.occurrenceCharge_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms occurrenceCharge_triple

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.liouvilleVote_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liouvilleVote_balance

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.liouvilleVote_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liouvilleVote_transfer

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
