/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinDyadicLeakage
import RiemannResearch.Analysis.TwinMobiusRate
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# A linear Möbius statistic at shift two

Theorem 1 of Lü, Wang and Wu (https://arxiv.org/abs/2610.20242v2)
motivates the signed sum. No external estimate is used. We remove the
squarefree restriction from the unsigned count, keeping explicit errors
from square divisors and negative-sign composites separately. A second, logarithmically weighted
reading removes the latter error at the expense of signed divisor sums.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {x : ℝ} {M z D : ℕ}

/-- Rows with a square of some prime above the cutoff, even without sieving. -/
def squareRows (x : ℝ) (z : ℕ) : Finset ℕ := by
  classical
  exact (primeRows x).filter fun p => ∃ q : ℕ, q.Prime ∧ z < q ∧ q * q ∣ p + 2

private theorem square_step (hz : 2 ≤ z) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    (squareRows x z).card ≤ (squareRows x (2*z)).card +
      (band z (2*z)).card * (M / (z*z)) := by
  classical
  let F := fun q : ℕ => (Icc 1 (M / (z*z))).image (fun k => q * q * k - 2)
  have hs : squareRows x z ⊆ squareRows x (2*z) ∪ (band z (2*z)).biUnion F := by
    intro p hp
    obtain ⟨hr,q,hq,hzq,k,he⟩ := mem_filter.mp hp
    apply mem_union.mpr
    by_cases ht : 2*z < q
    · exact Or.inl (mem_filter.mpr ⟨hr,q,hq,ht,k,he⟩)
    right
    have hk : 1 ≤ k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at he
    have hu : k ≤ M / (z*z) := by
      have hpz : 0 < z := by omega
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      calc
        _ ≤ k * (q*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hzq.le hzq.le)
        _ = p + 2 := (mul_comm _ _).trans he.symm
        _ ≤ M := hn p hr
    refine mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzq,le_of_not_gt ht⟩,hq⟩,
      mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,hu⟩,?_⟩⟩
    omega
  refine (card_le_card hs).trans ((card_union_le _ _).trans (add_le_add le_rfl ?_))
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _q ∈ band z (2*z), M / (z*z) := by
      apply sum_le_sum
      intro q _
      unfold F
      apply card_image_le.trans
      simp
    _ = _ := by rw [sum_const, smul_eq_mul]

private theorem square_bound_aux (k : ℕ) (hz : 2 ≤ z)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) (hk : M ≤ z * 2 ^ k) :
    ((squareRows x z).card : ℝ) * z * Real.log z ≤ 2 * M * Real.log 4 := by
  classical
  have hf : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  induction k generalizing z with
  | zero =>
    have h : squareRows x z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hr,q,_,hq,hd⟩ := mem_filter.mp hp
      have hq' := Nat.le_of_dvd (by omega : 0 < p + 2)
        ((dvd_mul_right q q).trans hd)
      have := hn p hr
      simp only [pow_zero,mul_one] at hk
      omega
    rw [h,card_empty,Nat.cast_zero,zero_mul,zero_mul]
    positivity
  | succ k ih =>
    have hz' : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
    have hl := Real.log_pos hz'
    have h2 : 2 ≤ 2*z := by omega
    have hk' : M ≤ 2*z * 2 ^ k := by
      rw [pow_succ] at hk
      exact hk.trans (le_of_eq (by ring))
    have hz2 : (z : ℝ) ≤ ↑(2*z : ℕ) := by exact_mod_cast (show z ≤ 2*z by omega)
    have hlog := Real.log_le_log (by positivity : 0 < (z : ℝ)) hz2
    have hi := ih h2 hk'
    have ht := (mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ ((squareRows x (2*z)).card : ℝ) * ↑(2*z : ℕ) by positivity)).trans hi
    push_cast at ht
    let u := M / (z*z)
    have hu : (z : ℝ) * z * u ≤ M := by exact_mod_cast Nat.mul_div_le M (z*z)
    have hb : ((band z (2*z)).card : ℝ) * u * z * Real.log z ≤ M * Real.log 4 := by
      calc
        _ = ((band z (2*z)).card * Real.log z) * (z * (u : ℝ)) := by ring
        _ ≤ ((z : ℝ) * Real.log 4) * (z * (u : ℝ)) :=
          mul_le_mul_of_nonneg_right (band_log_le hz) (by positivity)
        _ = (z : ℝ) * z * u * Real.log 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hu hf
    have hs : ((squareRows x z).card : ℝ) ≤ (squareRows x (2*z)).card +
        ((band z (2*z)).card : ℝ) * u := by exact_mod_cast square_step hz hn
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
      (Nat.cast_nonneg z)) hl.le).trans ?_
    linarith only [ht,hb]

/-- Uniform in the window, with no assumption on the number of rows. -/
theorem square_tail (hz : 2 ≤ z) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    ((squareRows x z).card : ℝ) * z * Real.log z ≤ 2 * M * Real.log 4 := by
  apply square_bound_aux M hz hn
  exact (Nat.lt_two_pow_self (n := M)).le.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- The signed reading on every survivor, including nonsquarefree partners. -/
def signedRough (x : ℝ) (z : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primeRows x, if hits z p = 0 then y p * (1 - (μ (p + 2) : ℝ)) else 0

private theorem square_correction {y : ℕ → ℝ} (hy : ∀ p ∈ primeRows x, y p ≤ 1) :
    signedRough x z y ≤ 2 * credit x (rough z y) + (squareRows x z).card := by
  classical
  rw [signedRough, credit, Finset.mul_sum]
  have hid : ((squareRows x z).card : ℝ) =
      ∑ p ∈ primeRows x, if p ∈ squareRows x z then (1 : ℝ) else 0 := by
    have hsub : squareRows x z ⊆ primeRows x := by
      unfold squareRows
      exact filter_subset _ _
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  rw [hid, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases hk : hits z p = 0
  · rcases moebius_eq_or (p + 2) with hm | hm | hm
    · have hs : ¬ Squarefree (p + 2) := fun h => moebius_ne_zero_iff_squarefree.mpr h hm
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨q,hq,hd⟩ := hs
      have hqz : z < q := by
        by_contra! h
        have hpos : 0 < hits z p := card_pos.mpr ⟨q,mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hq.two_le,h⟩,hq,(dvd_mul_right q q).trans hd⟩⟩
        omega
      have hr : p ∈ squareRows x z := mem_filter.mpr ⟨hp,q,hq,hqz,hd⟩
      simpa [rough,negWeight,hk,hm,hr] using hy p hp
    · by_cases hr : p ∈ squareRows x z <;> norm_num [rough,negWeight,hk,hm,hr]
    · simp only [rough,negWeight,hk,hm,if_true]
      split_ifs <;> push_cast <;> linarith
  · rw [rough,if_neg hk,if_neg hk]
    split <;> norm_num

/-- The excess over twice the true weighted surplus is bounded without a
prime-pair estimate or a squarefree-density input. -/
theorem signed_rough_error {y : ℕ → ℝ} (hz : 2 ≤ z) (hd : 2 ^ D ≤ z)
    (hM : M ≤ z ^ 2 * (z * 2 ^ D)) (hn : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ M)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    signedRough x z y - 2 * (credit x y - cost x y) ≤
      2 * M * Real.log 4 / (z * Real.log z) +
      (D : ℝ) * (D + 1) * ((M : ℝ) * (Real.log 4) ^ 3) / (6 * (Real.log z) ^ 3) := by
  have hz' : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hl := Real.log_pos hz'
  have hu : ∀ p ∈ primeRows x, p + 2 ≤ M := fun p hp => (hn p hp).2
  have hw : ∀ p ∈ primeRows x, y p ≤ 1 := fun p hp => (hy p hp).2
  have hs : ((squareRows x z).card : ℝ) ≤ 2 * M * Real.log 4 / (z * Real.log z) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_assoc]
    exact square_tail hz hu
  have ht : 2 * cost x (rough z y) ≤ (D : ℝ) * (D + 1) * ((M : ℝ) * (Real.log 4) ^ 3) /
      (6 * (Real.log z) ^ 3) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [ordered_rough_cost hz hd hM hu hw]
  rw [← rough_surplus (z := z) (fun p hp => (hn p hp).1) hy]
  linarith only [square_correction (z := z) hw,hs,ht]

/-- Conditional reduction. The signed lower estimate remains open. -/
theorem twins_of_signed_rough (y : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop, ∃ z D M : ℕ, 2 ≤ z ∧ 2 ^ D ≤ z ∧
      M ≤ z ^ 2 * (z * 2 ^ D) ∧ (∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ M) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧
      2 * M * Real.log 4 / (z * Real.log z) +
        (D : ℝ) * (D + 1) * ((M : ℝ) * (Real.log 4) ^ 3) / (6 * (Real.log z) ^ 3) <
        signedRough x z (y x)) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply frequent_surplus y
  apply h.mono
  rintro x ⟨z,D,M,hz,hd,hM,hn,hy,hgt⟩
  linarith only [signed_rough_error hz hd hM hn hy,hgt]

variable {u : ℕ} {L : ℝ}

/-- Distinct prime divisors only. The outer sieve cutoff is separate. -/
def factorCharge (u n : ℕ) : ℝ :=
  ∑ q ∈ (band 1 u).filter (fun q => q ∣ n), (Real.log u - Real.log q)

private theorem charge_nonneg (u n : ℕ) : 0 ≤ factorCharge u n := by
  apply sum_nonneg
  intro q hq
  obtain ⟨hi,hp⟩ := mem_filter.mp (mem_filter.mp hq).1
  exact sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
    (Nat.cast_le.mpr (mem_Ioc.mp hi).2))

private theorem three_small {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hm : μ n = -1) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      a ∣ n ∧ b ∣ n ∧ c ∣ n ∧ a * (b * c) ≤ n := by
  let a := n.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b,s,hb,hs,_,_,he⟩ := Nat.factors_of_moebius_neg_composite hn hc hm
  change n = a * (b * s) at he
  let c := s.minFac
  have hcp : c.Prime := Nat.minFac_prime (by omega)
  have hd : c ∣ s := Nat.minFac_dvd s
  obtain ⟨k,hk⟩ := (show c ∣ s from Nat.minFac_dvd s)
  have hsf := Nat.squarefree_iff_prime_squarefree.mp
    (moebius_ne_zero_iff_squarefree.mp (show μ n ≠ 0 by rw [hm]; norm_num))
  have hab : a ≠ b := by
    intro e
    apply hsf a ha
    rw [he, ← e, ← mul_assoc]
    exact dvd_mul_right _ _
  have hac : a ≠ c := by
    intro e
    apply hsf a ha
    exact ⟨b * k, by rw [he,hk,← e]; ring⟩
  have hbc : b ≠ c := by
    intro e
    apply hsf b hb
    exact ⟨a * k, by rw [he,hk,← e]; ring⟩
  refine ⟨a,b,c,ha,hb,hcp,hab,hac,hbc,Nat.minFac_dvd n,?_,?_,?_⟩
  · rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  · rw [he]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hd))

/-- Even factors past u are allowed. Dropping their negative log terms can
only increase the charge. There is no fourth-power restriction on n. -/
theorem charge_of_negative_composite {n : ℕ} (hu : 0 < u) (hn : 1 < n)
    (hc : ¬ n.Prime) (hm : μ n = -1) :
    3 * Real.log u - Real.log n ≤ factorCharge u n := by
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc,hda,hdb,hdc,hprod⟩ := three_small hn hc hm
  let S : Finset ℕ := {a,b,c}
  have hp (q : ℕ) (hq : q ∈ S) : q.Prime ∧ q ∣ n := by
    simp only [S,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨ha,hda⟩
    · exact ⟨hb,hdb⟩
    · exact ⟨hc',hdc⟩
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha.pos
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb.pos
  have hc'' : 0 < (c : ℝ) := Nat.cast_pos.mpr hc'.pos
  have hh := Real.log_le_log (by positivity : 0 < (a : ℝ) * (b * (c : ℝ)))
    (show (a : ℝ) * (b * (c : ℝ)) ≤ n by exact_mod_cast hprod)
  rw [Real.log_mul ha'.ne' (by positivity),Real.log_mul hb'.ne' hc''.ne'] at hh
  calc
    _ ≤ ∑ q ∈ S, (Real.log u - Real.log q) := by
      rw [show S = insert a (insert b ({c} : Finset ℕ)) by rfl,
        sum_insert (by simp [hab,hac]),sum_insert (by simp [hbc]),sum_singleton]
      linarith only [hh]
    _ ≤ ∑ q ∈ S.filter (fun q => q ≤ u), (Real.log u - Real.log q) := by
      rw [sum_filter]
      apply sum_le_sum
      intro q _
      split
      · exact le_rfl
      · exact sub_nonpos.mpr (Real.log_le_log (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr (by omega)))
    _ ≤ _ := by
      unfold factorCharge
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨hmem,hqu⟩ := mem_filter.mp hq
        obtain ⟨hprime,hd⟩ := hp q hmem
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.one_lt,hqu⟩,hprime⟩,hd⟩
      · intro q hq _
        obtain ⟨hi,hprime⟩ := mem_filter.mp (mem_filter.mp hq).1
        exact sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hprime.pos)
          (Nat.cast_le.mpr (mem_Ioc.mp hi).2))

/-- Signed weights are deliberately left unclipped to preserve linearity. -/
def logReading (u : ℕ) (L : ℝ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  y p * (1 - factorCharge u (p + 2) / L)

theorem logReading_prime {p : ℕ} (y : ℕ → ℝ) (h : u < p + 2) (hp : (p + 2).Prime) :
    logReading u L y p = y p := by
  have he : (band 1 u).filter (fun q => q ∣ p + 2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hm,hd⟩ := mem_filter.mp hq
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    rcases hp.eq_one_or_self_of_dvd q hd with e | e <;> omega
  simp [logReading,factorCharge,he]

/-- Exact reduction to one signed sum and signed sums on progressions. -/
theorem signed_log_expansion (x : ℝ) (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) :
    signedRough x z (logReading u L y) = signedRough x z y -
      ∑ q ∈ band 1 u, (Real.log u - Real.log q) / L *
        signedRough x z (fun p => if q ∣ p + 2 then y p else 0) := by
  unfold signedRough
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := band 1 u), ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hk : hits z p = 0
  · simp only [hk,if_true,logReading,factorCharge,sum_filter]
    rw [mul_sub (y p) 1,mul_one,sub_mul,Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro q _
    split <;> ring
  · simp [hk]

/-- A signed lower sieve with only a square-divisor allowance. No relation
between the outer cutoff z and a power of M is required. -/
theorem signed_log_error {y : ℕ → ℝ} (hz : 2 ≤ z) (hu : 0 < u) (hL : 0 < L)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    signedRough x z (logReading u L y) - 2 * (credit x y - cost x y) ≤
      2 * M * Real.log 4 / (z * Real.log z) := by
  have hw (p : ℕ) (hp : p ∈ primeRows x) : logReading u L y p ≤ y p :=
    mul_le_of_le_one_right (hy p hp).1
      (sub_le_self _ (div_nonneg (charge_nonneg _ _) hL.le))
  have hr : credit x (rough z (logReading u L y)) ≤ credit x y - cost x y := by
    rw [surplus_exact]
    apply sum_le_sum
    intro p hp
    have h0 := (hy p hp).1
    have h1 := (hy p hp).2
    by_cases h : (p + 2).Prime
    · rw [primeBit,if_pos h,min_eq_left h1]
      unfold rough negWeight
      split_ifs <;> first | exact hw p hp | exact h0
    rw [primeBit,if_neg h,min_eq_right h0]
    unfold rough negWeight
    split_ifs with hk hm
    · have ht := (hn p hp).2.trans (charge_of_negative_composite hu (by omega) h hm)
      exact mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr ((le_div_iff₀ hL).mpr
        (by rw [one_mul]; exact ht)))
    · exact le_rfl
    · exact le_rfl
  have hz' : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hl := Real.log_pos hz'
  have hs : ((squareRows x z).card : ℝ) ≤ 2 * M * Real.log 4 / (z * Real.log z) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_assoc]
    exact square_tail hz (fun p hp => (hn p hp).1)
  have hc := square_correction (x := x) (z := z) (y := logReading u L y)
    (fun p hp => (hw p hp).trans (hy p hp).2)
  linarith only [hr,hs,hc]

/-- Conditional reduction. The strict lower bound is an open arithmetic input. -/
theorem twins_of_signed_log (y : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop, ∃ (z u M : ℕ) (L : ℝ), 2 ≤ z ∧ 0 < u ∧ 0 < L ∧
      (∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ)) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧
      2 * M * Real.log 4 / (z * Real.log z) < signedRough x z (logReading u L (y x))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply frequent_surplus y
  apply h.mono
  rintro x ⟨z,u,M,L,hz,hu,hL,hn,hy,hgt⟩
  linarith only [signed_log_error hz hu hL hn hy,hgt]

variable {t r : ℕ}

/-- Residual mass above logarithmic height log(r/t). -/
private def squareLayer (x : ℝ) (f : ℕ → ℝ) (t r : ℕ) : ℝ :=
  ∑ p ∈ primeRows x, max (f p + Real.log t - Real.log r) 0

private theorem layer_step {f : ℕ → ℝ} (ht : 2 ≤ t) (hr : t ≤ r)
    (hf : ∀ p ∈ primeRows x, 0 < f p →
      ∃ q : ℕ, q.Prime ∧ q * q ∣ p + 2 ∧ f p ≤ Real.log q - Real.log t) :
    squareLayer x f t r ≤ squareLayer x f t (2*r) +
      ((squareRows x r).card : ℝ) * Real.log 2 := by
  classical
  have hsub : squareRows x r ⊆ primeRows x := by
    unfold squareRows
    exact filter_subset _ _
  have hid : ((squareRows x r).card : ℝ) =
      ∑ p ∈ primeRows x, if p ∈ squareRows x r then (1 : ℝ) else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  have htp : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrp : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have htr := Real.log_le_log htp (Nat.cast_le.mpr hr)
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he : Real.log (↑(2*r : ℕ) : ℝ) = Real.log 2 + Real.log r := by
    push_cast
    exact Real.log_mul (by norm_num) hrp.ne'
  rw [hid,Finset.sum_mul,squareLayer,squareLayer,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases hs : p ∈ squareRows x r
  · rw [if_pos hs,one_mul,he]
    apply max_le
    · linarith only [le_max_left (f p + Real.log t - (Real.log 2 + Real.log r)) (0 : ℝ)]
    · exact add_nonneg (le_max_right _ _) hl
  rw [if_neg hs,zero_mul,add_zero]
  have hle : f p + Real.log t - Real.log r ≤ 0 := by
    by_contra! h
    obtain ⟨q,hq,hd,hf'⟩ := hf p hp (by linarith)
    have hrq : r < q := by
      by_contra! hqr
      linarith only [h,hf',Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr hqr)]
    exact hs (mem_filter.mpr ⟨hp,q,hq,hrq,hd⟩)
  rw [max_eq_right hle]
  exact le_max_right _ _

private theorem layer_aux {f : ℕ → ℝ} (ht : 2 ≤ t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M)
    (hf : ∀ p ∈ primeRows x, 0 < f p →
      ∃ q : ℕ, q.Prime ∧ q * q ∣ p + 2 ∧ f p ≤ Real.log q - Real.log t)
    (k : ℕ) (hr : t ≤ r) (hk : M ≤ r * 2 ^ k) :
    squareLayer x f t r * r * Real.log r ≤ 4 * M * Real.log 4 * Real.log 2 := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  induction k generalizing r with
  | zero =>
    simp only [pow_zero,mul_one] at hk
    have htr := Real.log_le_log (by exact_mod_cast (show 0 < t by omega) : 0 < (t : ℝ))
      (Nat.cast_le.mpr hr)
    have he : squareLayer x f t r = 0 := by
      apply sum_eq_zero
      intro p hp
      apply max_eq_right
      by_cases h : 0 < f p
      · obtain ⟨q,hq,hd,hf'⟩ := hf p hp h
        have hq' := Nat.le_of_dvd (by omega : 0 < p + 2) ((dvd_mul_right q q).trans hd)
        have hqr := hq'.trans ((hn p hp).trans hk)
        linarith only [hf',Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr hqr)]
      · linarith
    rw [he,zero_mul,zero_mul]
    positivity
  | succ k ih =>
    have hrr : r ≤ 2*r := by omega
    have hk' : M ≤ 2*r * 2 ^ k := by
      rw [pow_succ] at hk
      exact hk.trans (le_of_eq (by ring))
    have hrl := Real.log_pos (show (1 : ℝ) < r by exact_mod_cast (show 1 < r by omega))
    have hi := ih (hr.trans hrr) hk'
    have hlog := Real.log_le_log (show 0 < (r : ℝ) from Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr hrr)
    have hpos : 0 ≤ squareLayer x f t (2*r) := sum_nonneg fun _ _ => le_max_right _ _
    have htail := (mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ squareLayer x f t (2*r) * ↑(2*r : ℕ) by positivity)).trans hi
    push_cast at htail
    have hband := mul_le_mul_of_nonneg_right (square_tail (ht.trans hr) hn) h2
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (layer_step ht hr hf) (Nat.cast_nonneg r)) hrl.le).trans ?_
    linarith only [htail,hband]

/-- A logarithmically weighted square-divisor estimate. Only one witnessing
square is needed per positive row, with no choice of a common divisor. -/
theorem square_log_tail {f : ℕ → ℝ} (ht : 2 ≤ t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M)
    (hf : ∀ p ∈ primeRows x, 0 < f p →
      ∃ q : ℕ, q.Prime ∧ q * q ∣ p + 2 ∧ f p ≤ Real.log q - Real.log t) :
    (∑ p ∈ primeRows x, max (f p) 0) * t * Real.log t ≤ 4 * M * Real.log 4 * Real.log 2 := by
  have hk : M ≤ t * 2 ^ M :=
    (Nat.lt_two_pow_self (n := M)).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  simpa only [squareLayer,add_sub_cancel_right] using layer_aux ht hn hf M le_rfl hk

/-- Half of the signed summand, normalized to preserve a surviving prime
partner above u. Negative readings remain in the credit. -/
def logVote (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if hits z p = 0 then logReading u L y p * (1 - (μ (p + 2) : ℝ)) / 2 else 0

theorem logVote_credit (x : ℝ) (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) :
    2 * credit x (logVote z u L y) = signedRough x z (logReading u L y) := by
  rw [credit,Finset.mul_sum,signedRough]
  apply sum_congr rfl
  intro p _
  unfold logVote
  split <;> ring

private theorem single_charge {n q : ℕ} (hu : 0 < u) (hq : q.Prime) (hd : q ∣ n) :
    Real.log u - Real.log q ≤ factorCharge u n := by
  by_cases h : q ≤ u
  · unfold factorCharge
    apply single_le_sum (f := fun a : ℕ => Real.log u - Real.log a) (a := q)
    · intro a ha
      obtain ⟨hi,hp⟩ := mem_filter.mp (mem_filter.mp ha).1
      exact sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
        (Nat.cast_le.mpr (mem_Ioc.mp hi).2))
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt,h⟩,hq⟩,hd⟩
  · exact (sub_nonpos.mpr (Real.log_le_log (Nat.cast_pos.mpr hu)
      (Nat.cast_le.mpr (le_of_not_ge h)))).trans (charge_nonneg _ _)

private theorem positive_square {p : ℕ} {y : ℕ → ℝ} (hu : 0 < u) (hL : 0 < L)
    (hn : L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : 0 ≤ y p ∧ y p ≤ 1) (he : 0 < 2 * L * excess (logVote z u L y) p) :
    ∃ q : ℕ, q.Prime ∧ q * q ∣ p + 2 ∧
      2 * L * excess (logVote z u L y) p = y p * (L - factorCharge u (p + 2)) := by
  have hx : 0 < excess (logVote z u L y) p := pos_of_mul_pos_right he (by positivity)
  have hv : primeBit (p + 2) < logVote z u L y p := by
    by_contra! h
    rw [excess,max_eq_right (sub_nonpos.mpr h)] at hx
    exact lt_irrefl _ hx
  have hb : 0 ≤ primeBit (p + 2) := by unfold primeBit; split <;> norm_num
  have hk : hits z p = 0 := by
    by_contra h
    rw [logVote,if_neg h] at hv
    exact (not_lt_of_ge hb) hv
  rw [logVote,if_pos hk] at hv
  have hw : logReading u L y p ≤ 1 :=
    (mul_le_of_le_one_right hy.1
      (sub_le_self _ (div_nonneg (charge_nonneg _ _) hL.le))).trans hy.2
  have hc : ¬ (p + 2).Prime := by
    intro hp
    rw [primeBit,if_pos hp,moebius_apply_prime hp] at hv
    push_cast at hv
    linarith only [hw,hv]
  have hm : μ (p + 2) = 0 := by
    rcases moebius_eq_or (p + 2) with h | h | h
    · exact h
    · rw [h] at hv
      push_cast at hv
      linarith only [hb,hv]
    · have hh := hn.trans (charge_of_negative_composite hu (by omega) hc h)
      have hnw : logReading u L y p ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hy.1 (sub_nonpos.mpr ((le_div_iff₀ hL).mpr
          (by rw [one_mul]; exact hh)))
      rw [h] at hv
      push_cast at hv
      linarith only [hb,hnw,hv]
  have hs : ¬ Squarefree (p + 2) := fun h => moebius_ne_zero_iff_squarefree.mpr h hm
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨q,hq,hd⟩ := hs
  refine ⟨q,hq,hd,?_⟩
  have heq : 2 * L * excess (logVote z u L y) p = y p * (L - factorCharge u (p + 2)) := by
    have hp : 0 < logReading u L y p := by
      rw [hm] at hv
      push_cast at hv
      linarith only [hb,hv]
    rw [excess,logVote,if_pos hk,hm,primeBit,if_neg hc]
    push_cast
    rw [max_eq_left (by linarith only [hp])]
    unfold logReading
    field_simp
    ring
  exact heq

private theorem vote_square {p : ℕ} {y : ℕ → ℝ} (hu : 0 < u) (hL : 0 < L)
    (ht : L ≤ Real.log u - Real.log t)
    (hn : L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : 0 ≤ y p ∧ y p ≤ 1) (he : 0 < 2 * L * excess (logVote z u L y) p) :
    ∃ q : ℕ, q.Prime ∧ q * q ∣ p + 2 ∧
      2 * L * excess (logVote z u L y) p ≤ Real.log q - Real.log t := by
  obtain ⟨q,hq,hd,heq⟩ := positive_square hu hL hn hy he
  refine ⟨q,hq,hd,?_⟩
  have hq' := single_charge hu hq ((dvd_mul_right q q).trans hd)
  rw [heq] at he ⊢
  have hpos := pos_of_mul_pos_right he hy.1
  exact (mul_le_of_le_one_left hpos.le hy.2).trans (by linarith only [ht,hq'])

/-- Actual positive excess, with an auxiliary threshold independent of
the sieve. The gain of L comes from summing the logarithmic tail. -/
theorem logVote_cost {y : ℕ → ℝ} (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    2 * L * cost x (logVote z u L y) * t * Real.log t ≤ 4 * M * Real.log 4 * Real.log 2 := by
  let f := fun p => 2 * L * excess (logVote z u L y) p
  have hf (p : ℕ) : 0 ≤ f p := mul_nonneg (by positivity) (le_max_right _ _)
  have hs := square_log_tail (x := x) (M := M) (f := f) ht (fun p hp => (hn p hp).1)
    (fun p hp he => vote_square hu hL htL (hn p hp).2 (hy p hp) he)
  simp only [max_eq_left (hf _)] at hs
  unfold f at hs
  rw [← Finset.mul_sum] at hs
  exact hs

/-- Conditional fixed-shift result. A lower bound on the same signed sum
over unbounded windows is still needed. -/
theorem twins_of_logVote (y : ℝ → ℕ → ℝ) (z u : ℝ → ℕ) (L : ℝ → ℝ)
    (h : ∃ᶠ x in atTop, ∃ t M : ℕ, 2 ≤ t ∧ 0 < u x ∧ 0 < L x ∧
      L x ≤ Real.log (u x) - Real.log t ∧
      (∀ p ∈ primeRows x, p + 2 ≤ M ∧ L x ≤ 3 * Real.log (u x) - Real.log (p + 2 : ℕ)) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧
      4 * M * Real.log 4 * Real.log 2 <
        L x * signedRough x (z x) (logReading (u x) (L x) (y x)) * t * Real.log t) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply frequent_surplus (fun x => logVote (z x) (u x) (L x) (y x))
  apply h.mono
  rintro x ⟨t,M,ht,hu,hL,htL,hn,hy,hgt⟩
  have hb := logVote_cost (z := z x) ht hu hL htL hn hy
  rw [← logVote_credit] at hgt
  have hl := Real.log_pos (show (1 : ℝ) < t by exact_mod_cast (show 1 < t by omega))
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hh := lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_right (hb.trans_lt hgt) hl.le) ht'.le
  exact lt_of_mul_lt_mul_left (show 2 * L x * cost x (logVote (z x) (u x) (L x) (y x)) <
    2 * L x * credit x (logVote (z x) (u x) (L x) (y x)) by linarith only [hh]) (by positivity)

/-- Two bounds on a repeated factor with a nontrivial cofactor. -/
def repeatWeight (u : ℕ) (L : ℝ) (q : ℕ) : ℝ :=
  max 0 (min (2 * (Real.log u - Real.log q)) (L - (Real.log u - Real.log q)))

theorem repeatWeight_le (u q : ℕ) (hL : 0 < L) : 3 * repeatWeight u L q ≤ 2 * L := by
  unfold repeatWeight
  generalize Real.log u - Real.log q = a
  by_cases h : min (2 * a) (L - a) ≤ 0
  · rw [max_eq_left h]
    linarith only [hL]
  · rw [max_eq_right (le_of_not_ge h)]
    linarith only [min_le_left (2 * a) (L - a), min_le_right (2 * a) (L - a)]

/-- Each inner sum uses ordinary prime rows with a shifted square divisor. -/
def squareProgressions (x : ℝ) (u : ℕ) (L : ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ q ∈ band 1 u, repeatWeight u L q *
    ∑ p ∈ primeRows x, if q * q ∣ p + 2 ∧ q * q < p + 2 then y p else 0

private def repeatCharge (u : ℕ) (L : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ (band 1 u).filter (fun q => q * q ∣ n ∧ q * q < n), repeatWeight u L q

private theorem repeat_bound {n q k : ℕ} (hu : 0 < u)
    (hn : L ≤ 3 * Real.log u - Real.log n)
    (hq : q.Prime) (hk : 1 < k) (he : n = q * q * k)
    (hpos : 0 < L - factorCharge u n) :
    L - factorCharge u n ≤ repeatCharge u L n := by
  let a := k.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hd : a ∣ k := Nat.minFac_dvd k
  have hq2 : q * q ∣ n := ⟨k,he⟩
  have hq3 : q * q < n := by
    rw [he]
    exact lt_mul_of_one_lt_right (Nat.mul_pos hq.pos hq.pos) hk
  have hprod : q * q * a ≤ n := by
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hd)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha.pos
  have hh := Real.log_le_log (by positivity : 0 < (q : ℝ) * q * a)
    (show (q : ℝ) * q * a ≤ n by exact_mod_cast hprod)
  rw [Real.log_mul (by positivity) ha'.ne',Real.log_mul hq'.ne' hq'.ne'] at hh
  have hc := single_charge hu ha (show a ∣ n by rw [he]; exact dvd_mul_of_dvd_right hd _)
  have hb : L - factorCharge u n ≤ 2 * (Real.log u - Real.log q) := by
    linarith only [hn,hh,hc]
  have hqu : q ≤ u := by
    by_contra! h
    have hl := Real.log_le_log (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr h.le)
    linarith only [hpos,hb,hl]
  calc
    _ ≤ repeatWeight u L q := le_max_of_le_right (le_min hb
      (sub_le_sub_left (single_charge hu hq ((dvd_mul_right q q).trans hq2)) L))
    _ ≤ _ := by
      unfold repeatCharge
      apply single_le_sum (f := repeatWeight u L) (a := q)
      · exact fun _ _ => le_max_left _ _
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt,hqu⟩,hq⟩,hq2,hq3⟩

private theorem repeat_row {B p : ℕ} {y : ℕ → ℝ} (hu : 0 < u) (hL : 0 < L)
    (hn : p + 2 ≤ B * B ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : 0 ≤ y p ∧ y p ≤ 1) :
    2 * L * excess (logVote z u L y) p ≤ y p * repeatCharge u L (p + 2) +
      (if p ∈ (band 1 B).image (fun q => q * q - 2) then L else 0) := by
  have hc : 0 ≤ y p * repeatCharge u L (p + 2) :=
    mul_nonneg hy.1 (sum_nonneg fun _ _ => le_max_left _ _)
  have hi : 0 ≤ (if p ∈ (band 1 B).image (fun q => q * q - 2) then L else 0) := by
    split <;> positivity
  by_cases he : 0 < 2 * L * excess (logVote z u L y) p
  · obtain ⟨q,hq,hd,heq⟩ := positive_square hu hL hn.2 hy he
    rw [heq] at he ⊢
    have hp := pos_of_mul_pos_right he hy.1
    obtain ⟨k,hk⟩ := hd
    by_cases h : k = 1
    · rw [h,mul_one] at hk
      have hqB : q ≤ B := by nlinarith only [hk,hn.1]
      have hm : p ∈ (band 1 B).image (fun q => q * q - 2) :=
        mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt,hqB⟩,hq⟩,by omega⟩
      rw [if_pos hm]
      exact (mul_le_of_le_one_left hp.le hy.2).trans
        ((sub_le_self _ (charge_nonneg _ _)).trans (le_add_of_nonneg_left hc))
    · have hk0 : k ≠ 0 := by intro e; rw [e,mul_zero] at hk; omega
      exact (mul_le_mul_of_nonneg_left (repeat_bound hu hn.2 hq (by omega : 1 < k) hk hp)
        hy.1).trans (le_add_of_nonneg_right hi)
  · exact (le_of_not_gt he).trans (add_nonneg hc hi)

/-- Positive excess from ordinary square progressions, with at most one
exception per prime root. No auxiliary logarithmic threshold is needed. -/
theorem logVote_cost_progressions {B : ℕ} {y : ℕ → ℝ} (hu : 0 < u) (hL : 0 < L)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ B * B ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    2 * L * cost x (logVote z u L y) ≤ squareProgressions x u L y +
      ((band 1 B).card : ℝ) * L := by
  let S := (band 1 B).image (fun q => q * q - 2)
  have hs : ((primeRows x).filter (fun p => p ∈ S)).card ≤ (band 1 B).card := by
    apply le_trans _ (show S.card ≤ (band 1 B).card from card_image_le)
    exact card_le_card (fun _ hp => (mem_filter.mp hp).2)
  have he : ∑ p ∈ primeRows x, y p * repeatCharge u L (p + 2) =
      squareProgressions x u L y := by
    unfold repeatCharge squareProgressions
    simp_rw [sum_filter,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro p _
    split <;> ring
  rw [cost,Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ primeRows x, (y p * repeatCharge u L (p + 2) + if p ∈ S then L else 0) :=
      sum_le_sum fun p hp => repeat_row hu hL (hn p hp) (hy p hp)
    _ ≤ _ := by
      rw [sum_add_distrib,he,← sum_filter,sum_const,nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hL.le)

/-- A conditional test retaining the full signed credit. -/
theorem twins_of_squareProgressions (y : ℝ → ℕ → ℝ) (z u : ℝ → ℕ) (L : ℝ → ℝ)
    (h : ∃ᶠ x in atTop, ∃ B : ℕ, 0 < u x ∧ 0 < L x ∧
      (∀ p ∈ primeRows x, p + 2 ≤ B * B ∧ L x ≤ 3 * Real.log (u x) - Real.log (p + 2 : ℕ)) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧
      squareProgressions x (u x) (L x) (y x) + ((band 1 B).card : ℝ) * L x <
        L x * signedRough x (z x) (logReading (u x) (L x) (y x))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply frequent_surplus (fun x => logVote (z x) (u x) (L x) (y x))
  apply h.mono
  rintro x ⟨B,hu,hL,hn,hy,hgt⟩
  have hb := logVote_cost_progressions (z := z x) hu hL hn hy
  rw [← logVote_credit] at hgt
  exact lt_of_mul_lt_mul_left (show 2 * L x * cost x (logVote (z x) (u x) (L x) (y x)) <
    2 * L x * credit x (logVote (z x) (u x) (L x) (y x)) by
      linarith only [hb,hgt]) (by positivity)

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.repeatWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms repeatWeight_le

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_progressions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_progressions

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.twins_of_squareProgressions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twins_of_squareProgressions

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.square_log_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms square_log_tail

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_credit

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.twins_of_logVote' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twins_of_logVote

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.charge_of_negative_composite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms charge_of_negative_composite

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logReading_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logReading_prime

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.signed_log_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_log_expansion

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.signed_log_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_log_error

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.twins_of_signed_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twins_of_signed_log

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.square_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms square_tail

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.signed_rough_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms signed_rough_error

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.twins_of_signed_rough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twins_of_signed_rough

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
