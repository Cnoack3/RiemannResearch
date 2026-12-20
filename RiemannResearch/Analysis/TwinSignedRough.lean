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

theorem charge_nonneg (u n : ℕ) : 0 ≤ factorCharge u n := by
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

private theorem distinct_charge {a q n : ℕ} (hu : 0 < u) (ha : a.Prime) (hq : q.Prime)
    (h : a ≠ q) (had : a ∣ n) (hqd : q ∣ n) :
    (Real.log u - Real.log a) + (Real.log u - Real.log q) ≤ factorCharge u n := by
  by_cases hau : a ≤ u
  · by_cases hqu : q ≤ u
    · let S : Finset ℕ := {a,q}
      have hs : S ⊆ (band 1 u).filter (fun b => b ∣ n) := by
        intro b hb
        simp only [S,mem_insert,mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha.one_lt,hau⟩,ha⟩,had⟩
        · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt,hqu⟩,hq⟩,hqd⟩
      calc
        _ = ∑ b ∈ S, (Real.log u - Real.log b) := by simp [S,h]; ring
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg hs
          intro b hb _
          obtain ⟨hi,hb'⟩ := mem_filter.mp (mem_filter.mp hb).1
          exact sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hb'.pos)
            (Nat.cast_le.mpr (mem_Ioc.mp hi).2))
    · linarith only [single_charge hu ha (had),
        Real.log_le_log (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr (le_of_not_ge hqu))]
  · linarith only [single_charge hu hq hqd,
      Real.log_le_log (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr (le_of_not_ge hau))]

private theorem pair_charge {a q n : ℕ} (hu : 0 < u) (ha : a.Prime) (hq : q.Prime)
    (h : a ≠ q) (had : a ∣ n) (hqd : q ∣ n) (hprod : q * q * (a * a) ≤ n)
    (hn : L ≤ 3 * Real.log u - Real.log n) (hL : L ≤ Real.log u) :
    L ≤ factorCharge u n := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha.pos
  have hc := distinct_charge hu ha hq h had hqd
  have hh := Real.log_le_log (by positivity : 0 < (q : ℝ) * q * ((a : ℝ) * a))
    (show (q : ℝ) * q * ((a : ℝ) * a) ≤ n by exact_mod_cast hprod)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hq'.ne' hq'.ne',
    Real.log_mul ha'.ne' ha'.ne'] at hh
  linarith only [hc,hh,hn,hL]

/-- Strict deficit admits at most one prime square divisor. -/
theorem unique_square_of_deficit {a q n : ℕ} (hn0 : 0 < n) (hu : 0 < u)
    (hL : L ≤ Real.log u) (hn : L ≤ 3 * Real.log u - Real.log n) (hl : factorCharge u n < L)
    (ha : a.Prime) (hq : q.Prime) (had : a * a ∣ n) (hqd : q * q ∣ n) : a = q := by
  by_contra h
  have hcop := (Nat.coprime_primes hq ha).mpr (Ne.symm h)
  have hd : q * q * (a * a) ∣ n := by
    have hc : (q * q).Coprime (a * a) := by
      rw [← pow_two,← pow_two]
      exact (hcop.pow_left 2).pow_right 2
    exact hc.mul_dvd_of_dvd_of_dvd hqd had
  exact (not_le_of_gt hl) (pair_charge hu ha hq h ((dvd_mul_right a a).trans had)
    ((dvd_mul_right q q).trans hqd) (Nat.le_of_dvd hn0 hd) hn hL)

/-- A composite cofactor of a leaking square must contain its root.
Otherwise its least prime factor gives a second distinct charge. -/
theorem cofactor_of_deficit {q k n : ℕ} (ht : 2 ≤ t) (hu : 0 < u)
    (htL : L ≤ Real.log u - Real.log t) (hn : L ≤ 3 * Real.log u - Real.log n)
    (hq : q.Prime) (hk : 1 < k) (he : n = q * q * k)
    (hl : factorCharge u n < L) : (k.Prime ∧ t < k) ∨ q ∣ k := by
  have hd : k ∣ n := by rw [he]; exact dvd_mul_left _ _
  by_cases hp : k.Prime
  · left
    refine ⟨hp,?_⟩
    by_contra! h
    linarith only [hl,htL,single_charge hu hp hd,
      Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr h)]
  let a := k.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have had : a ∣ k := Nat.minFac_dvd k
  by_cases h : a = q
  · exact Or.inr (h ▸ had : q ∣ k)
  have hprod : q * q * (a * a) ≤ n := by
    rw [he]
    rw [← pow_two a]
    exact Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self (by omega) hp)
  have ht0 := Real.log_pos (show (1 : ℝ) < t by exact_mod_cast (show 1 < t by omega))
  exact False.elim ((not_le_of_gt hl) (pair_charge hu ha hq h (had.trans hd)
    ((dvd_mul_right q q).trans ⟨k,he⟩) hprod hn (by linarith only [htL,ht0])))

/-- A strict log-charge deficit makes every prime divisor exceed the
auxiliary threshold. The outer sieve cutoff is irrelevant here. -/
theorem factorCharge_deficit_rough {n a : ℕ} (hu : 0 < u)
    (htL : L ≤ Real.log u - Real.log t) (hl : factorCharge u n < L)
    (ha : a.Prime) (had : a ∣ n) : t < a := by
  by_contra! h
  linarith only [single_charge hu ha had, hl, htL,
    Real.log_le_log (Nat.cast_pos.mpr ha.pos) (Nat.cast_le.mpr h)]

/-- Below the cube of the deficit threshold, positive excess occurs only
at a pure prime square. Source: the user-provided square-mask argument
specializing the exact correction at commit d0e5010b. No RH premise. -/
theorem logVote_excess_pure_square {p : ℕ} {y : ℕ → ℝ}
    (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t) (hn : p + 2 ≤ t * t * t)
    (hnL : L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : 0 ≤ y p ∧ y p ≤ 1)
    (he : 0 < excess (logVote z u L y) p) :
    ∃ q : ℕ, q.Prime ∧ t < q ∧ p + 2 = q * q := by
  obtain ⟨q,hq,hd,heq⟩ := positive_square hu hL hnL hy
    (mul_pos (by positivity) he)
  have hdef : factorCharge u (p + 2) < L := by
    have hpos : 0 < y p * (L - factorCharge u (p + 2)) := by
      rw [← heq]
      exact mul_pos (by positivity) he
    exact sub_pos.mp (pos_of_mul_pos_right hpos hy.1)
  have htq := factorCharge_deficit_rough hu htL hdef hq
    ((dvd_mul_right q q).trans hd)
  obtain ⟨k,hk⟩ := hd
  have hk1 : k = 1 := by
    by_contra h
    have hk0 : k ≠ 0 := by
      intro hzero
      rw [hzero,mul_zero] at hk
      omega
    have hc := cofactor_of_deficit ht hu htL hnL hq (by omega : 1 < k) hk hdef
    have htk : t < k := by
      rcases hc with hc | hc
      · exact hc.2
      · exact htq.trans_le (Nat.le_of_dvd (by omega) hc)
    have hprod : t * t * t < q * q * k :=
      lt_of_le_of_lt (Nat.mul_le_mul_right t (Nat.mul_le_mul htq.le htq.le))
        (Nat.mul_lt_mul_of_pos_left htk (Nat.mul_pos hq.pos hq.pos))
    omega
  exact ⟨q,hq,htq,by simpa only [hk1,mul_one] using hk⟩

private def thinRows (x : ℝ) (f : ℕ → ℝ) (t r : ℕ) : Finset ℕ := by
  classical
  exact (primeRows x).filter fun p => ∃ q k : ℕ, q.Prime ∧ r < q ∧
    p + 2 = q * q * k ∧ ((k.Prime ∧ t < k) ∨ q ∣ k) ∧ f p ≤ Real.log q - Real.log t

private theorem thin_step {f : ℕ → ℝ} (ht : 2 ≤ t) (hr : t ≤ r)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    (∑ p ∈ thinRows x f t r, f p) ≤ (∑ p ∈ thinRows x f t (2*r), f p) +
      ((band r (2*r)).card : ℝ) * (((band t (M / (r*r))).card : ℝ) +
        ↑(M / (r*r) / r : ℕ)) * (Real.log r - Real.log t + Real.log 2) := by
  classical
  let K := M / (r*r)
  let F := fun q : ℕ => ((band t K) ∪ ((Icc 1 (K / r)).image (fun j => q*j))).image
    (fun k => q*q*k - 2)
  let A := thinRows x f t r
  let B := thinRows x f t (2*r)
  have hsub : A \ B ⊆ (band r (2*r)).biUnion F := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨hrow,q,k,hq,hqr,he,hk,hfp⟩ := mem_filter.mp ha
    have hq2 : q ≤ 2*r := by
      by_contra! h
      exact hb (mem_filter.mpr ⟨hrow,q,k,hq,h,he,hk,hfp⟩)
    have hkp : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega,mul_zero] at he
      omega
    have hrp : 0 < r := by omega
    have hK : k ≤ K := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < r*r)).mpr
      rw [mul_comm]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hqr.le hqr.le)).trans
        (he.symm.le.trans (hn p hrow))
    refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqr,hq2⟩,hq⟩,
      mem_image.mpr ⟨k,?_,by omega⟩⟩
    rcases hk with ⟨hpk,htk⟩ | ⟨j,hj⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨htk,hK⟩,hpk⟩)
    · have hjp : 1 ≤ j := by
        by_contra! h
        rw [show j = 0 by omega,mul_zero] at hj
        omega
      have hju : j ≤ K / r := by
        apply (Nat.le_div_iff_mul_le hrp).mpr
        rw [mul_comm]
        exact (Nat.mul_le_mul_right _ hqr.le).trans (hj.symm.le.trans hK)
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hjp,hju⟩,hj.symm⟩)
  have hcard : (A \ B).card ≤ (band r (2*r)).card * ((band t K).card + K / r) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [show (band r (2*r)).card * ((band t K).card + K / r) =
      ∑ _q ∈ band r (2*r), ((band t K).card + K / r) by rw [sum_const,smul_eq_mul]]
    apply sum_le_sum
    intro q _
    unfold F
    refine card_image_le.trans ((card_union_le _ _).trans (add_le_add le_rfl ?_))
    exact card_image_le.trans (by simp)
  have hb : B ⊆ A := by
    intro p hp
    obtain ⟨hm,q,k,hq,hqr,hs⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hm,q,k,hq,by omega,hs⟩
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_log ht' (Nat.cast_le.mpr hr)
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hbound (p : ℕ) (hp : p ∈ A \ B) : f p ≤ Real.log r - Real.log t + Real.log 2 := by
    obtain ⟨ha,hb'⟩ := mem_sdiff.mp hp
    obtain ⟨hm,q,k,hq,hqr,he,hk,hfp⟩ := mem_filter.mp ha
    have hu : q ≤ 2*r := by
      by_contra! h
      exact hb' (mem_filter.mpr ⟨hm,q,k,hq,h,he,hk,hfp⟩)
    have hl := Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr hu)
    push_cast at hl
    rw [Real.log_mul (by norm_num) hr'.ne'] at hl
    linarith only [hl,hfp]
  have hc : ((A \ B).card : ℝ) ≤ ((band r (2*r)).card : ℝ) *
      (((band t K).card : ℝ) + ↑(K / r : ℕ)) := by exact_mod_cast hcard
  rw [← sum_sdiff hb,add_comm (∑ p ∈ A \ B, f p)]
  apply add_le_add le_rfl
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by linarith only [hlog,h2])

private theorem thin_aux {f : ℕ → ℝ} (ht : 2 ≤ t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) (m : ℕ) (hr : t ≤ r) (hm : M ≤ r * 2 ^ m) :
    (∑ p ∈ thinRows x f t r, f p) * r * Real.log t * Real.log t ≤
      2 * M * Real.log 4 * (Real.log 4 + 1) * (Real.log r - Real.log t + 2 * Real.log 2) := by
  classical
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := Real.log_pos (show (1 : ℝ) < t by exact_mod_cast (show 1 < t by omega))
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h4 := Real.log_pos (show (1 : ℝ) < 4 by norm_num)
  induction m generalizing r with
  | zero =>
    simp only [pow_zero,mul_one] at hm
    have he : thinRows x f t r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hrow,q,k,_,hqr,he,_⟩ := mem_filter.mp hp
      have hd : q ∣ p + 2 := (dvd_mul_right q q).trans ⟨k,he⟩
      have := (Nat.le_of_dvd (by omega : 0 < p + 2) hd).trans ((hn p hrow).trans hm)
      omega
    rw [he,sum_empty,zero_mul,zero_mul,zero_mul]
    have hd := sub_nonneg.mpr (Real.log_le_log ht' (Nat.cast_le.mpr hr))
    positivity
  | succ m ih =>
    have hrr : r ≤ 2*r := by omega
    have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_log ht' (Nat.cast_le.mpr hr)
    have hk : M ≤ 2*r * 2 ^ m := by rw [pow_succ] at hm; exact hm.trans (le_of_eq (by ring))
    have hi := ih (hr.trans hrr) hk
    push_cast at hi
    rw [Real.log_mul (by norm_num) hr'.ne'] at hi
    let K := M / (r*r)
    have hk1 : (↑(K / r : ℕ) : ℝ) * Real.log t ≤ K := by
      have hlr : Real.log t ≤ (r : ℝ) :=
        hlog.trans (by linarith only [Real.log_le_sub_one_of_pos hr'])
      exact (mul_le_mul_of_nonneg_left hlr (by positivity : (0 : ℝ) ≤ ↑(K / r : ℕ))).trans
        (by exact_mod_cast Nat.div_mul_le_self K r)
    have hk2 : (((band t K).card : ℝ) + ↑(K / r : ℕ)) * Real.log t ≤
        K * (Real.log 4 + 1) := by linarith only [hk1,band_cap_log ht K]
    have hk3 : ((band r (2*r)).card : ℝ) * Real.log t ≤ (r : ℝ) * Real.log 4 :=
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans (band_log_le (ht.trans hr))
    have hk4 : (r : ℝ) * r * K ≤ M := by exact_mod_cast Nat.mul_div_le M (r*r)
    let d := Real.log r - Real.log t + Real.log 2
    have hd : 0 ≤ d := by unfold d; linarith only [h2,hlog]
    have hc : ((band r (2*r)).card : ℝ) * (((band t K).card : ℝ) + ↑(K / r : ℕ)) *
        d * r * Real.log t * Real.log t ≤ M * Real.log 4 * (Real.log 4 + 1) * d := by
      calc
        _ = (((band r (2*r)).card : ℝ) * Real.log t) *
            ((((band t K).card : ℝ) + ↑(K / r : ℕ)) * Real.log t) * (r * d) := by ring
        _ ≤ (r * Real.log 4) * (K * (Real.log 4 + 1)) * (r * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hk3 hk2 (by positivity) (by positivity))
            (by positivity)
        _ = (r : ℝ) * r * K * (Real.log 4 * (Real.log 4 + 1) * d) := by ring
        _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_right hk4
            (by positivity : 0 ≤ Real.log 4 * (Real.log 4 + 1) * d)).trans (le_of_eq ?_)
          ring
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (thin_step (f := f) ht hr hn) hr'.le) hl.le) hl.le
    unfold d K at hc
    linarith only [hs,hi,hc]

/-- The contribution of non-square partners saves a second logarithm of t.
An exceptional pure square costs at most L per prime root. -/
theorem logVote_cost_thin {B : ℕ} {y : ℕ → ℝ} (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t) (hB : M ≤ B * B)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    (2 * L * cost x (logVote z u L y) - ((band 1 B).card : ℝ) * L) *
      t * Real.log t * Real.log t ≤ 4 * M * Real.log 4 * (Real.log 4 + 1) * Real.log 2 := by
  classical
  let f := fun p => 2 * L * excess (logVote z u L y) p
  let S := (band 1 B).image (fun q => q * q - 2)
  have hf (p : ℕ) : 0 ≤ f p := mul_nonneg (by positivity) (le_max_right _ _)
  have hrow (p : ℕ) (hp : p ∈ primeRows x) :
      f p ≤ (if p ∈ thinRows x f t t then f p else 0) + if p ∈ S then L else 0 := by
    have h0 : 0 ≤ (if p ∈ thinRows x f t t then f p else 0) := by
      split <;> first | exact hf _ | exact le_rfl
    have h1 : 0 ≤ (if p ∈ S then L else 0) := by split <;> positivity
    by_cases he : 0 < f p
    · obtain ⟨q,hq,hd,heq⟩ := positive_square hu hL (hn p hp).2 (hy p hp) he
      change f p = _ at heq
      have hpos := pos_of_mul_pos_right
        (heq ▸ he : 0 < y p * (L - factorCharge u (p+2))) (hy p hp).1
      have hle := heq.le.trans (mul_le_of_le_one_left hpos.le (hy p hp).2)
      have hlog : f p ≤ Real.log q - Real.log t := by
        linarith only [hle,htL,single_charge hu hq ((dvd_mul_right q q).trans hd)]
      have htq : t < q := by
        by_contra! h
        linarith only [he,hlog,Real.log_le_log (Nat.cast_pos.mpr hq.pos) (Nat.cast_le.mpr h)]
      obtain ⟨k,hk⟩ := hd
      by_cases h : k = 1
      · rw [h,mul_one] at hk
        have hqB : q ≤ B := by nlinarith only [hk,(hn p hp).1,hB]
        have hm : p ∈ S := mem_image.mpr
          ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt,hqB⟩,hq⟩,by omega⟩
        rw [if_pos hm]
        exact hle.trans ((sub_le_self _ (charge_nonneg _ _)).trans (le_add_of_nonneg_left h0))
      · have hk0 : k ≠ 0 := by intro e; rw [e,mul_zero] at hk; omega
        have hm : p ∈ thinRows x f t t := mem_filter.mpr ⟨hp,q,k,hq,htq,hk,
          cofactor_of_deficit ht hu htL (hn p hp).2 hq (by omega : 1 < k) hk (sub_pos.mp hpos),hlog⟩
        rw [if_pos hm]
        exact le_add_of_nonneg_right h1
    · exact (le_of_not_gt he).trans (add_nonneg h0 h1)
  have hs : ((primeRows x).filter (fun p => p ∈ S)).card ≤ (band 1 B).card := by
    apply le_trans _ (show S.card ≤ (band 1 B).card from card_image_le)
    exact card_le_card (fun _ hp => (mem_filter.mp hp).2)
  have hsub : thinRows x f t t ⊆ primeRows x := filter_subset _ _
  have hsum := sum_le_sum hrow
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub,
    ← sum_filter,sum_const,nsmul_eq_mul] at hsum
  have hb : 2 * L * cost x (logVote z u L y) - ((band 1 B).card : ℝ) * L ≤
      ∑ p ∈ thinRows x f t t, f p := by
    rw [sub_le_iff_le_add,cost,Finset.mul_sum]
    exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hL.le))
  have hk : M ≤ t * 2 ^ M :=
    (Nat.lt_two_pow_self (n := M)).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hh := thin_aux (f := f) ht (fun p hp => (hn p hp).1) M le_rfl hk
  have hl := Real.log_pos (show (1 : ℝ) < t by exact_mod_cast (show 1 < t by omega))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) hl.le) hl.le).trans ?_
  linarith only [hh]

/-- A payment on the progression q² ∣ p + 2. Include pure squares at every cutoff.
The formula uses the sieve and the log charge alone. -/
def squarePayment (z u D : ℕ) (L : ℝ) (y : ℕ → ℝ) (q p : ℕ) : ℝ :=
  if q * q ∣ p + 2 ∧ (q ≤ D ∨ q * q = p + 2) then
    2 * L * max (if hits z p = 0 then logReading u L y p / 2 else 0) 0
  else 0

def squareDebit (x : ℝ) (z u B D : ℕ) (L : ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ q ∈ band 1 B, ∑ p ∈ primeRows x, squarePayment z u D L y q p

private theorem payment_eq {p q : ℕ} (hq : q.Prime) (z u D : ℕ) (L : ℝ) (y : ℕ → ℝ) :
    squarePayment z u D L y q p =
      if q * q ∣ p + 2 ∧ (q ≤ D ∨ q * q = p + 2) then
        2 * L * excess (logVote z u L y) p else 0 := by
  unfold squarePayment
  split
  · rename_i h
    have hs : ¬ Squarefree (p + 2) := fun hsf =>
      Nat.squarefree_iff_prime_squarefree.mp hsf q hq h.1
    have hm : μ (p + 2) = 0 := by
      by_contra hne
      exact hs (moebius_ne_zero_iff_squarefree.mp hne)
    have hc : ¬ (p + 2).Prime := fun hp => hs hp.squarefree
    simp [excess,primeBit,hc,logVote,hm]
  · rfl

private theorem debit_row {p B : ℕ} {y : ℕ → ℝ} (z D : ℕ)
    (hu : 0 < u) (hL : 0 < L) (hLu : L ≤ Real.log u)
    (hn : p + 2 ≤ B * B ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : 0 ≤ y p ∧ y p ≤ 1) :
    let f := 2 * L * excess (logVote z u L y) p
    let b := ∑ q ∈ band 1 B, squarePayment z u D L y q p
    b = f ∨ (b = 0 ∧ ∃ q k : ℕ, q.Prime ∧ D < q ∧ 1 < k ∧
      p + 2 = q * q * k ∧ f = y p * (L - factorCharge u (p+2)) ∧ 0 < f) := by
  intro f b
  by_cases he : 0 < f
  · obtain ⟨q,hq,hd,heq⟩ := positive_square hu hL hn.2 hy he
    change f = _ at heq
    have hp := pos_of_mul_pos_right
      (heq ▸ he : 0 < y p * (L - factorCharge u (p+2))) hy.1
    have hqB : q ≤ B := by
      have hh := (Nat.le_of_dvd (by omega : 0 < p+2) hd).trans hn.1
      nlinarith only [hh]
    have hmem : q ∈ band 1 B := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.one_lt,hqB⟩,hq⟩
    have hb : b = squarePayment z u D L y q p := by
      unfold b
      apply sum_eq_single_of_mem q hmem
      intro a ha hne
      have hna : ¬ a * a ∣ p + 2 := fun had =>
        hne (unique_square_of_deficit (by omega) hu hLu hn.2 (sub_pos.mp hp)
          (mem_filter.mp ha).2 hq had hd)
      simp [squarePayment,hna]
    rw [payment_eq hq] at hb
    by_cases h : q ≤ D ∨ q * q = p + 2
    · left
      rw [if_pos ⟨hd,h⟩] at hb
      exact hb
    · right
      rw [if_neg (fun h' => h h'.2)] at hb
      obtain ⟨k,hk⟩ := hd
      push Not at h
      have hk0 : k ≠ 0 := by intro e; rw [e,mul_zero] at hk; omega
      have hk1 : k ≠ 1 := by intro e; rw [e,mul_one] at hk; exact h.2 hk.symm
      exact ⟨hb,q,k,hq,h.1,by omega,hk,heq,he⟩
  · left
    have hf : f = 0 := le_antisymm (le_of_not_gt he)
      (mul_nonneg (by positivity) (le_max_right _ _))
    rw [hf]
    apply sum_eq_zero
    intro q hq
    rw [payment_eq (mem_filter.mp hq).2]
    split
    · exact hf
    · rfl

/-- Exact positive excess as a sum on ordinary square progressions. -/
theorem logVote_cost_exact {B : ℕ} {y : ℕ → ℝ} (hu : 0 < u) (hL : 0 < L)
    (hLu : L ≤ Real.log u)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ B * B ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    2 * L * cost x (logVote z u L y) = squareDebit x z u B B L y := by
  rw [cost,Finset.mul_sum,squareDebit,sum_comm (s := band 1 B)]
  apply sum_congr rfl
  intro p hp
  rcases debit_row z B hu hL hLu (hn p hp) (hy p hp) with hb | ⟨_,q,k,_,hq,hk,he,_⟩
  · exact hb.symm
  · have hh := (Nat.le_mul_of_pos_right (q*q) (by omega : 0 < k)).trans
      (he.symm.le.trans (hn p hp).1)
    nlinarith only [hq,hh]

/-- Paying only roots up to D and the pure squares leaves a thin tail. -/
theorem logVote_cost_truncated {B : ℕ} {y : ℕ → ℝ}
    (ht : 2 ≤ t) (hD : t ≤ D) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t) (hB : M ≤ B * B)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    let R := 2 * L * cost x (logVote z u L y) - squareDebit x z u B D L y
    0 ≤ R ∧ R * D * Real.log t * Real.log t ≤
      2 * M * Real.log 4 * (Real.log 4 + 1) * (Real.log D - Real.log t + 2 * Real.log 2) ∧
      (M ≤ D * D * t → R = 0) := by
  classical
  intro R
  let f := fun p => 2 * L * excess (logVote z u L y) p
  let g := fun p => f p - ∑ q ∈ band 1 B, squarePayment z u D L y q p
  have he : R = ∑ p ∈ primeRows x, g p := by
    unfold R g f
    rw [cost,Finset.mul_sum,squareDebit,sum_comm (s := band 1 B),sum_sub_distrib]
  have hl := Real.log_pos (show (1 : ℝ) < t by exact_mod_cast (show 1 < t by omega))
  have hrow (p : ℕ) (hp : p ∈ primeRows x) :
      0 ≤ g p ∧ g p ≤ (if p ∈ thinRows x f t D then f p else 0) ∧
      (M ≤ D * D * t → g p = 0) := by
    unfold g
    rcases debit_row z D hu hL (by linarith only [hl,htL])
      ⟨(hn p hp).1.trans hB,(hn p hp).2⟩ (hy p hp) with hb | ⟨hb,q,k,hq,hDq,hk,heq,hf,hpos⟩
    · change _ = f p at hb
      rw [hb,sub_self]
      have hf : 0 ≤ f p := mul_nonneg (by positivity) (le_max_right _ _)
      split <;> simp [hf]
    · rw [hb,sub_zero]
      change f p = _ at hf
      change 0 < f p at hpos
      have hp' := pos_of_mul_pos_right
        (hf ▸ hpos : 0 < y p * (L - factorCharge u (p+2))) (hy p hp).1
      have hc := cofactor_of_deficit ht hu htL (hn p hp).2 hq hk heq (sub_pos.mp hp')
      have hqd : q ∣ p+2 := (dvd_mul_right q q).trans ⟨k,heq⟩
      have hlog : f p ≤ Real.log q - Real.log t := by
        have hle := hf.le.trans (mul_le_of_le_one_left hp'.le (hy p hp).2)
        linarith only [hle,htL,single_charge hu hq hqd]
      have hm : p ∈ thinRows x f t D :=
        mem_filter.mpr ⟨hp,q,k,hq,hDq,heq,hc,hlog⟩
      rw [if_pos hm]
      refine ⟨hpos.le,le_rfl,?_⟩
      intro hM
      have htk : t < k := by
        rcases hc with h | h
        · exact h.2
        · exact lt_of_lt_of_le (lt_of_le_of_lt hD hDq) (Nat.le_of_dvd (by omega) h)
      have hh : D * D * t < q * q * k := lt_of_le_of_lt
        (Nat.mul_le_mul_right t (Nat.mul_le_mul hDq.le hDq.le))
        (Nat.mul_lt_mul_of_pos_left htk (Nat.mul_pos hq.pos hq.pos))
      have := (hn p hp).1
      omega
  rw [he]
  refine ⟨sum_nonneg (fun p hp => (hrow p hp).1),?_,
    fun hM => sum_eq_zero fun p hp => (hrow p hp).2.2 hM⟩
  have hs := sum_le_sum (s := primeRows x) (fun p hp => (hrow p hp).2.1)
  have hsub : thinRows x f t D ⊆ primeRows x := filter_subset _ _
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub] at hs
  have hk : M ≤ D * 2 ^ M :=
    (Nat.lt_two_pow_self (n := M)).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)) hl.le) hl.le).trans
      (thin_aux ht (fun p hp => (hn p hp).1) M hD hk)

/-- The four possible shapes of a leaking partner in the range u ≤ t². -/
def leakShape (t u n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ t < q ∧
    (n = q^2 ∨ n = q^3 ∨ n = q^4 ∨
      ∃ a : ℕ, a.Prime ∧ a ≠ q ∧ t < a ∧ u * t < q * a ∧ n = q * q * a)

private theorem window_charge {n : ℕ} (ht : 2 ≤ t) (htu : t < u) (hn : 0 < n)
    (hM : n ≤ u * u * t) :
    Real.log u - Real.log t ≤ 3 * Real.log u - Real.log n := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hM)
  push_cast at hh
  rw [Real.log_mul (by positivity) ht'.ne',Real.log_mul hu'.ne' hu'.ne'] at hh
  linarith only [hh]

private theorem shape_of_square {n q : ℕ} (ht : 2 ≤ t) (htu : t < u)
    (hu : u ≤ t * t) (hn : 0 < n) (hM : n ≤ u * u * t)
    (hq : q.Prime) (hd : q * q ∣ n)
    (hl : factorCharge u n < Real.log u - Real.log t) : leakShape t u n := by
  have hu0 : 0 < u := by omega
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu0
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hqd := (dvd_mul_right q q).trans hd
  have large (a : ℕ) (ha : a.Prime) (had : a ∣ n) : t < a := by
    by_contra! h
    linarith only [single_charge hu0 ha had,hl,
      Real.log_le_log (Nat.cast_pos.mpr ha.pos) (Nat.cast_le.mpr h)]
  have pair (a : ℕ) (ha : a.Prime) (had : a ∣ n) (hne : a ≠ q) : u * t < q * a := by
    by_contra! h
    have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha.pos
    have hh := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hq.pos ha.pos)) (Nat.cast_le.mpr h)
    push_cast at hh
    rw [Real.log_mul hq'.ne' ha'.ne',Real.log_mul hu'.ne' ht'.ne'] at hh
    linarith only [distinct_charge hu0 ha hq hne had hqd,hl,hh]
  have htq := large q hq hqd
  refine ⟨q,hq,htq,?_⟩
  obtain ⟨k,hk⟩ := hd
  by_cases h1 : k = 1
  · left
    simpa [pow_two,h1] using hk
  have hk0 : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; omega
  have hkc := cofactor_of_deficit ht hu0 le_rfl (window_charge ht htu hn hM)
    hq (by omega : 1 < k) hk hl
  right
  rcases hkc with ⟨hp,hkt⟩ | ⟨j,hj⟩
  · by_cases h : k = q
    · left
      rw [hk,h]
      ring
    · exact Or.inr (Or.inr ⟨k,hp,h,hkt,pair k hp (by rw [hk]; exact dvd_mul_left _ _) h,hk⟩)
  rw [hj] at hk
  by_cases h1j : j = 1
  · left
    rw [hk,h1j]
    ring
  have hj0 : j ≠ 0 := by intro h; rw [h,mul_zero] at hj; omega
  have hjd : j ∣ n := by
    rw [hk]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hqu : u < q * q := hu.trans_lt
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left htq (by omega : 0 < t))
      (Nat.mul_le_mul_right q htq.le))
  have hju : j < t * t := by
    by_contra! h
    have hprod : u * u * t < q * q * (q * j) := by
      calc
        _ = u * (u * t) := by ring
        _ ≤ u * (q * j) := Nat.mul_le_mul_left _ (by
          calc
            _ ≤ j * t := Nat.mul_le_mul_right _ (hu.trans h)
            _ = t * j := mul_comm _ _
            _ ≤ _ := Nat.mul_le_mul_right _ htq.le)
        _ < _ := Nat.mul_lt_mul_of_pos_right hqu (Nat.mul_pos hq.pos (by omega))
    omega
  have hp : j.Prime := by
    by_contra hc
    have ha : j.minFac.Prime := Nat.minFac_prime h1j
    have hta := large _ ha ((Nat.minFac_dvd j).trans hjd)
    have hh := Nat.minFac_sq_le_self (by omega) hc
    rw [pow_two] at hh
    exact (not_le_of_gt hju) ((Nat.mul_le_mul hta.le hta.le).trans hh)
  have he : j = q := by
    by_contra hne
    have hprod := (Nat.mul_le_mul_left u (pair j hp hjd hne).le).trans_lt
      (Nat.mul_lt_mul_of_pos_right hqu (Nat.mul_pos hq.pos hp.pos))
    rw [← mul_assoc] at hprod
    omega
  right
  left
  rw [hk,he]
  ring

private theorem charge_support {n : ℕ} (u : ℕ) (S : Finset ℕ)
    (hs : ∀ b : ℕ, b.Prime → b ∣ n → b ∈ S) :
    factorCharge u n ≤ ∑ b ∈ S, max (Real.log u - Real.log b) 0 := by
  unfold factorCharge
  refine (sum_le_sum (fun b _ => le_max_left (Real.log u - Real.log (b : ℕ)) (0 : ℝ))).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro b hb
    obtain ⟨hm,hd⟩ := mem_filter.mp hb
    exact hs b (mem_filter.mp hm).2 hd
  · exact fun _ _ _ => le_max_right _ _

private theorem shape_deficit {n : ℕ} (ht : 2 ≤ t) (htu : t < u) (hs : leakShape t u n) :
    (∃ q : ℕ, q.Prime ∧ q * q ∣ n) ∧ factorCharge u n < Real.log u - Real.log t := by
  obtain ⟨q,hq,htq,h⟩ := hs
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hl := Real.log_lt_log ht' (Nat.cast_lt.mpr htu)
  have hlq := Real.log_lt_log ht' (Nat.cast_lt.mpr htq)
  have pq (b : ℕ) (hb : b.Prime) (hd : b ∣ q) : b = q :=
    (hq.eq_one_or_self_of_dvd b hd).resolve_left hb.ne_one
  have pure_case (j : ℕ) (hj : 2 ≤ j) (he : n = q^j) :
      (∃ b : ℕ, b.Prime ∧ b * b ∣ n) ∧ factorCharge u n < Real.log u - Real.log t := by
    refine ⟨⟨q,hq,?_⟩,?_⟩
    · rw [he,← pow_two]
      exact pow_dvd_pow q hj
    · have hb := charge_support (n := n) u {q} (by
        intro b hb hd
        rw [he] at hd
        exact mem_singleton.mpr (pq b hb (hb.dvd_of_dvd_pow hd)))
      rw [sum_singleton] at hb
      exact hb.trans_lt (max_lt (by linarith only [hlq]) (by linarith only [hl]))
  rcases h with he | he | he | ⟨a,ha,hne,hta,hprod,he⟩
  · exact pure_case 2 le_rfl he
  · exact pure_case 3 (by decide) he
  · exact pure_case 4 (by decide) he
  refine ⟨⟨q,hq,a,he⟩,?_⟩
  have hb := charge_support (n := n) u {a,q} (by
    intro b hb hd
    rw [he] at hd
    rcases hb.dvd_mul.mp hd with hqq | hba
    · rcases hb.dvd_mul.mp hqq with h | h <;> simp [pq b hb h]
    · have e := (ha.eq_one_or_self_of_dvd b hba).resolve_left hb.ne_one
      simp [e])
  rw [sum_insert (by simp [hne]),sum_singleton] at hb
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha.pos
  have hla := Real.log_lt_log ht' (Nat.cast_lt.mpr hta)
  have hh := Real.log_lt_log (Nat.cast_pos.mpr (Nat.mul_pos (by omega : 0 < u)
    (by omega : 0 < t))) (Nat.cast_lt.mpr hprod)
  push_cast at hh
  rw [Real.log_mul hq'.ne' ha'.ne',Real.log_mul hu'.ne' ht'.ne'] at hh
  apply hb.trans_lt
  rcases max_choice (Real.log u - Real.log a) 0 with h | h <;>
    rcases max_choice (Real.log u - Real.log q) 0 with h' | h' <;>
    rw [h,h'] <;> linarith only [hl,hlq,hla,hh]

/-- Exact positive support at L = log(u/t). No primality assumption on p is required. -/
theorem logVote_excess_iff {p : ℕ} {y : ℕ → ℝ} (ht : 2 ≤ t) (htu : t < u)
    (hu : u ≤ t * t) (hM : p + 2 ≤ u * u * t) (hy : 0 ≤ y p ∧ y p ≤ 1) :
    0 < excess (logVote z u (Real.log u - Real.log t) y) p ↔
      hits z p = 0 ∧ 0 < y p ∧ leakShape t u (p + 2) := by
  have hL := sub_pos.mpr (Real.log_lt_log (Nat.cast_pos.mpr (by omega : 0 < t))
    (Nat.cast_lt.mpr htu))
  constructor
  · intro he
    obtain ⟨q,hq,hd,heq⟩ := positive_square (by omega : 0 < u) hL
      (window_charge ht htu (by omega) hM) hy (mul_pos (by positivity) he)
    have hp : 0 < y p * (Real.log u - Real.log t - factorCharge u (p + 2)) := by
      rw [← heq]
      exact mul_pos (by positivity) he
    have hl := pos_of_mul_pos_right hp hy.1
    refine ⟨?_,pos_of_mul_pos_left hp hl.le,
      shape_of_square ht htu hu (by omega) hM hq hd (sub_pos.mp hl)⟩
    by_contra h
    have hb : 0 ≤ primeBit (p + 2) := by unfold primeBit; split <;> norm_num
    rw [excess,logVote,if_neg h,max_eq_right (sub_nonpos.mpr hb)] at he
    exact lt_irrefl _ he
  · rintro ⟨hk,hyp,hs⟩
    obtain ⟨⟨q,hq,hd⟩,hl⟩ := shape_deficit ht htu hs
    have hpay := payment_eq (p := p) hq z u q (Real.log u - Real.log t) y
    rw [squarePayment,if_pos ⟨hd,Or.inl le_rfl⟩,if_pos hk,if_pos ⟨hd,Or.inl le_rfl⟩] at hpay
    have hv : 0 < logReading u (Real.log u - Real.log t) y p :=
      mul_pos hyp (sub_pos.mpr ((div_lt_one hL).mpr hl))
    have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hL)
      (lt_of_lt_of_le (half_pos hv) (le_max_left _ (0 : ℝ)))
    rw [hpay] at hp
    exact pos_of_mul_pos_right hp (by positivity)

def powerLeaks (x : ℝ) (t : ℕ) : Finset ℕ := by
  classical
  exact (primeRows x).filter fun p => ∃ q : ℕ, q.Prime ∧ t < q ∧
    (p + 2 = q^2 ∨ p + 2 = q^3 ∨ p + 2 = q^4)

def mixedLeaks (x : ℝ) (t u q : ℕ) : Finset ℕ := by
  classical
  exact (primeRows x).filter fun p => ∃ a : ℕ, a.Prime ∧ a ≠ q ∧
    t < a ∧ u * t < q * a ∧ p + 2 = q * q * a

/-- Only ordinary prime powers and prime pairs a, q²a − 2 are counted.
The two log bounds on the mixed term meet at the geometric mean. -/
theorem logVote_cost_shapes {y : ℕ → ℝ} (ht : 2 ≤ t) (htu : t < u) (hu : u ≤ t * t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ u * u * t)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    let l := Real.log u - Real.log t
    2 * l * cost x (logVote z u l y) ≤ ((powerLeaks x t).card : ℝ) * l +
      ∑ q ∈ band t u, ((mixedLeaks x t u q).card : ℝ) *
        min (Real.log q - Real.log t) (Real.log u - Real.log q) := by
  classical
  intro l
  let w := fun q : ℕ => min (Real.log q - Real.log t) (Real.log u - Real.log q)
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 < l := sub_pos.mpr (Real.log_lt_log ht' (Nat.cast_lt.mpr htu))
  have hw (q : ℕ) (hq : q ∈ band t u) : 0 ≤ w q := by
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
    exact le_min (sub_nonneg.mpr (Real.log_le_log ht' (Nat.cast_le.mpr h1.le)))
      (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr h2)))
  have hid (S : Finset ℕ) (hs : S ⊆ primeRows x) (c : ℝ) :
      (S.card : ℝ) * c = ∑ p ∈ primeRows x, if p ∈ S then c else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul]
  have hm (q : ℕ) : ((mixedLeaks x t u q).card : ℝ) * w q =
      ∑ p ∈ primeRows x, if p ∈ mixedLeaks x t u q then w q else 0 :=
    hid _ (filter_subset _ _) _
  change _ ≤ _ + ∑ q ∈ band t u, ((mixedLeaks x t u q).card : ℝ) * w q
  rw [cost,Finset.mul_sum,hid (powerLeaks x t) (filter_subset _ _) l]
  simp_rw [hm]
  rw [sum_comm (s := band t u),← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have ha : 0 ≤ (if p ∈ powerLeaks x t then l else 0) := by split <;> positivity
  have hb (q : ℕ) (hq : q ∈ band t u) :
      0 ≤ (if p ∈ mixedLeaks x t u q then w q else 0) := by
    split
    · exact hw q hq
    · exact le_rfl
  have hsum := sum_nonneg hb
  by_cases he : 0 < 2 * l * excess (logVote z u l y) p
  · obtain ⟨_,_,_,heq⟩ := positive_square (by omega : 0 < u) hl
      (window_charge ht htu (by omega) (hn p hp)) (hy p hp) he
    have hh := (logVote_excess_iff ht htu hu (hn p hp) (hy p hp) (z := z)).mp
      (pos_of_mul_pos_right he (by positivity))
    rw [heq] at he ⊢
    have hle := mul_le_of_le_one_left (pos_of_mul_pos_right he (hy p hp).1).le (hy p hp).2
    apply hle.trans
    by_cases hpow : p ∈ powerLeaks x t
    · rw [if_pos hpow]
      exact (sub_le_self _ (charge_nonneg _ _)).trans (le_add_of_nonneg_right hsum)
    obtain ⟨q,hq,htq,hs⟩ := hh.2.2
    have hnq : ¬ (p + 2 = q^2 ∨ p + 2 = q^3 ∨ p + 2 = q^4) :=
      fun h => hpow (mem_filter.mpr ⟨hp,q,hq,htq,h⟩)
    obtain ⟨a,hap,hne,hta,hprod,he'⟩ :
        ∃ a : ℕ, a.Prime ∧ a ≠ q ∧ t < a ∧ u * t < q * a ∧ p + 2 = q * q * a := by
      rcases hs with h | h | h | h
      · exact (hnq (Or.inl h)).elim
      · exact (hnq (Or.inr (Or.inl h))).elim
      · exact (hnq (Or.inr (Or.inr h))).elim
      · exact h
    have hqu : q ≤ u := by
      by_contra! h
      have hgt := (Nat.mul_le_mul_right t (Nat.mul_le_mul h.le h.le)).trans_lt
        (Nat.mul_lt_mul_of_pos_left hta (Nat.mul_pos hq.pos hq.pos))
      have := hn p hp
      omega
    have hmem : q ∈ band t u := mem_filter.mpr ⟨mem_Ioc.mpr ⟨htq,hqu⟩,hq⟩
    have hm' : p ∈ mixedLeaks x t u q :=
      mem_filter.mpr ⟨hp,a,hap,hne,hta,hprod,he'⟩
    have hsingle := single_le_sum (f := fun b => if p ∈ mixedLeaks x t u b then w b else 0)
      hb hmem
    rw [if_pos hm'] at hsingle
    refine le_trans ?_ (hsingle.trans (le_add_of_nonneg_left ha))
    have hqd : q ∣ p+2 := (dvd_mul_right q q).trans ⟨a,he'⟩
    have had : a ∣ p+2 := by rw [he']; exact dvd_mul_left _ _
    have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr hap.pos
    have hlog := Real.log_le_log (by positivity : 0 < (q : ℝ) * q * a)
      (show (q : ℝ) * q * a ≤ (u : ℝ) * u * t by
        exact_mod_cast he'.symm.le.trans (hn p hp))
    rw [Real.log_mul (by positivity) ha'.ne',Real.log_mul hq'.ne' hq'.ne',
      Real.log_mul (by positivity) ht'.ne',Real.log_mul hu'.ne' hu'.ne'] at hlog
    unfold l
    exact le_min (by linarith only [single_charge (by omega : 0 < u) hq hqd])
      (by linarith only [hlog,distinct_charge (by omega : 0 < u) hap hq hne had hqd])
  · exact (le_of_not_gt he).trans (add_nonneg ha hsum)

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_excess_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_excess_iff

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_shapes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_shapes

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.unique_square_of_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unique_square_of_deficit

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_truncated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_truncated

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.cofactor_of_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofactor_of_deficit

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_thin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_thin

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

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.charge_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms charge_nonneg

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
