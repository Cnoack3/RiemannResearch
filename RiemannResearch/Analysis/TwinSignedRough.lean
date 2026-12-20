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
