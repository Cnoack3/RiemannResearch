/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinWeightedLeakage
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-!
# A three-moment screen for the shift-two surplus

The shifted Möbius sum in Lü, Wang and Wu, Theorem 1
(https://arxiv.org/abs/2610.20242), motivates the sign filter. No
cancellation theorem is used. A composite of negative sign has a prime divisor
up to its cube root. On the negative rows count those small divisors
and use consecutive integer roots to keep the exact cubic error positive
or zero. Below the cube root, the remaining leakage is charged to triples
of primes in a short interval. Positivity of the resulting lower bound remains open.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Nat

theorem factors_of_moebius_neg_composite {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hm : μ n = -1) :
    ∃ r s : ℕ, r.Prime ∧ 1 < s ∧ n.minFac ≤ r ∧ r ≤ s ∧ n = n.minFac * (r * s) := by
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨b, hb⟩ := Nat.minFac_dvd n
  change n = q * b at hb
  have hb1 : 1 < b := by
    by_contra h
    rcases (show b = 0 ∨ b = 1 by omega) with he | he
    · rw [he, mul_zero] at hb
      omega
    · rw [he, mul_one] at hb
      exact hc (by rw [hb]; exact hq)
  have hb' : ¬ b.Prime := by
    intro hp
    have he : μ (q * b) = -1 := by rw [← hb]; exact hm
    by_cases heq : q = b
    · rw [← heq, ← pow_two, moebius_apply_prime_pow hq (by decide : (2 : ℕ) ≠ 0)] at he
      norm_num at he
    · have co := (Nat.coprime_primes hq hp).mpr heq
      rw [isMultiplicative_moebius.map_mul_of_coprime co, moebius_apply_prime hq,
        moebius_apply_prime hp] at he
      norm_num at he
  have hp := Nat.minFac_prime (show b ≠ 1 by omega)
  have hd : b ∣ n := by rw [hb]; exact dvd_mul_left b q
  have hle : q ≤ b.minFac :=
    Nat.minFac_le_of_dvd hp.two_le ((Nat.minFac_dvd b).trans hd)
  obtain ⟨s, hs⟩ := Nat.minFac_dvd b
  have hrs : b.minFac ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [← pow_two, ← hs]
    exact Nat.minFac_sq_le_self (by omega) hb'
  exact ⟨b.minFac, s, hp, hp.two_le.trans hrs, hle, hrs, hb.trans (congrArg (q * ·) hs)⟩

theorem minFac_cube_le_of_moebius_neg {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hm : μ n = -1) : n.minFac ^ 3 ≤ n := by
  obtain ⟨r, s, _, _, ha, hb, he⟩ := factors_of_moebius_neg_composite hn hc hm
  calc
    _ = n.minFac * (n.minFac * n.minFac) := by ring
    _ ≤ n.minFac * (r * s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (ha.trans hb))
    _ = n := he.symm

end Nat

namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

def hits (z p : ℕ) : ℕ :=
  ((Icc 2 z).filter fun q => q.Prime ∧ q ∣ p + 2).card

theorem hits_zero {z p : ℕ} (hz : z < p + 2) (hp : (p + 2).Prime) :
    hits z p = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro q h
  obtain ⟨hi, _, hd⟩ := mem_filter.mp h
  obtain ⟨hl, hu⟩ := mem_Icc.mp hi
  rcases hp.eq_one_or_self_of_dvd q hd with he | he <;> omega

theorem hits_pos {z p : ℕ} (hz : p + 2 ≤ z ^ 3) (hc : ¬ (p + 2).Prime)
    (hm : μ (p + 2) = -1) : 1 ≤ hits z p := by
  have hp := Nat.minFac_prime (show p + 2 ≠ 1 by omega)
  have hle : (p + 2).minFac ≤ z := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.minFac_cube_le_of_moebius_neg (by omega) hc hm).trans hz))
      (Nat.pow_lt_pow_left h (by decide : (3 : ℕ) ≠ 0))
  exact card_pos.mpr ⟨_, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.two_le, hle⟩, hp, Nat.minFac_dvd _⟩⟩

def negWeight (y : ℕ → ℝ) (p : ℕ) : ℝ := if μ (p + 2) = -1 then y p else 0

def baseline (x : ℝ) (z : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primeRows x, negWeight y p * (1 - (hits z p : ℝ))

def overlap (x : ℝ) (z : ℕ) (y : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ primeRows x, negWeight y p * ((hits z p : ℝ) - 1) * (hits z p : ℝ) ^ j

def bound (x : ℝ) (z : ℕ) (y : ℕ → ℝ) (r : ℕ) : ℝ :=
  (r : ℝ) * (r + 1) * baseline x z y + (2 * (r : ℝ) + 1) * overlap x z y 1 -
    overlap x z y 2

def remainder (x : ℝ) (z : ℕ) (y : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ p ∈ primeRows x, negWeight y p * max ((hits z p : ℝ) - 1) 0 *
    (((hits z p : ℝ) - r) * ((hits z p : ℝ) - (r + 1)))

variable {x : ℝ} {z : ℕ} {y : ℕ → ℝ}

def rough (z : ℕ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if hits z p = 0 then negWeight y p else 0

def band (z u : ℕ) := (Ioc z u).filter Nat.Prime

/-- Once the screen reaches the cubic threshold, no composite row with
negative Möbius sign survives. Thus a reading capped above by one has
exactly zero positive excess. -/
theorem rough_cost_zero_of_cube
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ z ^ 3)
    (hy : ∀ p ∈ primeRows x, y p ≤ 1) :
    cost x (rough z y) = 0 := by
  rw [cost]
  apply sum_eq_zero
  intro p hp
  have hw : rough z y p ≤ 1 := by
    unfold rough negWeight
    split_ifs <;> first | exact hy p hp | exact zero_le_one
  by_cases h : (p + 2).Prime
  · rw [excess, primeBit, if_pos h, max_eq_right (sub_nonpos.mpr hw)]
  · rw [excess, primeBit, if_neg h, sub_zero]
    by_cases hk : hits z p = 0
    · by_cases hm : μ (p + 2) = -1
      · have hpos := hits_pos (hn p hp) h hm
        omega
      · simp [rough, negWeight, hk, hm]
    · simp [rough, hk]

/-- At the cubic threshold the rough credit is not an independent
almost-prime statistic: it is exactly the weighted shift-two prime count.
This identity keeps the dyadic endpoints and every proper-power row. -/
theorem rough_credit_eq_weighted_twins
    (hz : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ z ^ 3) :
    credit x (rough z y) =
      ∑ p ∈ primeRows x, y p * primeBit (p + 2) := by
  unfold credit
  apply sum_congr rfl
  intro p hp
  by_cases h : (p + 2).Prime
  · rw [rough, if_pos (hits_zero (hz p hp).1 h), negWeight,
      if_pos (moebius_apply_prime h), primeBit, if_pos h, mul_one]
  · rw [primeBit, if_neg h, mul_zero]
    by_cases hm : μ (p + 2) = -1
    · have hpos := hits_pos (hz p hp).2 h hm
      have hk : hits z p ≠ 0 := by omega
      simp [rough, hk]
    · simp [rough, negWeight, hm]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.rough_cost_zero_of_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rough_cost_zero_of_cube

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.rough_credit_eq_weighted_twins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rough_credit_eq_weighted_twins

theorem rough_surplus (hz : ∀ p ∈ primeRows x, z < p + 2)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    credit x (rough z y) - cost x (rough z y) = credit x y - cost x y := by
  have hw : ∀ p ∈ primeRows x, 0 ≤ rough z y p ∧ rough z y p ≤ 1 := by
    intro p hp
    unfold rough negWeight
    split_ifs <;> first | exact hy p hp | exact ⟨le_rfl, zero_le_one⟩
  rw [screen_bit_sum x _ hw, screen_bit_sum x y hy]
  apply sum_congr rfl
  intro p hp
  by_cases h : (p + 2).Prime
  · rw [rough, if_pos (hits_zero (hz p hp) h), negWeight, if_pos (moebius_apply_prime h)]
  · simp [primeBit, h]

theorem rough_triple {p u : ℕ} (hz : 0 < z) (hu : u ≤ z ^ 2)
    (hn : p + 2 ≤ z ^ 2 * u) (hk : hits z p = 0) (hm : μ (p + 2) = -1)
    (hc : ¬ (p + 2).Prime) :
    ∃ a ∈ band z u, ∃ b ∈ band z u, ∃ c ∈ band z u, p + 2 = a * (b * c) := by
  let a := (p + 2).minFac
  have ha : a.Prime := Nat.minFac_prime (show p + 2 ≠ 1 by omega)
  have hza : z < a := by
    by_contra! h
    have hpos : 0 < hits z p := card_pos.mpr ⟨a, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨ha.two_le, h⟩, ha, Nat.minFac_dvd _⟩⟩
    omega
  obtain ⟨b, c, hb, hc1, hab, hbc, he⟩ :=
    Nat.factors_of_moebius_neg_composite (by omega) hc hm
  change a ≤ b at hab
  change p + 2 = a * (b * c) at he
  have hcu : c ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < z ^ 2)
    calc
      z ^ 2 * c ≤ (a * b) * c := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hza.le (hza.le.trans hab))
      _ = p + 2 := (mul_assoc a b c).trans he.symm
      _ ≤ _ := hn
  have hcp : c.Prime := by
    by_contra h
    have hd : c ∣ p + 2 := by rw [he]; exact dvd_mul_of_dvd_right (dvd_mul_left c b) a
    have hle : a ≤ c.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (show c ≠ 1 by omega)).two_le ((Nat.minFac_dvd c).trans hd)
    exact (not_lt_of_ge ((Nat.minFac_sq_le_self (by omega : 0 < c) h).trans (hcu.trans hu)))
      (Nat.pow_lt_pow_left (hza.trans_le hle) (by decide : (2 : ℕ) ≠ 0))
  exact ⟨a, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hza, by omega⟩, ha⟩,
    b, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hb⟩,
    c, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hcu⟩, hcp⟩, he⟩

/-- Counts all ordered band triples, without testing whether their product minus two is prime. -/
theorem rough_cost {u : ℕ} (hz : 0 < z) (hu : u ≤ z ^ 2)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ z ^ 2 * u) (hy : ∀ p ∈ primeRows x, y p ≤ 1) :
    cost x (rough z y) ≤ ((band z u).card : ℝ) ^ 3 := by
  let S := band z u
  let T := (S ×ˢ (S ×ˢ S)).image (fun t => t.1 * (t.2.1 * t.2.2) - 2)
  have ht : T.card ≤ S.card ^ 3 := by
    apply card_image_le.trans
    rw [card_product, card_product]
    exact le_of_eq (by ring)
  have hc : ((primeRows x).filter fun p => p ∈ T).card ≤ S.card ^ 3 :=
    (card_le_card (fun _ hp => (mem_filter.mp hp).2)).trans ht
  have hc' : (((primeRows x).filter fun p => p ∈ T).card : ℝ) ≤ (S.card : ℝ) ^ 3 := by
    exact_mod_cast hc
  refine le_trans ?_ hc'
  rw [cost, ← sum_boole]
  apply sum_le_sum
  intro p hp
  have hw : rough z y p ≤ 1 := by
    unfold rough negWeight
    split_ifs <;> first | exact hy p hp | exact zero_le_one
  by_cases h : (p + 2).Prime
  · rw [excess, primeBit, if_pos h, max_eq_right (sub_nonpos.mpr hw)]
    split <;> norm_num
  rw [excess, primeBit, if_neg h, sub_zero]
  by_cases ht' : p ∈ T
  · rw [if_pos ht']
    exact max_le hw zero_le_one
  rw [if_neg ht']
  by_cases hk : hits z p = 0
  · by_cases hm : μ (p + 2) = -1
    · obtain ⟨a, ha, b, hb, c, hc₁, he⟩ := rough_triple hz hu (hn p hp) hk hm h
      exfalso
      apply ht'
      refine mem_image.mpr ⟨(a,b,c), mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc₁⟩⟩, ?_⟩
      change a * (b * c) - 2 = p
      omega
    · simp [rough, negWeight, hm]
  · simp [rough, hk]

theorem surplus_ge_rough_credit {u : ℕ} (hz : 0 < z) (hu : u ≤ z ^ 2)
    (hn : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ z ^ 2 * u)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    credit x (rough z y) - ((band z u).card : ℝ) ^ 3 ≤ credit x y - cost x y := by
  rw [← rough_surplus (fun p hp => (hn p hp).1) hy]
  exact sub_le_sub_left (rough_cost hz hu (fun p hp => (hn p hp).2)
    (fun p hp => (hy p hp).2)) _

theorem surplus_exact_cubic (hz : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ z ^ 3)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) (r : ℕ) :
    (r : ℝ) * (r + 1) * (credit x y - cost x y) =
      bound x z y r + remainder x z y r := by
  rw [screen_bit_sum x y hy]
  unfold bound baseline overlap remainder
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases h : (p + 2).Prime
  · have hk := hits_zero (hz p hp).1 h
    simp [primeBit, h, negWeight, moebius_apply_prime h, hk] <;> ring
  by_cases hm : μ (p + 2) = -1
  · have hk : (1 : ℝ) ≤ hits z p := by exact_mod_cast hits_pos (hz p hp).2 h hm
    simp only [primeBit, if_neg h, negWeight, if_pos hm, max_eq_left (sub_nonneg.mpr hk)]
    ring
  · simp [primeBit, h, negWeight, hm]

theorem remainder_nonneg (hy : ∀ p ∈ primeRows x, 0 ≤ y p) (z r : ℕ) :
    0 ≤ remainder x z y r := by
  apply sum_nonneg
  intro p hp
  have hw : 0 ≤ negWeight y p := by
    unfold negWeight
    split
    · exact hy p hp
    · exact le_rfl
  apply mul_nonneg (mul_nonneg hw (le_max_right _ _))
  rcases le_or_gt (hits z p) r with h | h
  · have he : (hits z p : ℝ) ≤ r := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have he : (r : ℝ) + 1 ≤ hits z p := by
      exact_mod_cast (show r + 1 ≤ hits z p by omega)
    exact mul_nonneg (by linarith) (by linarith)

theorem bound_le (hz : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ z ^ 3)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) (r : ℕ) :
    bound x z y r ≤ (r : ℝ) * (r + 1) * (credit x y - cost x y) := by
  rw [surplus_exact_cubic hz hy r]
  exact le_add_of_nonneg_right (remainder_nonneg (fun p hp => (hy p hp).1) z r)

theorem exact_of_three (hz : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ z ^ 3)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1)
    (hs : ∀ p ∈ primeRows x, μ (p + 2) = -1 → y p ≠ 0 → hits z p ≤ 3) :
    6 * (credit x y - cost x y) = bound x z y 2 := by
  have he : remainder x z y 2 = 0 := by
    apply sum_eq_zero
    intro p hp
    by_cases hm : μ (p + 2) = -1
    · by_cases hw : y p = 0
      · simp [negWeight, hw]
      have hl := hs p hp hm hw
      have hk : hits z p = 0 ∨ hits z p = 1 ∨ hits z p = 2 ∨ hits z p = 3 := by omega
      rcases hk with h | h | h | h <;> norm_num [h]
    · simp [negWeight, hm]
  have h := surplus_exact_cubic hz hy 2
  rw [he, add_zero] at h
  norm_num at h
  exact h

/-- Conditional research reduction. The strict moment inequality is open. -/
theorem twins_of_bound (y : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop, ∃ z r : ℕ, (∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ z ^ 3) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧ 0 < bound x z (y x) r) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply frequent_surplus y
  apply h.mono
  rintro x ⟨z, r, hz, hy, hb⟩
  exact sub_pos.mp (pos_of_mul_pos_right (hb.trans_le (bound_le hz hy r)) (by positivity))

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
