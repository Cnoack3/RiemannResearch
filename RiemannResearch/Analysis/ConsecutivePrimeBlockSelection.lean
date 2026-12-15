/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp

/-! # Choosing three consecutive primes in a rank interval

Source: the Compact Orbit question on the uniform log 2 error.
Add the two log steps first and telescope n pairs. The project prime
number theorem then calibrates the average half-span from rank n to 3n.
-/

noncomputable section
open Filter Asymptotics Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open RiemannResearch.NumberTheory.PrimeNumberTheorem

/-- Prime of rank n, starting with rank zero. -/
def rankedPrime (n : ℕ) : Nat.Primes := ⟨nth_prime n, Nat.prime_nth_prime n⟩

theorem rankedPrime_next (n : ℕ) : NextPrime (rankedPrime n) (rankedPrime (n + 1)) := by
  have hs : StrictMono nth_prime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨hs (Nat.lt_succ_self n), ?_⟩
  intro m hm hl
  have he : nth_prime (Nat.count Nat.Prime m) = m := Nat.nth_count hm
  have hlt : n < Nat.count Nat.Prime m := hs.lt_iff_lt.mp (by rw [he]; exact hl)
  exact (hs.monotone hlt).trans_eq he

/-- Each pair of steps telescopes exactly, including the two boundary ranks. -/
theorem primeTriple_block_identity (b n : ℕ) :
    ∑ i ∈ Finset.range n,
      (logPrimeStep (rankedPrime (b + 2 * i)) (rankedPrime (b + 2 * i + 1)) +
       logPrimeStep (rankedPrime (b + 2 * i + 1)) (rankedPrime (b + 2 * i + 2))) =
      Real.log (nth_prime (b + 2 * n)) - Real.log (nth_prime b) := by
  let f : ℕ → ℝ := fun i => Real.log (nth_prime (b + 2 * i))
  have hk := Finset.sum_range_sub f n
  rw [show f 0 = Real.log (nth_prime b) by simp [f]] at hk
  refine Eq.trans (Finset.sum_congr rfl ?_) hk
  intro i _
  simp only [logPrimeStep, rankedPrime, f, show b + 2 * (i + 1) = b + 2 * i + 2 by omega]
  ring

/-- The mean half-span of n disjoint pairs of prime steps. -/
def primeTriplePrice (b n : ℕ) : ℝ :=
  (Real.log (nth_prime (b + 2 * n)) - Real.log (nth_prime b)) / (2 * n)

/-- Selection is made before the height, frequencies, or test are known. -/
theorem exists_primeTriple_of_block (b n : ℕ) (hn : 0 < n) :
    ∃ j : ℕ, b ≤ j ∧ j + 2 ≤ b + 2 * n ∧
      (logPrimeStep (rankedPrime j) (rankedPrime (j + 1)) +
        logPrimeStep (rankedPrime (j + 1)) (rankedPrime (j + 2))) / 2 ≤ primeTriplePrice b n := by
  have h : ∑ i ∈ Finset.range n,
      (logPrimeStep (rankedPrime (b + 2 * i)) (rankedPrime (b + 2 * i + 1)) +
       logPrimeStep (rankedPrime (b + 2 * i + 1)) (rankedPrime (b + 2 * i + 2))) ≤
        ∑ _i ∈ Finset.range n, 2 * primeTriplePrice b n := by
    rw [primeTriple_block_identity, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold primeTriplePrice
    exact le_of_eq (by field_simp)
  obtain ⟨i, hi, hcost⟩ := Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.mpr hn⟩ h
  have hlt := Finset.mem_range.mp hi
  exact ⟨b + 2 * i, by omega, by omega, by linarith only [hcost]⟩

/-- In a block from n to 3n, n times the mean half-span tends to log(3)/2. -/
theorem primeTriplePrice_asymptotic :
    Tendsto (fun n : ℕ => (n : ℝ) * primeTriplePrice n n) atTop (𝓝 (Real.log 3 / 2)) := by
  have hpn : Tendsto (fun n : ℕ => (nth_prime n : ℝ) / (n * Real.log n)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one _).mp nth_prime_asymp
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
    exact (mul_pos (by positivity) hl).ne'
  have h3 : Tendsto (fun n : ℕ => n + 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n (2 * n)) tendsto_id
  have hl : Tendsto (fun n : ℕ => Real.log 3 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n : ℕ => (nth_prime (n + 2 * n) : ℝ) / nth_prime n) atTop (𝓝 3) := by
    have hh := ((hpn.comp h3).div hpn one_ne_zero).mul ((hl.add_const 1).const_mul 3)
    rw [show (1 : ℝ) / 1 * (3 * (0 + 1)) = 3 by norm_num] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 := zero_lt_one.trans hn'
    have hn3 : 0 < Real.log (3 * n) := Real.log_pos (by linarith)
    have hn1 := Real.log_pos hn'
    have hp : (0 : ℝ) < nth_prime n := by exact_mod_cast (Nat.prime_nth_prime n).pos
    simp only [Pi.div_apply, Function.comp_apply]
    rw [show ((n + 2 * n : ℕ) : ℝ) = 3 * n by push_cast; ring]
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hn0.ne'] at hn3 ⊢
    field_simp
  have hlog := ((Real.continuousAt_log (by norm_num : (3 : ℝ) ≠ 0)).tendsto.comp hr).div_const 2
  apply hlog.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp (k : ℕ) : (0 : ℝ) < nth_prime k := by exact_mod_cast (Nat.prime_nth_prime k).pos
  simp only [Function.comp_apply, primeTriplePrice, Real.log_div (hp _).ne' (hp _).ne']
  field_simp

/-- Every sufficiently late block has a triple giving O(T/(n N(T))) error
simultaneously for every height and every frequency pair. -/
theorem consecutive_block_reconstruction {C : ℝ} (hC : Real.log 3 / 2 < C) :
    ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, n ≤ j ∧ j + 2 ≤ 3 * n ∧
      ∀ T : ℝ, 0 ≤ T → ∀ ξ η : ℝ,
        ‖roundedThreePrimeSample T (rankedPrime j) (rankedPrime (j + 1)) (rankedPrime (j + 2)) ξ η -
          unfoldedAdjacentGapTransform T ξ η‖ ≤ (C / n) * (T / (Ncount 0 T : ℝ)) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), primeTriplePrice_asymptotic.eventually_lt_const hC]
    with n hn hc
  obtain ⟨j, hj, hj', hjc⟩ := exists_primeTriple_of_block n n hn
  refine ⟨j, hj, by omega, ?_⟩
  intro T ht ξ η
  apply (roundedThreePrimeSample_error ht _ _ _ (rankedPrime_next j).1
    (rankedPrime_next (j + 1)).1 ξ η).trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg ht (Nat.cast_nonneg _))
  exact hjc.trans ((le_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr
    (by rw [mul_comm]; exact hc.le))

/-- The gain in mesh comes with a controlled order. The logarithmic lower
bound uses the integer spacing p + 1 ≤ q. -/
theorem roundedOrder_prime_le {p q : Nat.Primes} (hpq : (p : ℕ) < q) (x : ℝ) :
    |(roundedOrder (logPrimeStep p q) x : ℝ)| ≤ (q : ℝ) * |x| + 1 / 2 := by
  let s := logPrimeStep p q
  have hs : 0 < s := logPrimeStep_pos hpq
  have hp : (0 : ℝ) < p := by exact_mod_cast p.property.pos
  have hq : (0 : ℝ) < q := by exact_mod_cast q.property.pos
  have hgap : 1 ≤ (q : ℝ) * s := by
    have hl := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hp.ne' hq.ne'] at hl
    have h := mul_le_mul_of_nonneg_right hl hq.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hq.ne'] at h
    have hg : (p : ℝ) + 1 ≤ q := by exact_mod_cast (show (p : ℕ) + 1 ≤ q from hpq)
    dsimp [s, logPrimeStep]
    linarith only [h, hg]
  let k : ℝ := roundedOrder s x
  have hb : |k| * s ≤ s / 2 + |x| := by
    calc
      _ = |k * s| := by rw [abs_mul, abs_of_pos hs]
      _ = |k * s - x + x| := by rw [sub_add_cancel]
      _ ≤ |k * s - x| + |x| := abs_add_le _ _
      _ ≤ _ := add_le_add (roundedOrder_error hs x) le_rfl
  apply le_of_mul_le_mul_right _ hs
  exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hgap (abs_nonneg x)])

/-- Simultaneous order budget for a triple in the selected block, expressed
using the last prime in the allowed range. -/
theorem block_order_budget {j n : ℕ} (hj : j + 2 ≤ 3 * n) (x y : ℝ) :
    let s := logPrimeStep (rankedPrime j) (rankedPrime (j + 1))
    let t := logPrimeStep (rankedPrime (j + 1)) (rankedPrime (j + 2))
    |(roundedOrder s x : ℝ)| + |(roundedOrder t y : ℝ)| ≤
      (nth_prime (3 * n) : ℝ) * (|x| + |y|) + 1 := by
  intro s t
  have hmono : StrictMono nth_prime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hle (i : ℕ) (hi : i ≤ 3 * n) (z : ℝ) :
      (rankedPrime i : ℝ) * |z| ≤ (nth_prime (3 * n) : ℝ) * |z| :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmono.monotone hi)) (abs_nonneg z)
  have h₁ : |(roundedOrder s x : ℝ)| ≤ (rankedPrime (j + 1) : ℝ) * |x| + 1 / 2 :=
    roundedOrder_prime_le (rankedPrime_next j).1 x
  have h₂ : |(roundedOrder t y : ℝ)| ≤ (rankedPrime (j + 2) : ℝ) * |y| + 1 / 2 :=
    roundedOrder_prime_le (rankedPrime_next (j + 1)).1 y
  linarith only [h₁, h₂, hle (j + 1) (by omega) x, hle (j + 2) hj y]

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.block_order_budget'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms block_order_budget

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.primeTriple_block_identity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeTriple_block_identity

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.exists_primeTriple_of_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_primeTriple_of_block

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.primeTriplePrice_asymptotic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms primeTriplePrice_asymptotic

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.consecutive_block_reconstruction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms consecutive_block_reconstruction

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
