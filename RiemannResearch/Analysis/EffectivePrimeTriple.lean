/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualThreePrimeAdjacentGaps
import RiemannResearch.Analysis.ConsecutivePrimeBlockSelection
import RiemannResearch.NumberTheory.DivisorEscapePrimeTail
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Consequences
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Effective prime selection for microscopic two-gap reconstruction

Source: the Compact Orbit question on the rank needed for a prescribed error.
Index the block by a numerical cutoff, using the unconditional prime count
on (M,32M]. The chosen rank works for every height and frequency pair.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open RiemannResearch.NumberTheory.PrimeNumberTheorem
open RiemannResearch.NumberTheory.DivisorEscapeTail

/-- Both prime steps together, with the factor one half from nearest-integer rounding. -/
def tripleHalfSpan (j : ℕ) : ℝ :=
  (logPrimeStep (rankedPrime j) (rankedPrime (j + 1)) +
    logPrimeStep (rankedPrime (j + 1)) (rankedPrime (j + 2))) / 2

/-- A uniform finite search interval, including explicit bounds on the ranks. -/
theorem effective_primeTriple (M : ℕ) (hM : 32 ≤ M) :
    ∃ j : ℕ, M.primeCounting ≤ j ∧ j + 2 < (32 * M).primeCounting ∧
      M < nth_prime j ∧ nth_prime (j + 2) ≤ 32 * M ∧
      tripleHalfSpan j ≤ Real.log M / M := by
  have hm : (32 : ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0 : ℝ) < M := by linarith
  have hl : 0 < Real.log M := Real.log_pos (by linarith)
  let x : ℝ := M / Real.log M
  have hx : 6 ≤ x := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < (M : ℝ) / 8 by positivity)
    rw [Real.log_div hm0.ne' (by norm_num),
      show Real.log (8 : ℝ) = 3 * Real.log 2 by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num] at ht
    apply (le_div_iff₀ hl).mpr
    linarith only [ht, hm, Real.log_two_lt_d9]
  let n := ⌈(7/4 : ℝ) * x⌉₊
  have hlo : 7/4 * x ≤ (n : ℝ) := Nat.le_ceil _
  have hhi : (n : ℝ) < 7/4 * x + 1 := Nat.ceil_lt_add_one (by linarith only [hx])
  have hn : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith only [hlo, hx])
  let b := M.primeCounting
  have hcount : 4 * x ≤ ((32 * M).primeCounting : ℝ) - (b : ℝ) := by
    rw [show 4 * x = 4 * M / Real.log M by unfold x; ring]
    exact prime_interval_count_lower M hM
  have hjump : b + 2 * n + 1 ≤ (32 * M).primeCounting := by
    have h : (b : ℝ) + 2 * (n : ℝ) + 1 ≤ ((32 * M).primeCounting : ℝ) := by
      linarith only [hcount, hx, hhi]
    exact_mod_cast h
  have hs : StrictMono nth_prime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hb : M < nth_prime b := by
    by_contra! h
    have hu := Nat.monotone_primeCounting h
    rw [pi_nth_prime] at hu
    exact Nat.not_succ_le_self b hu
  have hend : nth_prime (b + 2 * n) ≤ 32 * M := by
    by_contra! h
    have hu := Nat.monotone_primeCounting' (show 32 * M + 1 ≤ nth_prime (b + 2 * n) from h)
    change (32 * M).primeCounting ≤ (Nat.nth Nat.Prime (b + 2 * n)).primeCounting' at hu
    rw [Nat.primeCounting'_nth_eq] at hu
    omega
  obtain ⟨j, hj, hj', hprice⟩ := exists_primeTriple_of_block b n hn
  refine ⟨j, hj, by omega, hb.trans_le (hs.monotone hj), (hs.monotone hj').trans hend,
    hprice.trans ?_⟩
  have hnum : Real.log (nth_prime (b + 2 * n)) - Real.log (nth_prime b) ≤ 7/2 := by
    have hm' : (M : ℝ) ≤ nth_prime b := by exact_mod_cast hb.le
    have hem : (nth_prime (b + 2 * n) : ℝ) ≤ 32 * (M : ℝ) := by exact_mod_cast hend
    have hp : (0 : ℝ) < nth_prime (b + 2 * n) := by exact_mod_cast (Nat.prime_nth_prime _).pos
    have hu := Real.log_le_log hp hem
    rw [Real.log_mul (by norm_num) hm0.ne',
      show Real.log (32 : ℝ) = 5 * Real.log 2 by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num] at hu
    linarith only [hu, Real.log_le_log hm0 hm', Real.log_two_lt_d9]
  unfold primeTriplePrice
  apply (div_le_div_iff₀ (by positivity) hm0).mpr
  unfold x at hlo
  rw [← mul_div_assoc, div_le_iff₀ hl] at hlo
  linarith only [mul_le_mul_of_nonneg_right hnum hm0.le, hlo]

/-- Explicit cutoff for a reciprocal accuracy parameter A. -/
def tripleCutoff (A : ℝ) : ℕ := max 32 ⌈2 * A * Real.log A⌉₊

theorem tripleCutoff_price {A : ℝ} (hA : 1 ≤ A) {M : ℕ} (hM : tripleCutoff A ≤ M) :
    Real.log M / M ≤ 1 / A := by
  have hp : 0 < A := by linarith
  have hm : (0 : ℝ) < M := by
    exact_mod_cast (show 0 < M from (by norm_num : 0 < 32).trans_le (le_trans (le_max_left _ _) hM))
  have hm' : 2 * A * Real.log A ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hM))
  have h := Real.log_le_sub_one_of_pos (show 0 < (M : ℝ) / (2 * A) by positivity)
  rw [Real.log_div hm.ne' (by positivity), Real.log_mul (by norm_num) hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * A by positivity)
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ (by positivity)] at h'
  apply (div_le_div_iff₀ hm hp).mpr
  linarith only [hm', h', mul_le_mul_of_nonneg_right (Real.log_two_lt_d9.le) hp.le, hp]

/-- At a prescribed positive tolerance, one triple handles the entire frequency plane.
The same estimate bounds both integer orders, even at microscopic frequencies. -/
theorem effective_reconstruction {T ε : ℝ} (ht : 0 ≤ T) (hε : 0 < ε)
    {M : ℕ} (hm : tripleCutoff (max 1 (T / (Ncount 0 T : ℝ) / ε)) ≤ M) :
    ∃ j : ℕ, M < nth_prime j ∧ nth_prime (j + 2) ≤ 32 * M ∧
      ∀ ξ η : ℝ,
        let p := rankedPrime j
        let q := rankedPrime (j + 1)
        let r := rankedPrime (j + 2)
        let s := Real.log T / (2 * Real.pi)
        ‖roundedThreePrimeSample T p q r ξ η - unfoldedAdjacentGapTransform T ξ η‖ ≤ ε ∧
        |(roundedOrder (logPrimeStep p q) (ξ * s) : ℝ)| +
          |(roundedOrder (logPrimeStep q r) (η * s) : ℝ)| ≤
          32 * (M : ℝ) * (|ξ * s| + |η * s|) + 1 := by
  let D := T / (Ncount 0 T : ℝ)
  let A := max 1 (D / ε)
  have hA : 1 ≤ A := le_max_left _ _
  have hpos : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨j, -, -, hj, hr, hc⟩ := effective_primeTriple M ((le_max_left _ _).trans hm)
  refine ⟨j, hj, hr, ?_⟩
  intro ξ η p q r s
  have hpq : (p : ℕ) < q := (rankedPrime_next j).1
  have hqr : (q : ℕ) < r := (rankedPrime_next (j + 1)).1
  constructor
  · refine (roundedThreePrimeSample_error ht p q r hpq hqr ξ η).trans ?_
    have hD : D ≤ A * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
    have hD' : 0 ≤ D := div_nonneg ht (Nat.cast_nonneg _)
    calc
      tripleHalfSpan j * D ≤ (1 / A) * D :=
        mul_le_mul_of_nonneg_right (hc.trans (tripleCutoff_price hA hm)) hD'
      _ ≤ (1 / A) * (A * ε) := by gcongr
      _ = ε := by field_simp
  · have hq : (q : ℝ) ≤ 32 * (M : ℝ) := by
      exact_mod_cast (show (q : ℕ) ≤ 32 * M from hqr.le.trans hr)
    have hr' : (r : ℝ) ≤ 32 * (M : ℝ) := by exact_mod_cast (show (r : ℕ) ≤ 32 * M from hr)
    linarith only [roundedOrder_prime_le hpq (ξ * s), roundedOrder_prime_le hqr (η * s),
      mul_le_mul_of_nonneg_right hq (abs_nonneg (ξ * s)),
      mul_le_mul_of_nonneg_right hr' (abs_nonneg (η * s))]

/-- The search needs only integer cross products. No comparison between
floating-point logarithms is required when selecting a rank. -/
theorem tripleHalfSpan_le_iff (j i : ℕ) :
    tripleHalfSpan j ≤ tripleHalfSpan i ↔
      nth_prime (j + 2) * nth_prime i ≤ nth_prime (i + 2) * nth_prime j := by
  have hp (n : ℕ) : (0 : ℝ) < nth_prime n := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have he (n : ℕ) : tripleHalfSpan n =
      Real.log ((nth_prime (n + 2) : ℝ) / nth_prime n) / 2 := by
    rw [Real.log_div (hp _).ne' (hp _).ne']
    simp only [tripleHalfSpan, logPrimeStep, rankedPrime]
    ring
  rw [he, he, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    Real.log_le_log_iff (div_pos (hp _) (hp _)) (div_pos (hp _) (hp _)),
    div_le_div_iff₀ (hp _) (hp _)]
  norm_cast

/-- Every minimizer of the outer prime ratio in this finite interval
has the required accuracy. Ties may be resolved in any order. -/
theorem tripleHalfSpan_of_minimal {M j : ℕ} (hM : 32 ≤ M)
    (h : ∀ i : ℕ, M.primeCounting ≤ i → i + 2 < (32*M).primeCounting →
      nth_prime (j + 2) * nth_prime i ≤ nth_prime (i + 2) * nth_prime j) :
    tripleHalfSpan j ≤ Real.log M / M := by
  obtain ⟨i,hi,hj,-,-,he⟩ := effective_primeTriple M hM
  exact ((tripleHalfSpan_le_iff j i).mpr (h i hi hj)).trans he

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.tripleHalfSpan_le_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tripleHalfSpan_le_iff

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.effective_reconstruction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms effective_reconstruction

/--
info: 'RiemannResearch.Analysis.ActualInfinitePrimeTorus.effective_primeTriple'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms effective_primeTriple

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
