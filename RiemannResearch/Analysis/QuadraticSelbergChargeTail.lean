/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergMass
import RiemannResearch.Analysis.QuadraticSelbergRealPeak
import RiemannResearch.Analysis.QuadraticSelbergHarmonicTail
import RiemannResearch.Analysis.QuadraticSelbergSmallPrimes
import RiemannResearch.Analysis.QuadraticSelbergLowFrequency
import RiemannResearch.Analysis.QuadraticSelbergFixedPrime
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# An explicit tail for quadratic Selberg charges

At height A = 2K - 1/2 a Poisson kernel at the real argument 2K
majorizes the reciprocal weights beyond A. Applying the finite charge
bound with the same splitting index K gives a bound in terms of harmonic
numbers alone. The tail estimate takes only RH and the numerical cutoff.
A separate corollary records exactly what a simple low window supplies
for the upper bound on the sine average at log 2.
-/

noncomputable section
open Filter Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open PrimeMultiplicity

def tailHeight (K : ℕ) : ℝ := 2 * (K : ℝ) - 1 / 2

def chargeTail (K : ℕ) : ℝ :=
  ∑' ρ : NontrivialZero, if tailHeight K < |ρ.val.im| then charge ρ else 0

def tailBudget (K : ℕ) : ℝ :=
  6 * ((3 / 4 * (_root_.harmonic K : ℝ) - 13 / 10) *
    (((_root_.harmonic (K - 1) : ℝ) - 8 / 5) / tailHeight K) +
    9 / 44 * (((_root_.harmonic K : ℝ) - 3 / 5) / K))

private theorem summable_cut (P : NontrivialZero → Prop) [DecidablePred P] :
    Summable (fun ρ => if P ρ then charge ρ else 0) := by
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) summable_charge
  · split_ifs
    · exact charge_nonneg ρ
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact charge_nonneg ρ

/-- The endpoint belongs to the low window. The identity takes no
hypothesis on multiplicities. -/
theorem charge_partition (K : ℕ) :
    totalCharge = (∑' ρ : NontrivialZero,
      if |ρ.val.im| ≤ tailHeight K then charge ρ else 0) + chargeTail K := by
  have hs := summable_cut (fun ρ => |ρ.val.im| ≤ tailHeight K)
  have ht := summable_cut (fun ρ => tailHeight K < |ρ.val.im|)
  rw [chargeTail, ← hs.tsum_add ht]
  apply tsum_congr
  intro ρ
  by_cases h : |ρ.val.im| ≤ tailHeight K
  · simp [h, not_lt.mpr h]
  · simp [h, lt_of_not_ge h]

private theorem reciprocal_tail (rh : RiemannHypothesis) {K : ℕ} (hK : 17 ≤ K)
    (S : Finset NontrivialZero) (hS : ∀ ρ ∈ S, tailHeight K < |ρ.val.im|) :
    (∑ ρ ∈ S, (zeroMult ρ.val : ℝ) / (1 / 4 + ρ.val.im ^ 2)) ≤
      ((_root_.harmonic (K - 1) : ℝ) - 8 / 5) / tailHeight K := by
  let a := tailHeight K
  have ha : 1 / 2 < a := by
    unfold a tailHeight
    linarith only [show (17 : ℝ) ≤ K by exact_mod_cast hK]
  have ha' : 0 < a := by linarith only [ha]
  have hs := prime_sum rh ha 0
  have hu := hs.summable.sum_le_tsum S (fun ρ _ =>
    mul_nonneg (Nat.cast_nonneg _) (kernel_nonneg _ _))
  rw [hs.tsum_eq] at hu
  have hb : prime a 0 ≤ a * ((_root_.harmonic (K - 1) : ℝ) - 8 / 5) / 2 :=
    prime_real_shifted K hK
  refine le_trans (b := 2 * prime a 0 / a^2) ?_ ?_
  · refine (le_div_iff₀ (by positivity)).mpr ?_
    rw [Finset.sum_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hsq : a ^ 2 ≤ ρ.val.im ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ ha'.le (hS ρ hρ).le 2
    rw [kernel, zero_sub, neg_sq]
    have hk : a ^ 2 / (1 / 4 + ρ.val.im ^ 2) ≤ 2 * (a ^ 2 / (a ^ 2 + ρ.val.im ^ 2)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg a), sq_nonneg a]
    convert mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (zeroMult ρ.val)) using 1 <;>
      ring
  · change _ ≤ _ / a
    field_simp
    linarith only [hb]

theorem chargeTail_le (rh : RiemannHypothesis) {K : ℕ} (hK : 17 ≤ K) :
    chargeTail K ≤ tailBudget K := by
  have ht := summable_cut (fun ρ => tailHeight K < |ρ.val.im|)
  apply le_of_tendsto ht.hasSum
  filter_upwards [] with S
  rw [← Finset.sum_filter]
  let A := S.filter (fun ρ => tailHeight K < |ρ.val.im|)
  have hm := reciprocal_tail rh hK A (fun _ h => (Finset.mem_filter.mp h).2)
  have hp : 0 ≤ 3 / 4 * (_root_.harmonic K : ℝ) - 13 / 10 := by
    linarith only [harmonic_after_sixteen K (by omega)]
  refine (finite_charge_bound rh (K := K) (by omega) A).trans ?_
  unfold tailBudget
  linarith only [mul_le_mul_of_nonneg_left hm hp]

theorem charge_le_of_low_simple (rh : RiemannHypothesis) {K : ℕ} (hK : 17 ≤ K)
    (h : ∀ ρ : NontrivialZero, |ρ.val.im| ≤ tailHeight K → zeroMult ρ.val = 1) :
    totalCharge ≤ tailBudget K := by
  have hz (ρ : NontrivialZero) :
      (if |ρ.val.im| ≤ tailHeight K then charge ρ else 0) = 0 := by
    split_ifs with hρ
    · simp [charge, h ρ hρ]
    · rfl
  rw [charge_partition K, tsum_congr hz, tsum_zero, zero_add]
  exact chargeTail_le rh hK

theorem two_le_of_low_simple (rh : RiemannHypothesis) {K : ℕ} (hK : 17 ≤ K)
    (h : ∀ ρ : NontrivialZero, |ρ.val.im| ≤ tailHeight K → zeroMult ρ.val = 1)
    {r : ℝ} (ht : Tendsto (sineResponse residual 2) atTop (𝓝 r)) :
    r ≤ Real.log 2 * tailBudget K ^ 2 :=
  (two_le_charge_sq rh ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ totalCharge_nonneg (charge_le_of_low_simple rh hK h) 2)
    (Real.log_pos (by norm_num)).le)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.charge_partition' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms charge_partition

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.chargeTail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chargeTail_le

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.charge_le_of_low_simple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms charge_le_of_low_simple

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_le_of_low_simple' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_le_of_low_simple

end RiemannResearch.Analysis.QuadraticSelbergWindow
