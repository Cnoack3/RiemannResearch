/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeMultiplicity
import RiemannResearch.Analysis.QuadraticSelbergHarmonicTail
import RiemannResearch.Analysis.QuadraticSelbergRealPeak
import RiemannResearch.Analysis.QuadraticSelbergReciprocal
import RiemannResearch.Analysis.QuadraticSelbergMultiplicity
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Bounding the full mass of the localized spectrum

Work first on an arbitrary finite set of zeros and an arbitrary finite
prefix of the digamma expansion. This permits reversing the order of
summation without any hypotheses about uniformity in the ordinate.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

open Zeta23
open LiCriterion (NontrivialZero)
open scoped Topology

private def rwgt (ρ : NontrivialZero) : ℝ :=
  (zeroMult ρ.val : ℝ) / (1/4 + ρ.val.im ^ 2)

private def localCost (ρ : NontrivialZero) (n : ℕ) : ℝ :=
  ρ.val.im ^ 2 / (((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)^2 + ρ.val.im ^ 2))

private theorem rwgt_nn (ρ : NontrivialZero) : 0 ≤ rwgt ρ := by
  unfold rwgt
  positivity

private theorem mass_one (ρ : NontrivialZero) :
    charge ρ ≤ 6 * rwgt ρ * ((zeroMult ρ.val : ℝ) - 1) := by
  have hm : (1 : ℝ) ≤ (zeroMult ρ.val : ℝ) := by
    exact_mod_cast zetaSeam.one_le_mult ρ.val ρ.property
  have hs : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hb : 3 - 2 * Real.sqrt 2 * Real.cos (ρ.val.im * Real.log 2) ≤ 6 := by
    linarith only [hs, mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (ρ.val.im * Real.log 2))
      (show 0 ≤ 2 * Real.sqrt 2 by positivity)]
  unfold charge multiplier rwgt
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb
    (by positivity : 0 ≤ 1 / 4 + ρ.val.im ^ 2))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hm))).trans_eq ?_
  ring

private theorem width_control (rh : RiemannHypothesis)
    (S : Finset NontrivialZero) (n : ℕ) (hn : 2 ≤ n) :
    ∑ ρ ∈ S, rwgt ρ * localCost ρ n ≤
      3 / 11 * ((_root_.harmonic n : ℝ) / (((n : ℝ) + 1)^2)) := by
  let b := (n : ℝ) + 1
  let a := 2 * b - 1 / 2
  have hb : 3 ≤ b := by
    unfold b
    linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have ha : 1 / 2 < a := by unfold a; linarith
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hs := PrimeMultiplicity.prime_sum rh ha 0
  have hsum := hs.summable.sum_le_tsum S (fun ρ _ =>
    mul_nonneg (Nat.cast_nonneg _) (PrimeMultiplicity.kernel_nonneg _ _))
  rw [hs.tsum_eq] at hsum
  have hp' : PrimeMultiplicity.prime a 0 ≤ a * (_root_.harmonic n : ℝ) / 2 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, b, a] using
      prime_real_bound (n+1) (by omega)
  have hnn : 0 ≤ (_root_.harmonic n : ℝ) := by
    unfold _root_.harmonic
    positivity
  refine le_trans (b := PrimeMultiplicity.prime a 0 / (a^2 * b)) ?_ ?_
  · refine (le_div_iff₀ (by positivity)).mpr ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun ρ _ => ?_).trans hsum
    let t := ρ.val.im
    have hm : rwgt ρ * t^2 ≤ (zeroMult ρ.val : ℝ) := by
      unfold rwgt
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      unfold t
      nlinarith only [Nat.cast_nonneg (α := ℝ) (zeroMult ρ.val)]
    have hden : a^2 + t^2 ≤ 4 * b^2 + t^2 := by
      unfold a
      nlinarith
    rw [PrimeMultiplicity.kernel, zero_sub, neg_sq]
    change rwgt ρ * (t^2 / (b * (4 * b^2 + t^2))) * (a^2 * b) ≤
      (zeroMult ρ.val : ℝ) * (a^2 / (a^2 + t^2))
    calc
      _ = rwgt ρ * t^2 * (a^2 / (4 * b^2 + t^2)) := by field_simp
      _ ≤ _ := mul_le_mul hm
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden)
        (by positivity) (Nat.cast_nonneg _)
  · refine (div_le_div_of_nonneg_right hp' (by positivity : 0 ≤ a^2 * b)).trans ?_
    change _ ≤ 3 / 11 * ((_root_.harmonic n : ℝ) / b^2)
    have hba : 11 * b ≤ 6 * a := by unfold a; linarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hba hnn]

private theorem cost_head (S : Finset NontrivialZero) (n : ℕ) :
    ∑ ρ ∈ S, rwgt ρ * localCost ρ n ≤ (∑ ρ ∈ S, rwgt ρ) / ((n : ℝ) + 1) := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun ρ _ => ?_
  rw [div_eq_mul_one_div (rwgt ρ)]
  apply mul_le_mul_of_nonneg_left _ (rwgt_nn ρ)
  unfold localCost
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [show 0 ≤ ((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)^2) by positivity]

private theorem prefix_bound (rh : RiemannHypothesis) (S : Finset NontrivialZero) (N : ℕ) :
    ∑ ρ ∈ S, rwgt ρ * (∑ n ∈ Finset.range (N+2), localCost ρ n) ≤
      (3 / 2) * (∑ ρ ∈ S, rwgt ρ) + 15/44 := by
  let D := ∑ ρ ∈ S, rwgt ρ
  let f (n : ℕ) := if 2 ≤ n then (_root_.harmonic n : ℝ) / (((n : ℝ) + 1)^2) else 0
  let g (n : ℕ) := ((if n = 0 then D else 0) + (if n = 1 then D / 2 else 0)) +
    3 / 11 * f n
  have h (n : ℕ) : (∑ ρ ∈ S, rwgt ρ * localCost ρ n) ≤ g n := by
    by_cases hn : 2 ≤ n
    · simpa only [g, f, if_pos hn, if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
        zero_add] using width_control rh S n hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · simpa [g, f, D] using cost_head S 0
    · simpa [g, f, D, one_add_one_eq_two] using cost_head S 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun n _ => h n).trans ?_
  simp only [g, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum, Finset.mem_range,
    if_pos (show 0 < N+2 by omega), if_pos (show 1 < N+2 by omega)]
  have hf : (∑ n ∈ Finset.range (N+2), f n) ≤ 5 / 4 := harmonic_tail_sq _
  change _ ≤ 3 / 2 * D + 15 / 44
  linarith only [hf]

private theorem finite_bound (rh : RiemannHypothesis)
    (hm : ∀ ρ : NontrivialZero, ∃ s : ℝ, HasSum (localCost ρ) s ∧
      (zeroMult ρ.val : ℝ) - 1 ≤ 5 / 4 + 3 / 4 * s)
    (S : Finset NontrivialZero) :
    ∑ ρ ∈ S, charge ρ ≤ 6 * (19/8 * (∑ ρ ∈ S, rwgt ρ) + 45/176) := by
  choose s hs hle using hm
  have ht : Tendsto (fun N : ℕ =>
      ∑ ρ ∈ S, rwgt ρ * (∑ n ∈ Finset.range (N+2), localCost ρ n)) atTop
      (𝓝 (∑ ρ ∈ S, rwgt ρ * s ρ)) :=
    tendsto_finsetSum S fun ρ _ =>
      ((hs ρ).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).const_mul _
  have hc := le_of_tendsto ht (Eventually.of_forall (prefix_bound rh S))
  have hi (ρ : NontrivialZero) : charge ρ ≤ 6 * (5 / 4 * rwgt ρ + 3 / 4 * (rwgt ρ * s ρ)) := by
    refine (mass_one ρ).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hle ρ) (rwgt_nn ρ)]
  refine (Finset.sum_le_sum fun ρ _ => hi ρ).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [hc]

private theorem bound_from_moments (rh : RiemannHypothesis)
    (hm : ∀ ρ : NontrivialZero, ∃ s : ℝ, HasSum (localCost ρ) s ∧
      (zeroMult ρ.val : ℝ) - 1 ≤ 5 / 4 + 3 / 4 * s)
    (hd : ∃ D : ℝ, D ≤ 231 / 5000 ∧ HasSum rwgt D) :
    totalCharge < 11 / 5 := by
  obtain ⟨D, hd', hD⟩ := hd
  refine lt_of_le_of_lt (b := 6 * (19/8 * D + 45/176)) ?_ (by linarith only [hd'])
  apply le_of_tendsto summable_charge.hasSum
  filter_upwards [] with S
  have hs := hD.summable.sum_le_tsum S (fun ρ _ => rwgt_nn ρ)
  rw [hD.tsum_eq] at hs
  exact (finite_bound rh hm S).trans (by linarith)

/-- The dyadic residual has limiting upper envelope below 11/5. This
estimate uses all distinct nontrivial zeros and their analytic orders. -/
theorem totalCharge_lt (rh : RiemannHypothesis) : totalCharge < 11 / 5 :=
  bound_from_moments rh (multiplicity_majorant rh) (reciprocal_bound rh)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.totalCharge_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms totalCharge_lt

end RiemannResearch.Analysis.QuadraticSelbergWindow
