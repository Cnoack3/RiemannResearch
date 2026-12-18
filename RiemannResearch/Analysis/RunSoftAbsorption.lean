/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunSoftTransport
import RiemannResearch.Analysis.EndpointTransport
import RiemannResearch.Analysis.GaussianPrimeCancellation
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunTransfer
import RiemannResearch.Analysis.RunFiniteDifference
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.RunJumpBand
import RiemannResearch.Analysis.RunHalfFrequency
import RiemannResearch.Analysis.RunIncrementSpectrum
import RiemannResearch.Analysis.RunProgressions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Global absorption of continuous prime readings

Under RH the exceptional observations have finite support even when the
progression, slope and threshold all change with the observation. The
explicit sufficient cutoff uses only the cost of the Gaussian estimate.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray ActualZeroOrdinate
open RiemannResearch.Analysis.EndpointTransport

/-- Use the first-zero bracket on the whole positive zero set. -/
theorem runReading_ordinate_rate (hr : RiemannHypothesis) {j : ℕ} {h r : ℝ}
    (hj : 4 ≤ j) (hw : 4 ≤ h / (j : ℝ)) (h₁ : 0 ≤ r)
    (h₂ : 4 * r ≤ (351 / 25 : ℝ) ^ 2) (h₃ : 10 * r ≤ (j : ℝ)) :
    |runReading j h - 1 / 2| ≤ cancellationCost r * Real.exp (-r * (h / j)) := by
  refine runReading_gap hr h₁ ?_ hj h₃ hw
  intro z
  have hz : 351 / 25 ≤ z.1.im := by
    by_cases h : z.1.im ≤ 15
    · exact (XiEvenGridZeroWindow.first_ordinate_bracket
        (mem_cutoff_iff_zeta.mpr ⟨z.2.1, z.2.2, h⟩)).1.le
    · linarith
  exact h₂.trans (pow_le_pow_left₀ (by norm_num) hz 2)

/-- A common exponential envelope on the original, unsplit schedule. -/
theorem sampled_run_envelope (hr : RiemannHypothesis) {n : ℕ} (hw : 4 ≤ runBandwidth n) :
    |sampled runReading n - 1 / 2| ≤
      cancellationCost (2 / 5) * Real.exp (-(2 / 5) * runBandwidth n) := by
  have h : (4 : ℝ) ≤ runSlope n := by exact_mod_cast runSlope_ge n
  exact runReading_ordinate_rate hr (runSlope_ge n) hw (by norm_num : (0 : ℝ) ≤ 2 / 5)
    (by norm_num) (by linarith)

/-- For n ≥ 25 B², the bandwidth is at least B. -/
theorem bandwidth_of_square {B : ℝ} {n : ℕ} (hn : 0 < n) (hb : 25 * B ^ 2 ≤ n) :
    B ≤ runBandwidth n := by
  have hp : 0 < (runSlope n : ℝ) := by
    exact_mod_cast (show 0 < runSlope n from lt_of_lt_of_le (by decide) (runSlope_ge n))
  have hs : (runSlope n : ℝ) ^ 2 ≤ 25 * (n : ℝ) := by exact_mod_cast runSlope_sq_le hn
  apply (le_div_iff₀ hp).mpr
  linarith only [hb, hs, sq_nonneg ((runSlope n : ℝ) - 25 * B), le_runCenter n]

def absorptionWidth : ℝ :=
  max 4 ((5 / 2) * Real.log (1 + 2 * cancellationCost (2 / 5)))

theorem absorbed_reading (hr : RiemannHypothesis) {n : ℕ}
    (hn : 25 * absorptionWidth ^ 2 ≤ (n : ℝ)) : |sampled runReading n - 1 / 2| < 1 / 2 := by
  have h₀ : 4 ≤ absorptionWidth := le_max_left _ _
  have hpos : 0 < n := by
    have : (0 : ℝ) < n := by nlinarith only [hn, h₀]
    exact_mod_cast this
  have hw := bandwidth_of_square hpos hn
  refine (sampled_run_envelope hr (h₀.trans hw)).trans_lt ?_
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  have hc := cancellationCost_nonneg (2 / 5)
  have hl := (show (5 / 2) * Real.log (1 + 2 * cancellationCost (2 / 5)) ≤ absorptionWidth from
    le_max_right _ _).trans hw
  have hh : Real.log (1 + 2 * cancellationCost (2 / 5)) ≤ (2 / 5) * runBandwidth n := by linarith
  have he := Real.exp_le_exp.mpr hh
  rw [Real.exp_log (by positivity)] at he
  linarith only [he]

/-- One global cutoff, with no lower bound on the valuation. -/
theorem softAt_absorbed (hr : RiemannHypothesis) {v r : ℕ}
    (hn : 25 * absorptionWidth ^ 2 ≤ (runIndex v r : ℝ)) {d : ℝ} (hd : 0 ≤ d) :
    softAt v d r = 1 := by
  have hh := abs_lt.mp (absorbed_reading hr hn)
  have hn' := hn.trans (Nat.cast_le.mpr (Nat.le_succ (runIndex v r)))
  have ht := abs_lt.mp (absorbed_reading hr hn')
  have hl : riseAt v r < 1 := by
    simp only [riseAt, runDifference]
    linarith only [hh.1, ht.2]
  exact softAt_one _ _ _ (hl.le.trans (Real.one_le_exp_iff.mpr (mul_nonneg
    ((Nat.cast_nonneg _).trans (le_runCenter _)) hd)))

def absorptionIndex : ℕ := ⌈25 * absorptionWidth ^ 2⌉₊

theorem softAt_after (hr : RiemannHypothesis) (v : ℕ) {r : ℕ}
    (hn : absorptionIndex ≤ r) {d : ℝ} (hd : 0 ≤ d) : softAt v d r = 1 := by
  have h : r ≤ runIndex v r := (by omega : r ≤ 2 * r + 1).trans (runIndex_lower v r)
  exact softAt_absorbed hr ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hn.trans h))) hd

/-- A single bound on the number of *possible* nonabsorbed observations. -/
theorem softAt_cutoff_plan (hr : RiemannHypothesis) (v d : ℕ → ℕ) (b : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ b i) (a N : ℕ) (hd : ∀ i, a + i ≤ d i) :
    Plan (fun i => softAt (v i) (b i) (d i)) N 0 (min N (absorptionIndex - a) : ℕ) := by
  refine ⟨fun _ => 0, ⟨fun _ => by norm_num, by simp⟩, ?_⟩
  let g := fun i => 1 - softAt (v i) (b i) (d i)
  let m := min N (absorptionIndex - a)
  have hm : m ≤ N := min_le_left _ _
  have he : (∑ i ∈ Finset.range N, g i) = ∑ i ∈ Finset.range m, g i := by
    conv_lhs => rw [← Nat.add_sub_of_le hm, Finset.sum_range_add]
    suffices (∑ i ∈ Finset.range (N - m), g (m + i)) = 0 by rw [this, add_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have ht : absorptionIndex ≤ d (m + i) := by
      have := hd (m + i)
      unfold m at hi' this ⊢
      omega
    unfold g
    rw [softAt_after hr _ ht (hb _), sub_self]
  simp only [cost, zero_mul, zero_add, sub_zero, one_mul]
  change (∑ i ∈ Finset.range N, g i) ≤ (m : ℝ)
  rw [he]
  calc
    _ ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_le_sum (fun _ _ => sub_le_self _ (softAt_bounds _ _ _).1.le)
    _ = _ := by simp

/-- Exact cost to δ₁. This retains the whole initial defect. -/
theorem endpoint_one_exact (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (N : ℕ) :
    wasserstein x N 0 = ((N : ℝ) - ∑ i ∈ Finset.range N, x i) / N := by
  have hh : Plan x N 0 ((N : ℝ) - ∑ i ∈ Finset.range N, x i) := by
    refine ⟨fun _ => 0, ⟨fun _ => by norm_num, by simp⟩, le_of_eq ?_⟩
    simp [cost, Finset.sum_sub_distrib]
  refine le_antisymm (hh.wasserstein_le hx) ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_csInf (show {b : ℝ | Plan x N 0 b}.Nonempty from ⟨_, hh⟩)
  intro b hb
  have h := (show Plan x N 0 b from hb).test hx (fun x => x) (fun _ _ => le_rfl)
  simp only [zero_mul, sub_zero, zero_add, one_mul] at h
  linarith only [(abs_le.mp h).1]

#print axioms softAt_absorbed
#print axioms softAt_cutoff_plan
#print axioms endpoint_one_exact

end RiemannResearch.Analysis.PrimeRuns
