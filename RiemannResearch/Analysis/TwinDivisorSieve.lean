import RiemannResearch.Analysis.TwinPowerTransfer
import RiemannResearch.Analysis.CalibratedTwins
import RiemannResearch.Analysis.LogarithmicPrimePairSieve
import RiemannResearch.Analysis.MellinRelocationPrecision
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Prefix sieve estimate for the deleted shift-two term in TwinDivisorProgressions.md. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace RiemannResearch.Analysis.TwinDivisorProgressions
open TwinPowerTransfer CalibratedTwins LogarithmicPrimePairs
open TwinFreeMellinSupport

/-- The prefix sieve controls the prime pairs. The exact leakage adds at most
one further unit after division by X, eventually. -/
theorem raw_linear : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, raw X ≤ C * X := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp prefix_log_bound
  refine ⟨432000001, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 4),
    leakage_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with X hx hleak
  obtain ⟨hn,h4⟩ := max_le_iff.mp hx
  have hx' : (4:ℝ) ≤ X := by exact_mod_cast h4
  have hx0 : (0:ℝ) < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have h2 : Real.log X ≤ Real.log (2 * X : ℕ) :=
    Real.log_le_log hx0 (by exact_mod_cast (show X ≤ 2 * X by omega))
  have hc : (count (block X) : ℝ) ≤ prefixCount (2 * X) := by
    rw [count, prefixCount, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    apply Nat.cast_le.mpr
    refine card_le_card fun p hp => ?_
    obtain ⟨hi,ht⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hi).2),ht⟩
  have hb : Real.log X ^ 2 * (count (block X) : ℝ) ≤ 108000000 * X := by
    calc
      _ ≤ Real.log (2 * X : ℕ) ^ 2 * (count (block X) : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le h2 2) (Nat.cast_nonneg _)
      _ ≤ 54000000 * ((2 * X : ℕ) : ℝ) := by
        rw [mul_comm]
        exact (le_div_iff₀ (pow_pos (hl.trans_le h2) 2)).mp
          (hc.trans (hN (2 * X) (by omega)))
      _ = _ := by push_cast; ring
  have ht : onePair X * (count (block X) : ℝ) ≤ 108000000 := by
    rw [onePair, div_mul_eq_mul_div]
    exact (div_le_iff₀ hx0).mpr hb
  have hq : (1 + Real.log 4 / Real.log X) ^ 2 ≤ (2:ℝ) ^ 2 := by
    have hg := Real.log_le_log (by norm_num : (0:ℝ) < 4) hx'
    have he := (div_le_iff₀ hl).mpr (show Real.log 4 ≤ 1 * Real.log X by linarith)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [he]) 2
  have hprime := (primeOnly_count_squeeze (show 1 < X by omega)).2.trans
    (mul_le_mul hq ht (mul_nonneg (onePair_pos (by omega : 1 < X)).le
      (Nat.cast_nonneg _)) (by norm_num))
  have hupper := (div_le_iff₀ hx0).mp hprime
  have hrem := (div_lt_iff₀ hx0).mp (show leakage X / X < 1 from hleak)
  rw [leakage] at hrem
  linarith only [hupper,hrem]

end RiemannResearch.Analysis.TwinDivisorProgressions
