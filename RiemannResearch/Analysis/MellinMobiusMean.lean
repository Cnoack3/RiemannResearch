import RiemannResearch.RH.ZetaTwoMobiusQuarticFloorDecay
import RiemannResearch.NumberTheory.MobiusReciprocalSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform reciprocal Möbius cancellation for Note 487

Source: the smooth convolution split in the GRH research notebook.
The analytic input is the unconditional reciprocal Möbius estimate
from the quartic floor argument. This module supplies a global constant
and handles the integer rounding of all the inner cutoffs at once.
-/

noncomputable section
open Filter Finset
open scoped Topology
open RiemannResearch.RH.Pareto

namespace RiemannResearch.Analysis.CompositeMellinTransfer

theorem mobius_mean_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / n| *
        (6 + Real.log N)^k ≤ C := by
  let f (N : ℕ) := |mobiusReciprocalSum N| * (6 + Real.log N)^k
  have ht : Tendsto f atTop (𝓝 0) :=
    ZetaTwoMobiusFloor.mobiusReciprocalSum_abs_mul_shiftedLogPow_tendsto_zero k
  obtain ⟨B,hB⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨1 + ∑ j ∈ range B, |f j|, by positivity, ?_⟩
  intro N _
  change f N ≤ _
  rcases lt_or_ge N B with h|h
  · exact (le_abs_self _).trans ((single_le_sum (f := fun j => |f j|)
      (fun i _ => abs_nonneg _) (mem_range.mpr h)).trans (le_add_of_nonneg_left zero_le_one))
  · exact (hB N h).le.trans (le_add_of_nonneg_right (by positivity))

theorem mobius_mean_shifted (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X N : ℕ, 1 ≤ X → 1 ≤ N → Real.log X ≤ 8 * (6 + Real.log N) →
      |∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / n| *
        |Real.log X|^k ≤ C := by
  obtain ⟨B,hB,h⟩ := mobius_mean_bound k
  refine ⟨8^k * B, by positivity, ?_⟩
  intro X N hx hn hlog
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hx)
  rw [abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlog k)
    (abs_nonneg _)).trans ?_
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h N hn) (by positivity)

/-- The same constant works uniformly over the overlap of all the good
ranges in the truncated convolution. -/
theorem mobius_mean_uniform (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X N : ℕ, 1 ≤ X → 1 ≤ N → Real.log X ≤ 8 * Real.log N →
      |∑ n ∈ Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / n| *
        |Real.log X|^k ≤ C := by
  obtain ⟨B,hB,h⟩ := mobius_mean_shifted k
  exact ⟨B,hB,fun X N hx hn hlog => h X N hx hn (by linarith)⟩

theorem mobius_mean_floor (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X → ∀ t : ℝ, 1 ≤ t → (X : ℝ) ≤ t ^ 8 →
      |∑ n ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| *
        |Real.log X|^k ≤ C := by
  obtain ⟨B,hB,h⟩ := mobius_mean_shifted k
  refine ⟨B,hB,?_⟩
  intro X hx t ht hX
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  apply h X _ hx hn
  have hn' : 1 ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hn
  have h1 := Real.log_le_log (show 0 < (X : ℝ) by exact_mod_cast hx) hX
  rw [Real.log_pow] at h1
  have h2 := Real.log_le_log (show 0 < t by linarith)
    (show t ≤ 2 * (⌊t⌋₊ : ℝ) by linarith [Nat.lt_floor_add_one t])
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  norm_num at h1
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

end RiemannResearch.Analysis.CompositeMellinTransfer
