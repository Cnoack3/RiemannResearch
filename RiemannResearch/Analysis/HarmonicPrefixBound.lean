import RiemannResearch.Analysis.AbelPrefixBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Harmonic occupations from a logarithmic cumulative bound

Source: finite Abel summation applied to the arithmetic Mellin prefix bound
in the user's Pareto DPP discussion, 9 December 2026. The exact finite identity
retains its terminal correction. The RH consumer is MellinHarmonicOccupations.
-/

noncomputable section

namespace RiemannResearch.Analysis

open Filter
open scoped BigOperators Topology

def harmonicPrefix (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, a j / ((j : ℝ) + 1)

/-- Finite Abel summation, including the positive terminal term. -/
theorem harmonicPrefix_eq (a : ℕ → ℝ) (N : ℕ) :
    harmonicPrefix a N = prefixSum a N / ((N : ℝ) + 1) +
      ∑ j ∈ Finset.range N,
        prefixSum a (j + 1) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  induction N with
  | zero => simp [harmonicPrefix, prefixSum]
  | succ N ih =>
    rw [harmonicPrefix, Finset.sum_range_succ]
    change harmonicPrefix a N + a N / ((N : ℝ) + 1) = _
    rw [ih, Finset.sum_range_succ]
    have hA := prefixSum_succ a N
    simp only [hA, Nat.cast_add, Nat.cast_one]
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem harmonicPrefix_mono_of_prefix (a b : ℕ → ℝ) (N : ℕ)
    (h : ∀ n ≤ N, prefixSum a n ≤ prefixSum b n) :
    harmonicPrefix a N ≤ harmonicPrefix b N := by
  rw [harmonicPrefix_eq, harmonicPrefix_eq]
  apply add_le_add
  · exact div_le_div_of_nonneg_right (h N le_rfl) (by positivity)
  · apply Finset.sum_le_sum
    intro j hj
    exact div_le_div_of_nonneg_right
      (h (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) (by positivity)

private def logPrefixModel (L C : ℝ) : ℕ → ℝ
  | 0 => C + L * Real.log 2
  | j + 1 => L * (Real.log ((j : ℝ) + 3) - Real.log ((j : ℝ) + 2))

private theorem logPrefixModel_sum (L C : ℝ) (N : ℕ) :
    prefixSum (logPrefixModel L C) (N + 1) = C + L * Real.log ((N : ℝ) + 2) := by
  induction N with
  | zero => simp [prefixSum, logPrefixModel]
  | succ N ih =>
    rw [prefixSum_succ, ih]
    simp only [logPrefixModel, Nat.cast_add, Nat.cast_one]
    ring

private theorem log_increment_le (j : ℕ) :
    Real.log ((j : ℝ) + 3) - Real.log ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) := by
  have h1 : 0 < (j : ℝ) + 1 := by positivity
  have h2 : 0 < (j : ℝ) + 2 := by positivity
  have h3 : 0 < (j : ℝ) + 3 := by positivity
  calc
    _ = Real.log (((j : ℝ) + 3) / ((j : ℝ) + 2)) :=
      (Real.log_div (ne_of_gt h3) (ne_of_gt h2)).symm
    _ ≤ ((j : ℝ) + 3) / ((j : ℝ) + 2) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h3 h2)
    _ = 1 / ((j : ℝ) + 2) := by field_simp; ring
    _ ≤ 1 / ((j : ℝ) + 1) := by
      apply (div_le_div_iff₀ h2 h1).mpr
      linarith

private theorem logPrefixModel_increment_le (L C : ℝ) (hL : 0 ≤ L) (j : ℕ) :
    logPrefixModel L C (j + 1) / ((j : ℝ) + 2) ≤
      L / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  calc
    _ ≤ (L * (1 / ((j : ℝ) + 1))) / ((j : ℝ) + 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_increment_le j) hL)
        (by positivity)
    _ = _ := by rw [mul_one_div, div_div]

private theorem logPrefixModel_harmonic_succ_le (L C : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    harmonicPrefix (logPrefixModel L C) (N + 1) ≤
      C + L * Real.log 2 + L * (1 - 1 / ((N : ℝ) + 1)) := by
  induction N with
  | zero => simp [harmonicPrefix, logPrefixModel]
  | succ N ih =>
    calc
      harmonicPrefix (logPrefixModel L C) ((N + 1) + 1) =
          harmonicPrefix (logPrefixModel L C) (N + 1) +
            logPrefixModel L C (N + 1) / ((N : ℝ) + 2) := by
        simp only [harmonicPrefix, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ C + L * Real.log 2 + L * (1 - 1 / ((N : ℝ) + 1)) +
          L / (((N : ℝ) + 1) * ((N : ℝ) + 2)) :=
        add_le_add ih (logPrefixModel_increment_le L C hL N)
      _ = C + L * Real.log 2 + L * (1 - 1 / (((N + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring

/-- A logarithmic prefix majorant yields a uniform harmonic bound. -/
theorem harmonicPrefix_le_of_log_prefix (a : ℕ → ℝ) (L C : ℝ)
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : ∀ n, prefixSum a n ≤ L * Real.log ((n : ℝ) + 1) + C) (N : ℕ) :
    harmonicPrefix a N ≤ C + L * Real.log 2 + L := by
  have hmodel : harmonicPrefix a N ≤ harmonicPrefix (logPrefixModel L C) N := by
    apply harmonicPrefix_mono_of_prefix a (logPrefixModel L C) N
    intro n hn
    cases n with
    | zero => simp [prefixSum]
    | succ n =>
      rw [logPrefixModel_sum]
      convert h (n + 1) using 1 <;> norm_num [Nat.cast_add, add_assoc] <;> ring
  apply hmodel.trans
  cases N with
  | zero =>
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    simp only [harmonicPrefix, Finset.range_zero, Finset.sum_empty]
    positivity
  | succ N =>
    apply (logPrefixModel_harmonic_succ_le L C hL N).trans
    have hn : 0 ≤ L * (1 / ((N : ℝ) + 1)) := by positivity
    nlinarith

theorem harmonic_summable_of_log_prefix (a : ℕ → ℝ) (L C : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : ∀ n, prefixSum a n ≤ L * Real.log ((n : ℝ) + 1) + C) :
    Summable (fun j => a j / ((j : ℝ) + 1)) := by
  apply summable_of_sum_range_le (fun j => div_nonneg (ha j) (by positivity))
    (c := C + L * Real.log 2 + L)
  exact harmonicPrefix_le_of_log_prefix a L C hL hC h

theorem harmonic_tsum_le_of_log_prefix (a : ℕ → ℝ) (L C : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : ∀ n, prefixSum a n ≤ L * Real.log ((n : ℝ) + 1) + C) :
    (∑' j, a j / ((j : ℝ) + 1)) ≤ C + L * Real.log 2 + L := by
  apply le_of_tendsto (harmonic_summable_of_log_prefix a L C ha hL hC h).hasSum.tendsto_sum_nat
  exact Filter.Eventually.of_forall (harmonicPrefix_le_of_log_prefix a L C hL hC h)

end RiemannResearch.Analysis
