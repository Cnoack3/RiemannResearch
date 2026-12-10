import RiemannResearch.Analysis.HarmonicPrefixBound

/-!
# Uniform harmonic tails from logarithmic prefix bounds

Source: finite Abel summation for the user's all-mode Pareto regularization,
9 December 2026. The tail bound retains the actual conductor cutoff. It is
uniform in any extra parameter for which the same prefix majorant holds.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis

private def shiftedHarmonicPrefix (a : ℕ → ℝ) (k N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, a j / ((k : ℝ) + j + 1)

private theorem shiftedHarmonicPrefix_eq (a : ℕ → ℝ) (k N : ℕ) :
    shiftedHarmonicPrefix a k N = prefixSum a N / ((k : ℝ) + N + 1) +
      ∑ j ∈ Finset.range N,
        prefixSum a (j + 1) / (((k : ℝ) + j + 1) * ((k : ℝ) + j + 2)) := by
  induction N with
  | zero => simp [shiftedHarmonicPrefix, prefixSum]
  | succ N ih =>
    rw [shiftedHarmonicPrefix, Finset.sum_range_succ]
    change shiftedHarmonicPrefix a k N + a N / ((k : ℝ) + N + 1) = _
    rw [ih, Finset.sum_range_succ]
    have hA := prefixSum_succ a N
    simp only [hA, Nat.cast_add, Nat.cast_one]
    have h1 : (k : ℝ) + N + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + N + 2 ≠ 0 := by positivity
    field_simp
    ring

private theorem shiftedHarmonicPrefix_mono (a b : ℕ → ℝ) (k N : ℕ)
    (h : ∀ n ≤ N, prefixSum a n ≤ prefixSum b n) :
    shiftedHarmonicPrefix a k N ≤ shiftedHarmonicPrefix b k N := by
  rw [shiftedHarmonicPrefix_eq, shiftedHarmonicPrefix_eq]
  apply add_le_add
  · exact div_le_div_of_nonneg_right (h N le_rfl) (by positivity)
  · apply Finset.sum_le_sum
    intro j hj
    exact div_le_div_of_nonneg_right
      (h (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))) (by positivity)

private def shiftedLogModel (L C : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => C + L * Real.log ((k : ℝ) + 2)
  | j + 1 => L * (Real.log ((k : ℝ) + j + 3) - Real.log ((k : ℝ) + j + 2))

private theorem shiftedLogModel_sum (L C : ℝ) (k N : ℕ) :
    prefixSum (shiftedLogModel L C k) (N + 1) =
      C + L * Real.log ((k : ℝ) + N + 2) := by
  induction N with
  | zero => simp [prefixSum, shiftedLogModel]
  | succ N ih =>
    rw [prefixSum_succ, ih]
    simp only [shiftedLogModel, Nat.cast_add, Nat.cast_one]
    ring

private theorem shifted_log_increment_le (k j : ℕ) :
    Real.log ((k : ℝ) + j + 3) - Real.log ((k : ℝ) + j + 2) ≤
      1 / ((k : ℝ) + j + 1) := by
  have h1 : 0 < (k : ℝ) + j + 1 := by positivity
  have h2 : 0 < (k : ℝ) + j + 2 := by positivity
  have h3 : 0 < (k : ℝ) + j + 3 := by positivity
  calc
    _ = Real.log (((k : ℝ) + j + 3) / ((k : ℝ) + j + 2)) :=
      (Real.log_div (ne_of_gt h3) (ne_of_gt h2)).symm
    _ ≤ ((k : ℝ) + j + 3) / ((k : ℝ) + j + 2) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h3 h2)
    _ = 1 / ((k : ℝ) + j + 2) := by field_simp; ring
    _ ≤ 1 / ((k : ℝ) + j + 1) := by
      apply (div_le_div_iff₀ h2 h1).mpr
      linarith

private theorem shiftedLogModel_increment_le (L C : ℝ) (hL : 0 ≤ L) (k j : ℕ) :
    shiftedLogModel L C k (j + 1) / ((k : ℝ) + j + 2) ≤
      L / (((k : ℝ) + j + 1) * ((k : ℝ) + j + 2)) := by
  calc
    _ ≤ (L * (1 / ((k : ℝ) + j + 1))) / ((k : ℝ) + j + 2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (shifted_log_increment_le k j) hL) (by positivity)
    _ = _ := by rw [mul_one_div, div_div]

private theorem shiftedLogModel_harmonic_succ_le (L C : ℝ) (hL : 0 ≤ L) (k N : ℕ) :
    shiftedHarmonicPrefix (shiftedLogModel L C k) k (N + 1) ≤
      (C + L * Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 1) +
        L * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + N + 1)) := by
  induction N with
  | zero => simp [shiftedHarmonicPrefix, shiftedLogModel]
  | succ N ih =>
    calc
      shiftedHarmonicPrefix (shiftedLogModel L C k) k ((N + 1) + 1) =
          shiftedHarmonicPrefix (shiftedLogModel L C k) k (N + 1) +
            shiftedLogModel L C k (N + 1) / ((k : ℝ) + N + 2) := by
        simp only [shiftedHarmonicPrefix, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ (C + L * Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 1) +
          L * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + N + 1)) +
            L / (((k : ℝ) + N + 1) * ((k : ℝ) + N + 2)) :=
        add_le_add ih (shiftedLogModel_increment_le L C hL k N)
      _ = (C + L * Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 1) +
          L * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + ((N + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        have h0 : (k : ℝ) + 1 ≠ 0 := by positivity
        have h1 : (k : ℝ) + N + 1 ≠ 0 := by positivity
        have h2 : (k : ℝ) + N + 2 ≠ 0 := by positivity
        field_simp
        ring

private theorem shifted_harmonic_prefix_le (a : ℕ → ℝ) (L C : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : ∀ n, prefixSum a n ≤ L * Real.log ((n : ℝ) + 1) + C) (k N : ℕ) :
    shiftedHarmonicPrefix (fun j => a (j + k)) k N ≤
      (C + L * Real.log ((k : ℝ) + 2) + L) / ((k : ℝ) + 1) := by
  have hshift (n : ℕ) : prefixSum (fun j => a (j + k)) n ≤ prefixSum a (k + n) := by
    have he := Finset.sum_range_add a k n
    have hk : 0 ≤ prefixSum a k := Finset.sum_nonneg (fun j _ => ha j)
    change prefixSum a (k + n) = prefixSum a k +
      (∑ j ∈ Finset.range n, a (k + j)) at he
    have hh : (∑ j ∈ Finset.range n, a (k + j)) = prefixSum (fun j => a (j + k)) n := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.add_comm k j]
    rw [hh] at he
    linarith
  have hmodel : shiftedHarmonicPrefix (fun j => a (j + k)) k N ≤
      shiftedHarmonicPrefix (shiftedLogModel L C k) k N := by
    apply shiftedHarmonicPrefix_mono _ _ k N
    intro n hn
    cases n with
    | zero => simp [prefixSum]
    | succ n =>
      rw [shiftedLogModel_sum]
      have hh := (hshift (n + 1)).trans (h (k + (n + 1)))
      have he : (((k + (n + 1) : ℕ) : ℝ) + 1) = (k : ℝ) + n + 2 := by
        push_cast
        ring
      rw [he] at hh
      exact hh.trans_eq (add_comm _ _)
  apply hmodel.trans
  cases N with
  | zero =>
    have hlog : 0 ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    simp only [shiftedHarmonicPrefix, Finset.range_zero, Finset.sum_empty]
    positivity
  | succ N =>
    apply (shiftedLogModel_harmonic_succ_le L C hL k N).trans
    have hn : 0 ≤ L * (1 / ((k : ℝ) + N + 1)) := by positivity
    have he : (C + L * Real.log ((k : ℝ) + 2) + L) / ((k : ℝ) + 1) =
        (C + L * Real.log ((k : ℝ) + 2)) / ((k : ℝ) + 1) +
          L * (1 / ((k : ℝ) + 1)) := by rw [add_div]; ring
    rw [he]
    nlinarith

/-- An explicit omitted harmonic-mass bound at every actual index cutoff. -/
theorem harmonic_tail_le_of_log_prefix (a : ℕ → ℝ) (L C : ℝ)
    (ha : ∀ j, 0 ≤ a j) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : ∀ n, prefixSum a n ≤ L * Real.log ((n : ℝ) + 1) + C) (k : ℕ) :
    (∑' j, a (j + k) / (((j + k : ℕ) : ℝ) + 1)) ≤
      (C + L * Real.log ((k : ℝ) + 2) + L) / ((k : ℝ) + 1) := by
  have hs := (summable_nat_add_iff k).mpr (harmonic_summable_of_log_prefix a L C ha hL hC h)
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro N
  have hh := shifted_harmonic_prefix_le a L C ha hL hC h k N
  have he : (∑ j ∈ Finset.range N, a (j + k) / (((j + k : ℕ) : ℝ) + 1)) =
      shiftedHarmonicPrefix (fun j => a (j + k)) k N := by
    unfold shiftedHarmonicPrefix
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    push_cast
    ring
  exact he.le.trans hh

end RiemannResearch.Analysis
