import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar prefixes for the prime passage grid

The two marked rows are smoothed in discrete Haar coordinates. For a prefix,
a complete block cancels and a cut block contributes a signed coefficient
times a tent. Compare Xiao, Wang and Gehrke, arXiv:0909.5530, Appendix B
for the range cancellation argument. Here we use orthonormal scaling and
a deterministic bound without a noise distribution.
-/

noncomputable section
open Finset

namespace RiemannResearch.Analysis.PrimeHaarPrefix

/-- Unnormalized Haar pulse on two half-open blocks of length h. -/
def pulse (a h i : ℕ) : ℤ :=
  if a ≤ i ∧ i < a + h then 1 else if a + h ≤ i ∧ i < a + h + h then -1 else 0

/-- Distance from the nearer endpoint, clipped to zero off the block. -/
def tent (a h k : ℕ) : ℕ := min (k - a) (a + h + h - k)

theorem pulse_prefix (a h k : ℕ) :
    (∑ i ∈ range k, (pulse a h i : ℝ)) = (tent a h k : ℝ) := by
  have aux : (∑ i ∈ range k, pulse a h i) = (tent a h k : ℤ) := by
    induction k with
    | zero => simp [tent]
    | succ k ih =>
      rw [sum_range_succ, ih]
      unfold pulse tent
      split_ifs <;> omega
  exact_mod_cast aux

/-- One level with b disjoint blocks and arbitrary signed coordinates. -/
def level (b h : ℕ) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range b, (z j / Real.sqrt (2 * (h : ℝ))) * (pulse (j * (h+h)) h i : ℝ)

theorem level_prefix (b h k : ℕ) (z : ℕ → ℝ) :
    (∑ i ∈ range k, level b h z i) =
      ∑ j ∈ range b, (z j / Real.sqrt (2 * (h : ℝ))) * (tent (j * (h+h)) h k : ℝ) := by
  unfold level
  rw [sum_comm]
  simp_rw [← mul_sum, pulse_prefix]

/-- The total unsigned tent mass at one level costs at most one half-block. -/
theorem tent_mass (b h k : ℕ) :
    (∑ j ∈ range b, tent (j * (h+h)) h k) ≤ h := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ]
    by_cases hk : k ≤ b * (h+h)
    · have hz : tent (b * (h+h)) h k = 0 := by unfold tent; omega
      rw [hz, add_zero]
      exact ih
    · have hz : (∑ j ∈ range b, tent (j * (h+h)) h k) = 0 := by
        apply sum_eq_zero
        intro j hj
        have hm := Nat.mul_le_mul_right (h+h) (show j+1 ≤ b from mem_range.mp hj)
        rw [Nat.succ_mul] at hm
        unfold tent
        omega
      rw [hz, zero_add]
      unfold tent
      omega

theorem level_bound (b h k : ℕ) (hh : 0 < h) (z : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hz : ∀ j < b, |z j| ≤ B) :
    |∑ i ∈ range k, level b h z i| ≤ B * (Real.sqrt (2 * (h : ℝ)) / 2) := by
  have hp : 0 < Real.sqrt (2 * (h : ℝ)) := by positivity
  have ht : (∑ j ∈ range b, (tent (j * (h+h)) h k : ℝ)) ≤ (h : ℝ) := by
    exact_mod_cast tent_mass b h k
  rw [level_prefix]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range b, (B / Real.sqrt (2 * (h : ℝ))) * (tent (j * (h+h)) h k : ℝ) := by
      apply sum_le_sum
      intro j hj
      have htent : 0 ≤ (tent (j * (h+h)) h k : ℝ) := Nat.cast_nonneg _
      rw [abs_mul, abs_div, abs_of_pos hp, abs_of_nonneg htent]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hz j (mem_range.mp hj)) hp.le) (Nat.cast_nonneg _)
    _ ≤ (B / Real.sqrt (2 * (h : ℝ))) * h := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ht (div_nonneg hB hp.le)
    _ = _ := by
      rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
      have hs := Real.sq_sqrt (show 0 ≤ 2 * (h : ℝ) by positivity)
      linear_combination -B / 2 * hs

/-- Prefix bound for the reconstructed row, including the constant mode.
The levels may be repeated. For a dyadic grid use b l blocks of size 2 * h l. -/
theorem row_prefix_bound {ι : Type*} (s : Finset ι) (b h : ι → ℕ)
    (z : ι → ℕ → ℝ) (B : ι → ℝ) (hh : ∀ l ∈ s, 0 < h l)
    (hB : ∀ l ∈ s, 0 ≤ B l) (hz : ∀ l ∈ s, ∀ j < b l, |z l j| ≤ B l)
    (c : ℝ) (M k : ℕ) (hk : k ≤ M) :
    |∑ i ∈ range k, (c / Real.sqrt M + ∑ l ∈ s, level (b l) (h l) (z l) i)| ≤
      |c| * Real.sqrt M + ∑ l ∈ s, B l * (Real.sqrt (2 * (h l : ℝ)) / 2) := by
  rw [sum_add_distrib, show (∑ i ∈ range k, ∑ l ∈ s, level (b l) (h l) (z l) i) =
      ∑ l ∈ s, ∑ i ∈ range k, level (b l) (h l) (z l) i from sum_comm]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sum_const, card_range, nsmul_eq_mul, abs_mul, abs_div,
        abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (M : ℝ) * (|c| / Real.sqrt M) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = _ := by
        by_cases hm : M = 0
        · simp [hm]
        have hp : 0 < Real.sqrt M := by positivity
        rw [← mul_div_assoc, div_eq_iff hp.ne', mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        exact mul_comm _ _
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl =>
      level_bound (b l) (h l) k (hh l hl) (z l) (B l) (hB l hl) (hz l hl))

/--
info: 'RiemannResearch.Analysis.PrimeHaarPrefix.row_prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_prefix_bound

end RiemannResearch.Analysis.PrimeHaarPrefix
