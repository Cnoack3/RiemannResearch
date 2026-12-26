import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace RiemannResearch.Analysis.FixedTuple

theorem abs_weighted_sub_le {ι : Type*} [DecidableEq ι]
    (s bad : Finset ι) (f g : ι → ℝ) (M : ℝ)
    (hEq : ∀ i ∈ s, i ∉ bad → f i = g i)
    (hM : ∀ i ∈ s, i ∈ bad → |f i - g i| ≤ M) :
    |(∑ i ∈ s, f i) - ∑ i ∈ s, g i| ≤
      ((s.filter fun i => i ∈ bad).card : ℝ) * M := by
  have hsplit :
      (∑ i ∈ s, (f i - g i)) =
        ∑ i ∈ s.filter (fun i => i ∈ bad), (f i - g i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hb : i ∈ bad
    · simp [hb]
    · simp [hb, hEq i hi hb]
  rw [← Finset.sum_sub_distrib, hsplit]
  calc
    _ ≤ ∑ i ∈ s.filter (fun i => i ∈ bad), |f i - g i| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le (s.filter fun i => i ∈ bad) (fun i => f i - g i))
    _ ≤ ∑ _i ∈ s.filter (fun i => i ∈ bad), M := by
      apply Finset.sum_le_sum
      intro i hi
      exact hM i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ = _ := by simp [nsmul_eq_mul]

/-- info: 'RiemannResearch.Analysis.FixedTuple.abs_weighted_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_weighted_sub_le

theorem exponentWeight_sum_le (s : Finset ℕ) (D : ℕ → ℝ) (R : ℝ)
    (hpos : ∀ a ∈ s, 0 < (a : ℝ))
    (hD : ∀ a ∈ s, D a ≤ 1 + R / (a : ℝ)) :
    (∑ a ∈ s, D a / (a : ℝ)) ≤
      (∑ a ∈ s, 1 / (a : ℝ)) +
        R * (∑ a ∈ s, (1 / (a : ℝ)) ^ 2) := by
  calc
    _ ≤ ∑ a ∈ s, (1 + R / (a : ℝ)) / (a : ℝ) :=
      Finset.sum_le_sum fun a ha =>
        div_le_div_of_nonneg_right (hD a ha) (hpos a ha).le
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      ring

/-- info: 'RiemannResearch.Analysis.FixedTuple.exponentWeight_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exponentWeight_sum_le

theorem pow_gap_lower (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ((m : ℝ) + 1) * x ^ m * (y - x) ≤ y ^ (m + 1) - x ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hpow : x ^ (m + 1) ≤ y ^ (m + 1) := pow_le_pow_left₀ hx hxy _
      have h₁ := mul_le_mul_of_nonneg_left ih hx
      have h₂ := mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr hxy)
      change ((↑(m + 1) : ℝ) + 1) * x ^ (m + 1) * (y - x) ≤
        y ^ ((m + 1) + 1) - x ^ ((m + 1) + 1)
      rw [Nat.cast_add, Nat.cast_one]
      calc
        _ = x * (((m : ℝ) + 1) * x ^ m * (y - x)) +
            x ^ (m + 1) * (y - x) := by
              rw [pow_succ x m]
              ring
        _ ≤ x * (y ^ (m + 1) - x ^ (m + 1)) +
            y ^ (m + 1) * (y - x) := add_le_add h₁ h₂
        _ = _ := by
              rw [pow_succ y (m + 1), pow_succ x (m + 1)]
              ring

theorem intervalPower_count_mul_le (s : Finset ℕ) (m : ℕ) (L U : ℝ)
    (hs : s.Nonempty)
    (hmem : ∀ b ∈ s, L < (b : ℝ) ^ (m + 1) ∧ (b : ℝ) ^ (m + 1) ≤ U) :
    ((s.card : ℝ) - 1) * ((m : ℝ) + 1) * (s.min' hs : ℝ) ^ m ≤ U - L := by
  let b := s.min' hs
  let c := s.max' hs
  have hb : b ∈ s := s.min'_mem hs
  have hc : c ∈ s := s.max'_mem hs
  have hbc : b ≤ c := s.min'_le c hc
  have hsubset : s ⊆ Finset.Icc b c := fun i hi =>
    Finset.mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩
  have hcard : s.card ≤ c + 1 - b := by
    simpa only [Nat.card_Icc] using Finset.card_le_card hsubset
  have hnat : s.card + b ≤ c + 1 := by omega
  have hreal : (s.card : ℝ) + (b : ℝ) ≤ (c : ℝ) + 1 := by exact_mod_cast hnat
  have hdist : (s.card : ℝ) - 1 ≤ (c : ℝ) - (b : ℝ) := by linarith
  have hfactor : 0 ≤ ((m : ℝ) + 1) * (b : ℝ) ^ m := by positivity
  calc
    _ = ((m : ℝ) + 1) * (b : ℝ) ^ m * ((s.card : ℝ) - 1) := by
          change ((s.card : ℝ) - 1) * ((m : ℝ) + 1) * (b : ℝ) ^ m = _
          ring
    _ ≤ ((m : ℝ) + 1) * (b : ℝ) ^ m * ((c : ℝ) - (b : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist hfactor
    _ ≤ (c : ℝ) ^ (m + 1) - (b : ℝ) ^ (m + 1) :=
          pow_gap_lower m (Nat.cast_nonneg b) (by exact_mod_cast hbc)
    _ ≤ U - L := by linarith [(hmem b hb).1, (hmem c hc).2]

/-- info: 'RiemannResearch.Analysis.FixedTuple.pow_gap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pow_gap_lower

/-- info: 'RiemannResearch.Analysis.FixedTuple.intervalPower_count_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intervalPower_count_mul_le

end RiemannResearch.Analysis.FixedTuple
