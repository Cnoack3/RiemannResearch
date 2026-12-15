import RiemannResearch.Analysis.UniformGapBlockRounding
import RiemannResearch.Analysis.SharpGapBlockRounding
import RiemannResearch.Analysis.ActualPrimeChronologicalJointLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform accuracy at a single moving length

The all-length chord formula yields a length criterion even if the surviving
mass oscillates. There are two possible reasons for a small error at a given
height. The block is short on the log-squared scale or its valid starts have
small total mass. No convergence of these two quantities is assumed.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.InverseLogAnchoredGapTests
open ActualInfinitePrimeTorus

private theorem chord_estimate {v c : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (hc : 0 ≤ c) :
    (min v c) ^ 2 ≤ v * limitingChord c ∧
      v * limitingChord c ≤ Real.pi * min v c := by
  let x := min c 1
  have hx : 0 ≤ x := le_min hc zero_le_one
  have hx' : x ≤ 1 := min_le_right _ _
  have hl : x ≤ limitingChord c := by
    have h := Real.mul_le_sin (show 0 ≤ Real.pi * x / 2 by positivity)
      (show Real.pi * x / 2 ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    change x ≤ 2 * Real.sin (Real.pi * x / 2)
    have he : 2 / Real.pi * (Real.pi * x / 2) = x := by field_simp
    rw [he] at h
    linarith
  have hu : limitingChord c ≤ Real.pi * x := by
    change 2 * Real.sin (Real.pi * x / 2) ≤ Real.pi * x
    linarith [Real.sin_le (show 0 ≤ Real.pi * x / 2 by positivity)]
  have hmx : min v c ≤ x := le_min (min_le_right _ _) ((min_le_left _ _).trans hv')
  constructor
  · rw [pow_two]
    exact mul_le_mul (min_le_left _ _) (hmx.trans hl) (le_min hv hc) hv
  · calc
      _ ≤ v * (Real.pi * x) := mul_le_mul_of_nonneg_left hu hv
      _ = Real.pi * (v * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_min (mul_le_of_le_one_right hv hx')
        ((mul_le_of_le_one_left hx hv').trans (min_le_left _ _))) Real.pi_pos.le

private theorem valid_fraction_bounds (T : ℝ) (d : ℕ) :
    0 ≤ validFraction T d ∧ validFraction T d ≤ 1 := by
  unfold validFraction
  by_cases h : Ncount 0 T = 0
  · simp [h]
  · have hn : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact ⟨by positivity, (div_le_one hn).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))⟩

/-- Complete vanishing criterion at the selected length alone. This also
covers d ≥ N(T) and sequences alternating between the two regimes. -/
theorem worstBlockRoundingError_zero_iff (d : ℝ → ℕ) :
    Tendsto (fun T => worstBlockRoundingError T (d T)) atTop (𝓝 0) ↔
    Tendsto (fun T => min (validFraction T (d T)) ((d T : ℝ) / (Real.log T) ^ 2))
      atTop (𝓝 0) := by
  let z := fun T => min (validFraction T (d T)) ((d T : ℝ) / (Real.log T) ^ 2)
  let y := fun T => validFraction T (d T) * limitingChord ((d T : ℝ) / (Real.log T) ^ 2)
  have he : Tendsto (fun T => worstBlockRoundingError T (d T) - y T) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform_worstBlockRoundingError ε hε] with T hT
    rw [Real.dist_eq, sub_zero]
    exact hT (d T)
  have hz (T : ℝ) : 0 ≤ z T := le_min (valid_fraction_bounds T _).1 (by positivity)
  have h (T : ℝ) : (z T) ^ 2 ≤ y T ∧ y T ≤ Real.pi * z T :=
    chord_estimate (valid_fraction_bounds T _).1 (valid_fraction_bounds T _).2 (by positivity)
  constructor
  · intro hw
    have hy : Tendsto y atTop (𝓝 0) := by simpa only [sub_sub_cancel, sub_zero] using hw.sub he
    have hs : Tendsto (fun T => (z T) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun T => sq_nonneg _) (fun T => (h T).1) hy
    have hs' := hs.sqrt
    rw [Real.sqrt_zero] at hs'
    exact hs'.congr fun T => Real.sqrt_sq (hz T)
  · intro hm
    have hy : Tendsto y atTop (𝓝 0) := by
      apply squeeze_zero (fun T => (sq_nonneg _).trans (h T).1) (fun T => (h T).2)
      simpa only [mul_zero] using hm.const_mul Real.pi
    simpa only [sub_add_cancel, zero_add] using he.add hy

/--
info: 'RiemannResearch.Analysis.InverseLogAnchoredGapTests.worstBlockRoundingError_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms worstBlockRoundingError_zero_iff

end RiemannResearch.Analysis.InverseLogAnchoredGapTests
