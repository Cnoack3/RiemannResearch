/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualBGSTBThinBox

/-!
# Density caps from the classical proportion of critical-line zeros

With inclusive thresholds there is an exact jump at one half. Reflection
counts both sides of the critical line with their analytic multiplicities.
The numerical proportion is an explicit analytic premise supplied on paper
by Pratt, Robles, Zaharescu and Zeindler, Section 8, DOI
10.1007/s40687-019-0199-8. Only the elementary reflection and finite
partition identities enter the transfer below.
-/

noncomputable section
open Filter Zeta23

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The multiplicity-weighted inclusive count at the central line is exactly
the average of the total count and the count on the line. -/
theorem twice_inclusive_count_half (T : ℝ) :
    2 * rightInclusiveCount T (1 / 2) =
      (Ncount 0 T : ℝ) + rightBoundaryCount T (1 / 2) := by
  have hs := rightInclusiveCount_eq_strict_add_boundary T 0
  have hr := rightInclusiveCount_left_add_rightStrictTail T 0
  simp only [add_zero, sub_zero] at hs hr
  linarith only [hs, hr]

/-- A real-part threshold strictly above half excludes every critical-line
copy and at most half of the remaining copies can meet it. -/
theorem twice_inclusive_count_le_off_line {σ : ℝ} (hσ : 1 / 2 < σ) (T : ℝ) :
    2 * rightInclusiveCount T σ ≤ (Ncount 0 T : ℝ) - rightBoundaryCount T (1 / 2) := by
  have hs := rightInclusiveCount_eq_strict_add_boundary T 0
  have hr := rightInclusiveCount_left_add_rightStrictTail T 0
  simp only [add_zero, sub_zero] at hs hr
  have hside : rightInclusiveCount T σ ≤ rightStrictTail T 0 := by
    apply realSum_mono
    intro ρ hρ
    by_cases h : σ ≤ ρ.re
    · simp only [if_pos h, add_zero, if_pos (hσ.trans_le h), le_refl]
    · simp only [if_neg h]
      split_ifs <;> norm_num
  linarith only [hs, hr, hside]

/-- Equivalent to the usual liminf lower proportion once the total count
is positive. The boundary term counts every copy with real part one half. -/
def CriticalLineProportionAtLeast (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    (κ - ε) * (Ncount 0 T : ℝ) ≤ rightBoundaryCount T (1 / 2)

/-- The same critical-line input yields both sides of the jump, uniformly
even for thresholds depending on height and approaching one half. -/
theorem eventually_inclusive_count_jump_of_line_proportion {κ : ℝ}
    (hline : CriticalLineProportionAtLeast κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      ((1 + κ) / 2 - ε) * (Ncount 0 T : ℝ) ≤ rightInclusiveCount T (1 / 2) ∧
      ∀ σ : ℝ, 1 / 2 < σ →
        rightInclusiveCount T σ ≤ ((1 - κ) / 2 + ε) * (Ncount 0 T : ℝ) := by
  filter_upwards [hline (2 * ε) (by positivity)] with T hT
  constructor
  · nlinarith only [twice_inclusive_count_half T, hT]
  · intro σ hσ
    nlinarith only [twice_inclusive_count_le_off_line hσ T, hT]

/-- Classical published critical-line input specialized to the moving
endpoint. The slack represents the liminf in the source theorem. -/
theorem eventually_przz_moving_endpoint_fraction
    (hprzz : CriticalLineProportionAtLeast (417293962 / 1000000000))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      rightInclusiveCount T (1 / 2 + 1 / (2 * Real.log T)) ≤
        (291353019 / 1000000000 + ε) * (Ncount 0 T : ℝ) := by
  filter_upwards [eventually_inclusive_count_jump_of_line_proportion hprzz hε,
    eventually_gt_atTop (1 : ℝ)] with T hT h1
  have hlog : 0 < Real.log T := Real.log_pos h1
  have hs : (1 / 2 : ℝ) < 1 / 2 + 1 / (2 * Real.log T) :=
    lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos (by norm_num) hlog))
  have h := hT.2 _ hs
  norm_num only [show (1 - 417293962 / 1000000000 : ℝ) / 2 =
    291353019 / 1000000000 by norm_num] at h
  exact h

end RiemannResearch.Analysis.ActualZeroOrdinate
