/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RiemannResearch contributors
-/
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.RH.ArithmeticFiniteThirdLevelCertificate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rational upper bound for the all-sign reciprocal zero sum

The exact sum is evaluated in `ActualZeroReciprocalConstant`. A rational
power comparison bounds its logarithm from below. This makes the sum
available for finite-height zero exclusions.
-/

namespace RiemannResearch.Analysis.ActualZeroReciprocalConstant

/-- A rational upper bound for the exact all-sign reciprocal zero sum. -/
theorem reciprocalConstant_lt_one_div_seventeen : reciprocalConstant < 1 / 17 := by
  have hbase : (25 / 2 : ℝ) < 4 * Real.pi := by linarith [Real.pi_gt_d2]
  have hpower : (2 : ℝ) ^ 40 < (25 / 2 : ℝ) ^ 11 := by norm_num
  have hlog := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ 40) hpower
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hpi := Real.log_lt_log (by norm_num : 0 < (25 / 2 : ℝ)) hbase
  unfold reciprocalConstant
  linarith [Real.log_two_gt_d9, RiemannResearch.RH.eulerMascheroniConstant_le_5778_div_10000]

end RiemannResearch.Analysis.ActualZeroReciprocalConstant
