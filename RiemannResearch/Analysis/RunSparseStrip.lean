/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunOddLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sparse one-sided prime excursions detect a closed strip

Assume the fixed-slope contour limit. Either tail of the finite prime sum,
considered separately, detects the strip of half-width b. The excess
threshold in units of the square scale is exp(b H), including one at b = 0.
The sparse condition allows both the starting point and the length of
the sampled interval to exceed any prescribed thresholds.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

/-- Arbitrarily late, arbitrarily long blocks with a small hit fraction. -/
def SparseIntervals (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A K : ℕ, ∃ a N : ℕ,
    A ≤ a ∧ K < N ∧ runFraction P a N < ε

/-- The finite prime sum exceeds the main term by more than the allowance. -/
def upperPrimeOvershoot (b : ℝ) (n : ℕ) : Prop :=
  sampled runMain n + Real.exp (runCenter n * b) * sampled runScale n <
    sampled runPrimeSum n

/-- The finite prime sum falls short of the main term by more than the allowance. -/
def lowerPrimeOvershoot (b : ℝ) (n : ℕ) : Prop :=
  sampled runPrimeSum n + Real.exp (runCenter n * b) * sampled runScale n <
    sampled runMain n

private theorem sampled_reading_div (n : ℕ) :
    sampled runReading n =
      (sampled runMain n - sampled runPrimeSum n) / sampled runScale n := rfl

private theorem upperPrimeOvershoot_iff (b : ℝ) (n : ℕ) :
    upperPrimeOvershoot b n ↔ sampled runReading n < -Real.exp (runCenter n * b) := by
  have hs : 0 < sampled runScale n := runScale_pos (runSlope n) (runCenter n)
  rw [upperPrimeOvershoot,sampled_reading_div,div_lt_iff₀ hs]
  constructor <;> intro h <;> linarith only [h]

private theorem lowerPrimeOvershoot_iff (b : ℝ) (n : ℕ) :
    lowerPrimeOvershoot b n ↔ Real.exp (runCenter n * b) < sampled runReading n := by
  have hs : 0 < sampled runScale n := runScale_pos (runSlope n) (runCenter n)
  rw [lowerPrimeOvershoot,sampled_reading_div,lt_div_iff₀ hs]
  constructor <;> intro h <;> linarith only [h]

/-- At the boundary the scaled trace eventually lies below one quarter,
and the square correction below three quarters. This works at b = 0 as
well, since the exponential allowance is always at least one for t ≥ 0. -/
theorem longRuns_upper_iff_strip {P : ℕ → ℝ → ℝ} (hp : FixedComparison P)
    {b : ℝ} (hb : 0 ≤ b) :
    LongRuns (fun n => sampled P n ≤ Real.exp (runCenter n * b)) ↔
      maximalDisplacement ≤ b := by
  constructor
  · intro h
    by_contra hd
    apply gaps_not_long (both_gaps hp hb (lt_of_not_ge hd)).2
    simpa only [not_lt] using h
  · intro hd
    apply longRuns_fixed (p := fun j t => P j t ≤ Real.exp (t*b))
    intro j hj
    have hz := runTrace_small hj hd
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
      (hp j hj).eventually_lt_const (by norm_num : (1:ℝ)/2 < 3/4)] with t ht hw he
    rw [Real.exp_neg,inv_mul_eq_div,div_lt_iff₀ (Real.exp_pos _)] at hw
    have h1 : 1 ≤ Real.exp (t*b) := Real.one_le_exp_iff.mpr (mul_nonneg ht hb)
    linarith only [hw,he,h1]

/-- A small fraction of upper excursions on cofinal intervals is
equivalent to the closed strip, given the fixed contour comparison. -/
theorem sparse_upper_prime_iff_strip (hc : FixedContour) {b : ℝ} (hb : 0 ≤ b) :
    SparseIntervals (upperPrimeOvershoot b) ↔ maximalDisplacement ≤ b := by
  unfold SparseIntervals
  rw [← longRuns_iff_sparse_intervals]
  simpa only [upperPrimeOvershoot_iff,not_lt] using
    longRuns_lower_iff_strip (fixedComparison_of_contour hc) hb

/-- The lower excursions alone give the same criterion and threshold. -/
theorem sparse_lower_prime_iff_strip (hc : FixedContour) {b : ℝ} (hb : 0 ≤ b) :
    SparseIntervals (lowerPrimeOvershoot b) ↔ maximalDisplacement ≤ b := by
  unfold SparseIntervals
  rw [← longRuns_iff_sparse_intervals]
  simpa only [lowerPrimeOvershoot_iff,not_lt] using
    longRuns_upper_iff_strip (fixedComparison_of_contour hc) hb

#print axioms longRuns_upper_iff_strip
#print axioms sparse_upper_prime_iff_strip
#print axioms sparse_lower_prime_iff_strip

end RiemannResearch.Analysis.PrimeRuns
