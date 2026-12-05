/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # The signed combination of six right-half-plane lines used to detect zeta zeros

The coefficients sum to 100. Taking the linear combination first preserves
cancellation between the Euler series on the six lines. The real parts
$3,5,7,9,11,13$ also reduce to one digamma argument by the recurrence. -/

noncomputable section
namespace RiemannResearch.Analysis.SixLineGap

def six (f : ℕ → ℝ) : ℝ :=
  (-201) * f 3 + 5734 * f 5 + (-18990) * f 7 +
    26549 * f 9 + (-17431) * f 11 + 4439 * f 13

theorem six_hasSum {ι : Type*} {f : ℕ → ι → ℝ} {g : ℕ → ℝ}
    (h : ∀ s : ℕ, 3 ≤ s → HasSum (f s) (g s)) :
    HasSum (fun i => six (fun s => f s i)) (six g) :=
  ((((((h 3 (by decide)).mul_left (-201)).add ((h 5 (by decide)).mul_left 5734)).add
    ((h 7 (by decide)).mul_left (-18990))).add ((h 9 (by decide)).mul_left 26549)).add
    ((h 11 (by decide)).mul_left (-17431))).add ((h 13 (by decide)).mul_left 4439)

def line (s : ℕ) (t : ℝ) : ℂ := (s : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem line_re (s : ℕ) (t : ℝ) : (line s t).re = (s : ℝ) := by simp [line]
@[simp] theorem line_im (s : ℕ) (t : ℝ) : (line s t).im = t := by simp [line]

end RiemannResearch.Analysis.SixLineGap
