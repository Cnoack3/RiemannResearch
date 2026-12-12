/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HilbertNuclearComparison
import RiemannResearch.Analysis.NuclearSynthesis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Rank-one stability in the Hilbert nuclear norm

Source: the rank-one window comparison in the user's prime feature review.
The two summands of the difference give an explicit nuclear representation.
-/

noncomputable section
namespace RiemannResearch.Analysis.HilbertNuclear
open scoped ENNReal ComplexConjugate
open RiemannResearch.Analysis.SquareSummableSynthesis (rankOne)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem rankOne_traceBound (u v : H) :
    traceNorm (rankOne u v) ≤ ENNReal.ofReal (‖u‖ * ‖v‖) := by
  apply traceNorm_le_rep (fun _ : Unit => u) (fun _ : Unit => v)
  · simp
  · simp

theorem rankOne_distance (u v : H) :
    traceNorm (rankOne u u - rankOne v v) ≤
      ENNReal.ofReal (‖u - v‖ * (‖u‖ + ‖v‖)) := by
  have he : rankOne u u - rankOne v v = rankOne (u-v) u + rankOne v (u-v) := by
    apply ContinuousLinearMap.ext
    intro z
    change inner ℂ u z • u - inner ℂ v z • v =
      inner ℂ u z • (u-v) + inner ℂ (u-v) z • v
    simp only [inner_sub_left, smul_sub, sub_smul]
    abel
  rw [he]
  apply (traceNorm_add_le _ _).trans
  apply (add_le_add (rankOne_traceBound _ _) (rankOne_traceBound _ _)).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add, mul_comm ‖v‖]

theorem rankOne_smul_self (z : ℂ) (u : H) :
    rankOne (z • u) (z • u) = ((‖z‖^2 : ℝ) : ℂ) • rankOne u u := by
  apply ContinuousLinearMap.ext
  intro y
  change inner ℂ (z • u) y • (z • u) = ((‖z‖^2 : ℝ) : ℂ) • (inner ℂ u y • u)
  simp only [inner_smul_left, smul_smul]
  rw [mul_comm _ z, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end RiemannResearch.Analysis.HilbertNuclear
