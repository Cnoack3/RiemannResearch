/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive finite frequency quadrature for a Fejér test

Split each of two equal uniform intervals into M bins. The differences
of bin centers are the equally spaced frequencies in a finite Fejér average.
The characteristic function of the within-bin displacement supplies the
second sinc-squared factor in the identity below. The proof uses the finite
geometric series, so it also covers aliased frequencies.

Source for the continuous kernel convention: Montgomery, *The pair
correlation of zeros of the zeta function* (1973),
<https://websites.umich.edu/~hlm/paircor1.pdf>.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.FejerFrequencyGrid
open OrdinateCollisionCertificate

private def block (M : ℕ) (x : ℝ) : ℂ :=
  occurrenceAmplitude (fun j : Fin M => ((j : ℕ) : ℝ)) (2 * x)

/-- Squared modulus of the equally weighted bin-center phases. -/
def gridKernel (M : ℕ) (x : ℝ) : ℝ := ‖block M x‖ ^ 2 / (M : ℝ) ^ 2

theorem gridKernel_eq_cosAverage (M : ℕ) (x : ℝ) :
    gridKernel M x = (∑ j : Fin M, ∑ k : Fin M,
      Real.cos ((((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (2 * x))) / (M : ℝ) ^ 2 := by
  rw [gridKernel, block, ← Complex.normSq_eq_norm_sq, occurrenceAmplitude_normSq]

private theorem phase_pow (x : ℝ) (M : ℕ) :
    occurrencePhase (2*x) 1 ^ M = occurrencePhase (2*x) (M : ℝ) := by
  rw [occurrencePhase, occurrencePhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem block_mul_chord (M : ℕ) (x : ℝ) :
    block M x * (occurrencePhase (2*x) 1 - 1) = occurrencePhase (2*x) (M : ℝ) - 1 := by
  have heq : block M x = ∑ j ∈ Finset.range M, occurrencePhase (2*x) 1 ^ j := by
    unfold block occurrenceAmplitude
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [phase_pow]
  rw [heq, geom_sum_mul, phase_pow]

private theorem chord_norm (x u : ℝ) :
    ‖occurrencePhase (2*x) u - 1‖ = 2 * |Real.sin (u*x)| := by
  unfold occurrencePhase
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*x*u/2 = u*x by ring, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact subdivision identity. It involves no division by the sine of a
frequency and holds also at zero and at every alias. -/
theorem sinc_sq_factor (M : ℕ) (hM : 0 < M) (x : ℝ) :
    Real.sinc ((M : ℝ) * x) ^ 2 = gridKernel M x * Real.sinc x ^ 2 := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases hx : x = 0
  · subst x
    simp [gridKernel, block, occurrenceAmplitude, occurrencePhase, hm.ne']
  · have h := congrArg (fun z : ℂ => ‖z‖) (block_mul_chord M x)
    rw [norm_mul, chord_norm, chord_norm, one_mul] at h
    have hs : ‖block M x‖ * |Real.sin x| = |Real.sin ((M : ℝ)*x)| := by
      linarith only [h]
    have hsq := congrArg (fun v : ℝ => v ^ 2) hs
    simp only [mul_pow, sq_abs] at hsq
    rw [Real.sinc_of_ne_zero (mul_ne_zero hm.ne' hx), Real.sinc_of_ne_zero hx,
      div_pow, div_pow, gridKernel, ← hsq, mul_pow]
    ring

theorem gridKernel_mem_unit (M : ℕ) (hM : 0 < M) (x : ℝ) :
    0 ≤ gridKernel M x ∧ gridKernel M x ≤ 1 := by
  have hn : ‖block M x‖ ≤ (M : ℝ) := by
    unfold block occurrenceAmplitude
    apply (norm_sum_le _ _).trans
    have hp (j : Fin M) : ‖occurrencePhase (2*x) ((j : ℕ) : ℝ)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    simp [hp]
  unfold gridKernel
  refine ⟨by positivity, ?_⟩
  apply (div_le_one (pow_pos (Nat.cast_pos.mpr hM) 2)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn)
    (add_nonneg (Nat.cast_nonneg M) (norm_nonneg (block M x)))]

private theorem sinc_quadratic_lower (x : ℝ) : 1 - x ^ 2 / 6 ≤ Real.sinc x := by
  have hpos (t : ℝ) (ht : 0 < t) : 1 - t ^ 2 / 6 ≤ Real.sinc t := by
    rw [Real.sinc_of_ne_zero ht.ne']
    apply (le_div_iff₀ ht).mpr
    nlinarith only [Real.sin_ge_sub_cube ht.le]
  rcases lt_trichotomy x 0 with h | h | h
  · simpa only [Real.sinc_neg, neg_sq] using hpos (-x) (neg_pos.mpr h)
  · simp [h]
  · exact hpos x h

/-- Global quadratic upper bound for the complement of the sinc square. -/
theorem sinc_sq_complement_le (x : ℝ) : 1 - Real.sinc x ^ 2 ≤ x ^ 2 / 3 := by
  nlinarith only [sinc_quadratic_lower x, sq_nonneg (1 - Real.sinc x)]

/-- One-sided error per pair. The bound is quadratic in the half bin width
times the ordinate difference. -/
theorem gridKernel_sub_sinc_sq_bounds (M : ℕ) (hM : 0 < M) (x : ℝ) :
    0 ≤ gridKernel M x - Real.sinc ((M : ℝ)*x)^2 ∧
      gridKernel M x - Real.sinc ((M : ℝ)*x)^2 ≤ x^2/3 := by
  have hk := gridKernel_mem_unit M hM x
  have ha := abs_le.mp (Real.abs_sinc_le_one x)
  have hn : 0 ≤ 1 - Real.sinc x ^ 2 := by
    have hplus : 0 ≤ 1 + Real.sinc x := by linarith only [ha.1]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) hplus]
  have hu : 1 - Real.sinc x ^ 2 ≤ x ^ 2 / 3 := sinc_sq_complement_le x
  rw [sinc_sq_factor M hM, ← mul_one_sub]
  exact ⟨mul_nonneg hk.1 hn, (mul_le_of_le_one_left hn hk.2).trans hu⟩

/--
info: 'RiemannResearch.Analysis.FejerFrequencyGrid.gridKernel_eq_cosAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gridKernel_eq_cosAverage

/--
info: 'RiemannResearch.Analysis.FejerFrequencyGrid.sinc_sq_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sinc_sq_factor

/--
info: 'RiemannResearch.Analysis.FejerFrequencyGrid.gridKernel_sub_sinc_sq_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gridKernel_sub_sinc_sq_bounds

end RiemannResearch.Analysis.FejerFrequencyGrid
