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

/-- The zero tap is exact, including every tied-ordinate pair. -/
@[simp] theorem gridKernel_zero (M : ℕ) (hM : 0 < M) : gridKernel M 0 = 1 := by
  simpa using (sinc_sq_factor M hM 0).symm

/-- The sinc defect has a global quadratic upper bound. -/
theorem sinc_sq_defect_le (x : ℝ) : 1 - Real.sinc x ^ 2 ≤ x ^ 2 / 3 := by
  nlinarith only [sinc_quadratic_lower x, sq_nonneg (1 - Real.sinc x)]

/-- On one radian around zero, sinc is bounded below by five sixths. -/
theorem sinc_lower_on_unit {x : ℝ} (hx : |x| ≤ 1) : (5 : ℝ) / 6 ≤ Real.sinc x := by
  have ha := abs_le.mp hx
  have hp : 0 ≤ (1 - x) * (x + 1) :=
    mul_nonneg (sub_nonneg.mpr ha.2) (by linarith only [ha.1])
  nlinarith only [sinc_quadratic_lower x, hp]

/-- The sharper one-sided error keeps the oscillating numerator.
Source: user-provided argument, December 3, 2026. The case x = 0 is exact. -/
theorem gridKernel_sub_sinc_sq_sin_bounds (M : ℕ) (hM : 0 < M)
    (x : ℝ) (hx : |x| ≤ 1) :
    0 ≤ gridKernel M x - Real.sinc ((M : ℝ) * x) ^ 2 ∧
      gridKernel M x - Real.sinc ((M : ℝ) * x) ^ 2 ≤
        12 * Real.sin ((M : ℝ) * x) ^ 2 / (25 * (M : ℝ) ^ 2) := by
  refine ⟨(gridKernel_sub_sinc_sq_bounds M hM x).1, ?_⟩
  by_cases hx0 : x = 0
  · subst x
    simp [gridKernel_zero M hM]
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hg := (gridKernel_mem_unit M hM x).1
  have hs := sinc_lower_on_unit hx
  have hs2 : (25 : ℝ) / 36 ≤ Real.sinc x ^ 2 := by
    nlinarith only [hs, sq_nonneg (Real.sinc x - 5 / 6)]
  have he := sinc_sq_factor M hM x
  rw [Real.sinc_of_ne_zero (mul_ne_zero hm.ne' hx0), div_pow, mul_pow] at he
  have he' : Real.sin ((M : ℝ) * x) ^ 2 =
      gridKernel M x * Real.sinc x ^ 2 * ((M : ℝ) ^ 2 * x ^ 2) :=
    (div_eq_iff (mul_ne_zero (pow_ne_zero 2 hm.ne') (pow_ne_zero 2 hx0))).mp he
  have hfirst : gridKernel M x - Real.sinc ((M : ℝ) * x) ^ 2 ≤
      gridKernel M x * (x ^ 2 / 3) := by
    rw [sinc_sq_factor M hM, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (sinc_sq_defect_le x) hg
  have hscale := mul_le_mul_of_nonneg_left hs2
    (mul_nonneg (mul_nonneg hg (sq_nonneg x)) (sq_nonneg (M : ℝ)))
  apply (le_div_iff₀ (by positivity : 0 < 25 * (M : ℝ) ^ 2)).mpr
  have hfirst' := mul_le_mul_of_nonneg_right hfirst
    (by positivity : 0 ≤ 25 * (M : ℝ) ^ 2)
  nlinarith only [hfirst', hscale, he']

/--
info: 'RiemannResearch.Analysis.FejerFrequencyGrid.gridKernel_sub_sinc_sq_sin_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gridKernel_sub_sinc_sq_sin_bounds


/-- Jordan's inequality gives a uniform sinc lower bound on the central
half-period. Source: user-provided alias-cell argument, December 3, 2026. -/
theorem sinc_lower_on_half_pi {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc x := by
  have hpos (t : ℝ) (ht : 0 < t) (ht' : t ≤ Real.pi / 2) :
      2 / Real.pi ≤ Real.sinc t := by
    rw [Real.sinc_of_ne_zero ht.ne']
    exact (le_div_iff₀ ht).mpr (Real.mul_le_sin ht.le ht')
  rcases lt_trichotomy x 0 with h | h | h
  · simpa only [Real.sinc_neg] using hpos (-x) (neg_pos.mpr h)
      (by simpa only [abs_of_neg h] using hx)
  · subst x
    rw [Real.sinc_zero]
    exact (div_le_one Real.pi_pos).mpr Real.two_le_pi
  · exact hpos x h (by simpa only [abs_of_pos h] using hx)

/-- The grid kernel has period pi, including exact aliases. -/
theorem gridKernel_add_int_mul_pi (M : ℕ) (x : ℝ) (k : ℤ) :
    gridKernel M (x + (k : ℝ) * Real.pi) = gridKernel M x := by
  rw [gridKernel_eq_cosAverage, gridKernel_eq_cosAverage]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he :
      (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (2 * (x + (k : ℝ) * Real.pi)) =
        (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (2 * x) +
          (((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [he, Real.cos_add_int_mul_two_pi]

/-- Within one half-period, multiplying the kernel by the squared phase
removes its apparent singularity. The estimate includes phase zero. -/
theorem gridKernel_half_pi_mul_sq_le (M : ℕ) (hM : 0 < M)
    (x : ℝ) (hx : |x| ≤ Real.pi / 2) :
    (M : ℝ)^2 * x^2 * gridKernel M x ≤ Real.pi^2 / 4 := by
  by_cases hx0 : x = 0
  · subst x
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul]
    positivity
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hg := (gridKernel_mem_unit M hM x).1
  have hs : 2 ≤ Real.sinc x * Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp (sinc_lower_on_half_pi hx)
  have hs2 : 4 ≤ Real.sinc x ^ 2 * Real.pi ^ 2 := by
    nlinarith only [hs, sq_nonneg (Real.sinc x * Real.pi - 2)]
  have he := sinc_sq_factor M hM x
  rw [Real.sinc_of_ne_zero (mul_ne_zero hm.ne' hx0), div_pow, mul_pow] at he
  have he' : Real.sin ((M : ℝ) * x)^2 =
      gridKernel M x * Real.sinc x^2 * ((M : ℝ)^2 * x^2) :=
    (div_eq_iff (mul_ne_zero (pow_ne_zero 2 hm.ne') (pow_ne_zero 2 hx0))).mp he
  have hscale := mul_le_mul_of_nonneg_left hs2
    (mul_nonneg (mul_nonneg (sq_nonneg (M : ℝ)) (sq_nonneg x)) hg)
  have hepi := congrArg (fun a : ℝ => a * Real.pi^2) he'
  have hsin := mul_le_mul_of_nonneg_right
    (Real.sin_sq_le_one ((M : ℝ) * x)) (sq_nonneg Real.pi)
  nlinarith only [hscale, hepi, hsin]

/-- Central-cell surplus with no diameter restriction on the complete
ordinate family. The zero phase has exactly zero surplus. -/
theorem gridKernel_sub_sinc_sq_half_pi_bounds (M : ℕ) (hM : 0 < M)
    (x : ℝ) (hx : |x| ≤ Real.pi / 2) :
    0 ≤ gridKernel M x - Real.sinc ((M : ℝ) * x)^2 ∧
      gridKernel M x - Real.sinc ((M : ℝ) * x)^2 ≤
        Real.pi^2 / (12 * (M : ℝ)^2) := by
  refine ⟨(gridKernel_sub_sinc_sq_bounds M hM x).1, ?_⟩
  have hg := (gridKernel_mem_unit M hM x).1
  have hfirst : gridKernel M x - Real.sinc ((M : ℝ) * x)^2 ≤
      gridKernel M x * (x^2 / 3) := by
    rw [sinc_sq_factor M hM, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (sinc_sq_defect_le x) hg
  have hphase := gridKernel_half_pi_mul_sq_le M hM x hx
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  apply (le_div_iff₀ (by positivity : 0 < 12 * (M : ℝ)^2)).mpr
  have hscale := mul_le_mul_of_nonneg_right hfirst
    (by positivity : 0 ≤ 12 * (M : ℝ)^2)
  nlinarith only [hscale, hphase]

/-- The residual-coordinate envelope on any alias cell. Together with
`gridKernel_mem_unit`, this yields the minimum of one and the inverse-square
envelope for nonzero residual. -/
theorem gridKernel_mul_sq_le (M : ℕ) (hM : 0 < M) (W r : ℝ)
    (hr : |W / (M : ℝ) * r / 2| ≤ Real.pi / 2) :
    W^2 * r^2 * gridKernel M (W / (M : ℝ) * r / 2) ≤ Real.pi^2 := by
  have h := gridKernel_half_pi_mul_sq_le M hM (W / (M : ℝ) * r / 2) hr
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have he : (M : ℝ)^2 * (W / (M : ℝ) * r / 2)^2 = W^2 * r^2 / 4 := by
    field_simp [hm]
    <;> ring
  rw [he] at h
  nlinarith only [h]

/--
info: 'RiemannResearch.Analysis.FejerFrequencyGrid.gridKernel_sub_sinc_sq_half_pi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gridKernel_sub_sinc_sq_half_pi_bounds

/--
info: 'RiemannResearch.Analysis.FejerFrequencyGrid.gridKernel_add_int_mul_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gridKernel_add_int_mul_pi

/--
info: 'RiemannResearch.Analysis.FejerFrequencyGrid.gridKernel_mul_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gridKernel_mul_sq_le

end RiemannResearch.Analysis.FejerFrequencyGrid
