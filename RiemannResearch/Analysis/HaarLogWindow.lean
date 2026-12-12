/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.LogarithmicFejerPositiveMajorant
import RiemannResearch.Analysis.FiniteTwistedMoment

/-!
# A mean-square bound by a difference of adjacent frequency windows

This is a zero-mean version of the short-interval device in Gallagher's
lemma. The multiplier is the squared Fourier transform of the difference
of the indicators of [0,1] and [1,2]. We prove the formula directly by
tent inversion. It vanishes at time zero, is bounded below on the dyadic
block, and leaves only frequency distances strictly below 2/T.

The signed kernel is K(x) = 4 max(1-|x|,0) - max(2-|x|,0).
It is important to keep the negative lobe.
-/

noncomputable section
open Complex Filter Set MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.HaarLogWindow
open MarkedFourierTail TentFourierIntegral TentFourierInversion

def kernel (x : ℝ) : ℝ := 4 * tent 1 x - tent 2 x

def multiplier (u : ℝ) : ℝ := 4 * tentTransform 1 u - tentTransform 2 u

@[simp] theorem kernel_zero : kernel 0 = 2 := by norm_num [kernel, tent]

theorem kernel_vanish {x : ℝ} (hx : 2 ≤ |x|) : kernel x = 0 := by
  rw [kernel, tent_eq_zero_of_le_abs (by linarith : 1 ≤ |x|), tent_eq_zero_of_le_abs hx]
  ring

theorem multiplier_formula (u : ℝ) :
    multiplier u = 4 * (Real.pi * u) ^ 2 * (tentTransform 1 u) ^ 2 := by
  by_cases hu : u = 0
  · subst u
    norm_num [multiplier, tentTransform]
  have hp : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu
  unfold multiplier
  simp only [tentTransform, if_neg hu, mul_one,
    show Real.pi * 2 * u = 2 * (Real.pi * u) by ring, Real.sin_two_mul]
  field_simp
  rw [show Real.cos (Real.pi * u) ^ 2 = 1 - Real.sin (Real.pi * u) ^ 2 by
    linarith only [Real.sin_sq_add_cos_sq (Real.pi * u)]]
  ring

theorem multiplier_nonneg (u : ℝ) : 0 ≤ multiplier u := by
  rw [multiplier_formula]
  positivity

@[simp] theorem multiplier_zero : multiplier 0 = 0 := by simp [multiplier_formula]

theorem multiplier_lower {u : ℝ} (hu : 1 / 4 ≤ Real.pi * u) (hu' : Real.pi * u ≤ 1 / 2) :
    1 ≤ 64 * multiplier u := by
  have hu0 : 0 ≤ u := nonneg_of_mul_nonneg_right (by linarith) Real.pi_pos
  have h : 1 * |u| ≤ 1 / 2 := by
    rw [one_mul, abs_of_nonneg hu0]
    linarith only [hu', hu0, mul_le_mul_of_nonneg_right Real.pi_gt_three.le hu0]
  have ht := FractionalFejer.tentTransform_lower (by norm_num : (0 : ℝ) ≤ 1) h
  have ht' : 1 / 4 ≤ tentTransform 1 u := by linarith only [ht]
  rw [multiplier_formula]
  calc
    (1 : ℝ) = 64 * (4 * (1 / 4 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) := by norm_num
    _ ≤ _ := by gcongr

private def haarPhase (x u : ℝ) : ℂ :=
  exp (((2 * Real.pi * u * x : ℝ) : ℂ) * I)

private theorem integrable_haarPhase (x v : ℝ) :
    Integrable (fun u => haarPhase x u * (tentTransform v u : ℂ)) := by
  apply (tentTransform_integrable_complex v).mono
  · exact (show Continuous (haarPhase x) by unfold haarPhase; fun_prop).aestronglyMeasurable.mul
      (tentTransform_integrable_complex v).aestronglyMeasurable
  · apply Eventually.of_forall
    intro u
    simp [haarPhase, Complex.norm_exp]

private theorem haarPhase_integral (x : ℝ) :
    Integrable (fun u => haarPhase x u * (multiplier u : ℂ)) ∧
    (∫ u, haarPhase x u * (multiplier u : ℂ)) = (kernel x : ℂ) := by
  have h1 := (integrable_haarPhase x 1).const_mul (4 : ℂ)
  have h2 := integrable_haarPhase x 2
  have he : (fun u => haarPhase x u * (multiplier u : ℂ)) =
      (fun u => 4 * (haarPhase x u * (tentTransform 1 u : ℂ)) -
        haarPhase x u * (tentTransform 2 u : ℂ)) := by
    funext u
    unfold multiplier
    push_cast
    ring
  rw [he]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, integral_const_mul]
  unfold haarPhase kernel
  rw [integral_tentTransform_phase 1 (by norm_num), integral_tentTransform_phase 2 (by norm_num)]
  push_cast
  rfl

variable {ι : Type*}

def polynomial (S : Finset ι) (a : ι → ℂ) (ω : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, a n * exp (I * t * ω n)

def weightedSquare (S : Finset ι) (a : ι → ℂ) (ω : ι → ℝ) (T u : ℝ) : ℝ :=
  multiplier u * ‖polynomial S a ω (2 * Real.pi * T * u)‖ ^ 2

def gram (S : Finset ι) (a : ι → ℂ) (ω : ι → ℝ) (T : ℝ) : ℝ :=
  (∑ m ∈ S, ∑ n ∈ S, a m * star (a n) * (kernel (T * (ω m - ω n)) : ℂ)).re

/-- The weighted integral has an exact finite, signed expression, for
arbitrary real frequencies and complex coefficients. -/
theorem weightedSquare_integral (S : Finset ι) (a : ι → ℂ) (ω : ι → ℝ) (T : ℝ) :
    Integrable (weightedSquare S a ω T) ∧
    (∫ u, weightedSquare S a ω T u) = gram S a ω T := by
  let g := fun (m n : ι) (u : ℝ) =>
    a m * star (a n) * (haarPhase (T * (ω m - ω n)) u * (multiplier u : ℂ))
  have hg (m n : ι) : Integrable (g m n) :=
    (haarPhase_integral _).1.const_mul _
  have he (u : ℝ) : (weightedSquare S a ω T u : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, g m n u := by
    have h := finite_sum_norm_sq_expansion S a ω 1 (2 * Real.pi * T * u)
    simp only [one_mul, norm_one, one_pow, ofReal_one] at h
    rw [weightedSquare, polynomial, ofReal_mul, h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [g, haarPhase]
    rw [show I * ((2 * Real.pi * T * u : ℝ) : ℂ) * (↑(ω m) - ↑(ω n)) =
      ((2 * Real.pi * u * (T * (ω m - ω n)) : ℝ) : ℂ) * I by push_cast; ring]
    ring
  have hi : Integrable (fun u => (weightedSquare S a ω T u : ℂ)) := by
    simp_rw [he]
    exact integrable_finsetSum S (fun m _ => integrable_finsetSum S (fun n _ => hg m n))
  refine ⟨hi.re, ?_⟩
  refine (integral_re hi).trans ?_
  change (∫ u, (weightedSquare S a ω T u : ℂ)).re = _
  simp_rw [he]
  rw [integral_finsetSum S (fun m _ => integrable_finsetSum S (fun n _ => hg m n))]
  unfold gram
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [integral_finsetSum S (fun n _ => hg m n)]
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [g]
  rw [integral_const_mul, (haarPhase_integral _).2]

/-- Only pairs within 2/T can contribute to the upper bound. The
normalization uses the upper endpoint T of the block. -/
theorem block_le_gram (S : Finset ι) (a : ι → ℂ) (ω : ι → ℝ) {T : ℝ} (ht : 0 < T) :
    (∫ t in T / 2..T, ‖polynomial S a ω t‖ ^ 2) ≤
      128 * Real.pi * T * gram S a ω T := by
  let l := (1 : ℝ) / (4 * Real.pi)
  let r := (1 : ℝ) / (2 * Real.pi)
  let c := 2 * Real.pi * T
  have hc : 0 < c := by unfold c; positivity
  have hl : Real.pi * l = 1 / 4 := by unfold l; field_simp
  have hr : Real.pi * r = 1 / 2 := by unfold r; field_simp
  have hlr : l ≤ r := le_of_mul_le_mul_left (by linarith only [hl, hr]) Real.pi_pos
  obtain ⟨hi, hgram⟩ := weightedSquare_integral S a ω T
  have hnn (u : ℝ) : 0 ≤ weightedSquare S a ω T u :=
    mul_nonneg (multiplier_nonneg u) (sq_nonneg _)
  have hle : (∫ u in l..r, weightedSquare S a ω T u) ≤ gram S a ω T := by
    rw [intervalIntegral.integral_of_le hlr, ← hgram]
    exact setIntegral_le_integral hi (Eventually.of_forall hnn)
  let f := fun t => ‖polynomial S a ω t‖ ^ 2
  have hf : Continuous f := by unfold f polynomial; fun_prop
  have hx : (∫ u in l..r, f (c * u)) ≤ 64 * (∫ u in l..r, weightedSquare S a ω T u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlr
      ((hf.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((hi.intervalIntegrable).const_mul _)
    intro u hu
    have h := multiplier_lower (u := u)
      (hl.ge.trans (mul_le_mul_of_nonneg_left hu.1 Real.pi_pos.le))
      ((mul_le_mul_of_nonneg_left hu.2 Real.pi_pos.le).trans hr.le)
    exact (one_mul (f (c * u))).symm.le.trans
      ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (mul_assoc _ _ _))
  have hcl : c * l = T / 2 := by unfold c; linarith only [congrArg (T * ·) hl]
  have hcr : c * r = T := by unfold c; linarith only [congrArg (T * ·) hr]
  rw [intervalIntegral.integral_comp_mul_left f hc.ne', hcl, hcr, smul_eq_mul,
    inv_mul_le_iff₀ hc] at hx
  apply hx.trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 64))
    hc.le).trans
  unfold c
  exact le_of_eq (by ring)

theorem abs_kernel_le (x : ℝ) : |kernel x| ≤ 2 := by
  rw [kernel, tent, tent, abs_le]
  have h := abs_nonneg x
  rcases le_total |x| 1 with hx | hx
  · rw [max_eq_left (by linarith : 0 ≤ 1 - |x|), max_eq_left (by linarith : 0 ≤ 2 - |x|)]
    constructor <;> linarith
  rw [max_eq_right (by linarith : 1 - |x| ≤ 0)]
  constructor
  · have hm : max (2 - |x|) 0 ≤ 2 := max_le (by linarith) (by norm_num)
    linarith
  · linarith only [le_max_right (2 - |x|) (0 : ℝ)]

end RiemannResearch.Analysis.HaarLogWindow
