/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InghamCoefficientMeanSquare
import Mathlib.Tactic

/-!
# Removing a bounded prefix of the finite inverse in a dyadic detector

The mean-value estimate comes from Montgomery and Vaughan, *Hilbert’s
inequality*, https://doi.org/10.1112/jlms/s2-8.1.73. The full inverse and
coefficient construction are described in `INGHAM_DYADIC_ONE_LOG_20261125.md`.
The square-polynomial identity and the coefficient budgets are explicit inputs.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace RiemannResearch.Analysis.DirichletMeanSquare

/-- A mean-square coefficient budget for the square of a finite inverse
gives its fourth moment on the actual interval. The second, unweighted
coefficient sum has the explicit Montgomery--Vaughan factor 52. -/
theorem inverse_prefix_fourth_of_coefficients (c : ℕ → ℂ) (N : ℕ)
    (Q : ℝ → ℂ) {H T D E : ℝ} (hHT : H ≤ T)
    (hQ : ∀ t, Q t ^ 2 = tailPartial c (1 / 2) 0 N t)
    (hD : (∑ k ∈ Finset.range N, coefficientSquareWeight c 1 (k + 1)) ≤ D)
    (hE : (∑ k ∈ Finset.range N, coefficientSquareWeight c 0 (k + 1)) ≤ E) :
    (∫ t in H..T, ‖Q t‖ ^ 4) ≤ (T - H) * D + 52 * E := by
  have h := abs_tailPartial_mean_square_sub_diagonal_le c (1 / 2) 0 N H T
  simp only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, sub_self, Nat.add_zero] at h
  have h' := (abs_le.mp h).2
  have he (t : ℝ) : ‖Q t‖ ^ 4 = ‖tailPartial c (1 / 2) 0 N t‖ ^ 2 := by
    rw [← hQ t, norm_pow]
    ring
  simp_rw [he]
  have hd := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hHT)
  linarith

end RiemannResearch.Analysis.DirichletMeanSquare

namespace RiemannResearch.Analysis.InghamInverse

/-- A fourth moment for each factor bounds the centered product on the same interval. -/
theorem centered_product_second_from_fourths (A P : ℝ → ℂ)
    (hA : Continuous A) (hP : Continuous P) {H T : ℝ} (hHT : H ≤ T) :
    (∫ t in H..T, ‖A t * P t - 1‖ ^ 2) ≤ (∫ t in H..T, ‖A t‖ ^ 4) +
      (∫ t in H..T, ‖P t‖ ^ 4) + 2 * (T - H) := by
  have ha : Continuous (fun t => ‖A t‖ ^ 4) := hA.norm.pow 4
  have hp : Continuous (fun t => ‖P t‖ ^ 4) := hP.norm.pow 4
  have hc : Continuous (fun t => ‖A t * P t - 1‖ ^ 2) :=
    ((hA.mul hP).sub continuous_const).norm.pow 2
  have hh : (∫ t in H..T, ‖A t * P t - 1‖ ^ 2) ≤
      ∫ t in H..T, ‖A t‖ ^ 4 + ‖P t‖ ^ 4 + 2 := by
    apply intervalIntegral.integral_mono_on hHT hc.continuousOn.intervalIntegrable
      ((show Continuous (fun t => ‖A t‖ ^ 4 + ‖P t‖ ^ 4 + 2) from
        (ha.add hp).add continuous_const).continuousOn.intervalIntegrable)
    intro t ht
    change ‖A t * P t - 1‖ ^ 2 ≤ ‖A t‖ ^ 4 + ‖P t‖ ^ 4 + 2
    have hz : ‖A t * P t - 1‖ ≤ ‖A t‖ * ‖P t‖ + 1 := by
      simpa only [norm_mul, norm_one] using norm_sub_le (A t * P t) (1 : ℂ)
    have hh := pow_le_pow_left₀ (norm_nonneg _) hz 2
    nlinarith only [hh, sq_nonneg (‖A t‖ * ‖P t‖ - 1),
      sq_nonneg (‖A t‖ ^ 2 - ‖P t‖ ^ 2)]
  have hsum : IntervalIntegrable (fun t => ‖A t‖ ^ 4 + ‖P t‖ ^ 4) volume H T :=
    (ha.add hp).continuousOn.intervalIntegrable
  have htwo : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume H T :=
    continuous_const.continuousOn.intervalIntegrable
  apply hh.trans_eq
  rw [intervalIntegral.integral_add hsum htwo,
    intervalIntegral.integral_add ha.continuousOn.intervalIntegrable hp.continuousOn.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (T - H) 2]

/-- A uniform bound on a finite Dirichlet polynomial converts its second
moment on the actual interval into a fourth-moment estimate. -/
theorem fourth_of_sup_and_second (f : ℝ → ℂ) (hf : Continuous f)
    {H T B D : ℝ} (hHT : H ≤ T) (hB : ∀ t ∈ Icc H T, ‖f t‖ ≤ B)
    (hD : (∫ t in H..T, ‖f t‖ ^ 2) ≤ D) :
    (∫ t in H..T, ‖f t‖ ^ 4) ≤ B ^ 2 * D := by
  have htwo : Continuous (fun t => ‖f t‖ ^ 2) := hf.norm.pow 2
  have hfour : Continuous (fun t => ‖f t‖ ^ 4) := hf.norm.pow 4
  have hmajor : Continuous (fun t => B ^ 2 * ‖f t‖ ^ 2) := continuous_const.mul htwo
  calc
    _ ≤ ∫ t in H..T, B ^ 2 * ‖f t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hHT hfour.continuousOn.intervalIntegrable
        hmajor.continuousOn.intervalIntegrable
      intro t ht
      change ‖f t‖ ^ 4 ≤ B ^ 2 * ‖f t‖ ^ 2
      calc
        _ = ‖f t‖ ^ 2 * ‖f t‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hB t ht) 2) (sq_nonneg _)
    _ = B ^ 2 * (∫ t in H..T, ‖f t‖ ^ 2) := by rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (sq_nonneg _)

/-- Pointwise decomposition of a detector costs a universal factor in its squared mean. -/
theorem integrated_square_add_le (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    {H T : ℝ} (hHT : H ≤ T) :
    (∫ t in H..T, ‖f t + g t‖ ^ 2) ≤
      2 * ((∫ t in H..T, ‖f t‖ ^ 2) + (∫ t in H..T, ‖g t‖ ^ 2)) := by
  have ha : Continuous (fun t => ‖f t‖ ^ 2) := hf.norm.pow 2
  have hb : Continuous (fun t => ‖g t‖ ^ 2) := hg.norm.pow 2
  calc
    _ ≤ ∫ t in H..T, 2 * (‖f t‖ ^ 2 + ‖g t‖ ^ 2) := by
      apply intervalIntegral.integral_mono_on hHT ((hf.add hg).norm.pow 2).continuousOn.intervalIntegrable
        (continuous_const.mul (ha.add hb)).continuousOn.intervalIntegrable
      intro t ht
      change ‖f t + g t‖ ^ 2 ≤ 2 * (‖f t‖ ^ 2 + ‖g t‖ ^ 2)
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f t) (g t)) 2
      nlinarith only [hh, sq_nonneg (‖f t‖ - ‖g t‖)]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ha.continuousOn.intervalIntegrable hb.continuousOn.intervalIntegrable]

/-- Over arbitrary dyadic families with an already bounded prefix, the
full centered detector has a linear second moment exactly when its tail does. -/
theorem dyadic_full_second_iff_tail (full pre tail : ℝ → ℝ → ℂ)
    (hc : ∀ S, Continuous (full S) ∧ Continuous (pre S) ∧ Continuous (tail S))
    (hsplit : ∀ S t, full S t = pre S t + tail S t)
    {C H : ℝ} (hH : 0 ≤ H)
    (hp : ∀ S, H ≤ S → (∫ t in 2 * S / 3..3 * S, ‖pre S t‖ ^ 2) ≤ C * S) :
    (∃ K : ℝ, ∀ S, H ≤ S → (∫ t in 2 * S / 3..3 * S, ‖full S t‖ ^ 2) ≤ K * S) ↔
    (∃ K : ℝ, ∀ S, H ≤ S → (∫ t in 2 * S / 3..3 * S, ‖tail S t‖ ^ 2) ≤ K * S) := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨2 * (K + C), ?_⟩
    intro S hS
    have hT : 2 * S / 3 ≤ 3 * S := by linarith
    have hrep (t : ℝ) : tail S t = full S t + (-pre S t) := by rw [hsplit]; ring
    have ha := integrated_square_add_le (full S) (fun t => -pre S t)
      (hc S).1 (hc S).2.1.neg hT
    simp only [norm_neg] at ha
    simp_rw [hrep]
    exact ha.trans (by nlinarith only [hp S hS, hK S hS])
  · rintro ⟨K, hK⟩
    refine ⟨2 * (C + K), ?_⟩
    intro S hS
    have hT : 2 * S / 3 ≤ 3 * S := by linarith
    simp_rw [hsplit]
    exact (integrated_square_add_le (pre S) (tail S) (hc S).2.1
      (hc S).2.2 hT).trans (by nlinarith only [hp S hS, hK S hS])

end RiemannResearch.Analysis.InghamInverse
