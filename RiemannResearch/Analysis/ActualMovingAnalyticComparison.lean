/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.MovingExcessProfileBarrier
import RiemannResearch.Analysis.ActualMovingDetectorFMZ

/-!
# Compare the real zero sum with the clipped approximation error

Source: the moving excess question. Uniformly on the grid, the entire
linear and horizontal error costs one inverse log relative to the target.
The Ingham comparison is unconditional as well. The positive mean square
is only estimated by hypothesis in the final FMZ corollary.
-/
noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ConreyBaluyot
open ActualZeroOrdinate

theorem moving_analytic_comparison {B : ℝ} (hB : 0 < B) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      4 * Real.pi * rightLogExcessWindow (T / 2) T (1 / 2 + (k : ℝ) / Real.log T) ≤
        min (D * T * (Real.exp (-2 * (k : ℝ)) * (Real.log T) ^ (2 + (2 / 3) * B)))
          (movingEnergy T k + C * T * Real.exp (-2 * (k : ℝ)) / Real.log T) := by
  obtain ⟨F,hF,hf⟩ := moving_excess_with_log_loss B
  obtain ⟨A,hA,ha⟩ := eventually_movingMoment_detector hB
  obtain ⟨K,hK,hk⟩ := moving_linear_log_saving hB (2 * B + 1)
  refine ⟨A + 2 * K, 4 * Real.pi * F, by positivity, by positivity, ?_⟩
  filter_upwards [hf,ha,hk,eventually_gt_atTop (1 : ℝ),
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (moving_ratio_tendsto_zero (2 + 2 * B)).eventually_le_const zero_lt_one]
    with T hi hw hm ht hcap hbudget
  intro k hk2 hb
  have ht0 := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  rw [← mul_div_assoc] at hcap hbudget
  apply le_min
  · have hs := (div_le_div_of_nonneg_right hb hl.le).trans hcap
    have hv : 1 / 2 + (k : ℝ) / Real.log T ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨le_add_of_nonneg_right (by positivity),by linarith only [hs]⟩
    have he : (1 / 2 + (k : ℝ) / Real.log T - 1 / 2) * Real.log T = (k : ℝ) := by
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hl.ne']
    have h := hi (T / 2) (by linarith only [ht0]) _ hv (he.le.trans hb)
    rw [he] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * Real.pi)).trans_eq (by ring)
  · have hcost : Real.log T ^ 2 ≤ T * Real.exp (-2 * (k : ℝ)) := by
      have he : 2 * Real.log (Real.log T) ≤ Real.log T + -2 * (k : ℝ) := by
        linarith only [(div_le_iff₀ hl).mp hbudget,hb]
      have h := Real.exp_le_exp.mpr he
      rw [Real.exp_add, Real.exp_log ht0, two_mul, Real.exp_add, Real.exp_log hl] at h
      simpa only [sq] using h
    have hlin := hm k hk2 hb
    rw [Real.rpow_add hl, Real.rpow_one, Real.rpow_def_of_pos hl] at hlin
    have hsmall : (∫ t in T / 2..T, movingProduct T k t - 1).re * Real.log T ≤
        K * T * Real.exp (-2 * (k : ℝ)) := by
      have h := (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        (mul_nonneg (Real.exp_pos _).le hl.le)).trans hlin
      have hd := (le_div_iff₀ (Real.exp_pos (Real.log (Real.log T) * (2 * B)))).mpr
        (show (∫ t in T / 2..T, movingProduct T k t - 1).re * Real.log T *
          Real.exp (Real.log (Real.log T) * (2 * B)) ≤ K * T by linarith only [h])
      rw [div_eq_mul_inv (K * T),← Real.exp_neg] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hb]))
        (by positivity))
    apply sub_le_iff_le_add'.mp
    apply (le_div_iff₀ hl).mpr
    linarith only [mul_le_mul_of_nonneg_right (hw k hk2 hb) hl.le,
      congrArg (fun x : ℝ => x * Real.log T) (movingMoment_center ht0 k),
      hsmall, mul_le_mul_of_nonneg_left hcost hA]

/-- An explicit sufficient hypothesis for the short FMZ route. -/
theorem rational_FMZ_of_moving_energy (he : MovingEnergyUpper (3 / 7)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      ∀ q : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ᶠ T : ℝ in atTop,
        ∀ n m : ℕ, 1 ≤ m → m < n →
        let u := Real.log ((n : ℝ) / (m : ℝ))
        Real.log n + 3 * u / 2 ≤ θ * Real.log T →
          ‖ordinateSum T u / (T : ℂ) + (rationalLandauMain n m : ℂ)‖ ≤
            (2 * C / (4 - (2 * θ / 5) ^ 2)) * u ^ 2 / Real.log T +
              L / (Real.log T) ^ q := by
  have hd := ((moving_moment_iff_energy (by norm_num : (0 : ℝ) < 3 / 7)).mpr he).excess
    (by norm_num)
  obtain ⟨C,hC,_,h⟩ := rational_FMZ_three_sevenths hd
  exact ⟨C + 1,by positivity,h 1 zero_lt_one⟩

#print axioms moving_analytic_comparison
#print axioms rational_FMZ_of_moving_energy

end RiemannResearch.Analysis.ConreyBaluyot
