/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ConreyBaluyotMovingRemainder
import RiemannResearch.Analysis.ConreyBaluyotMovingMain
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import RiemannResearch.Analysis.ConreyBaluyotSharpTwists
import RiemannResearch.Analysis.SelbergRealJordanMollifier
import RiemannResearch.Analysis.SelbergWeightedRadical
import RiemannResearch.RH.RealZetaNonvanishing

/-!
# Removing the dual term without a loss in the upper bound

The reference kernels follow the main terms of K. Pratt and N. Robles,
*Perturbed moments and a longer mollifier for critical zeros of ζ*,
Theorem 1.1, https://arxiv.org/abs/1706.04593 . We only use their
form to define an exact subtraction. Their smoothed error estimate
with shifts O(1/log T) is not used on this grid.

The two reference kernels are subtracted exactly on the sharp block.
After summation the dual term is nonpositive, by the real Jordan
decomposition at exponent 2(1-σ) and negativity of zeta on (0,1).
The resulting signed remainder still needs an analytic estimate.
-/
noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ConreyBaluyot
open SelbergMollifier ActualZeroOrdinate

def dualScalar (σ T : ℝ) : ℝ :=
  (riemannZeta ((2 * (1 - σ) : ℝ) : ℂ)).re *
    ∫ t in T / 2..T, (t / (2 * Real.pi)) ^ (1 - 2 * σ)

def sharpDual (σ T : ℝ) (q : ℕ × ℕ) : ℝ :=
  dualScalar σ T * sharpPower (1 - σ) q

def twoPoleRemainder (σ y T : ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ sharpRatios N, sharpRatioWeight σ y N q *
    (sharpTwist σ T q - sharpPole σ T q - sharpDual σ T q)

theorem sharpDual_grouped (σ y T : ℝ) (N : ℕ) :
    ∑ q ∈ sharpRatios N, sharpRatioWeight σ y N q * sharpDual σ T q =
      dualScalar σ T * gcdForm (2 * (1 - σ)) N
        (fun n => sharpAmplitude σ y n * (n : ℝ) ^ (-(1 - σ))) := by
  rw [← sharpPower_grouped,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  unfold sharpDual
  ring

theorem sharpDual_nonpos {σ T : ℝ} (hs : 1 / 2 < σ) (hs' : σ < 1)
    (ht : 0 < T) (y : ℝ) (N : ℕ) :
    ∑ q ∈ sharpRatios N, sharpRatioWeight σ y N q * sharpDual σ T q ≤ 0 := by
  rw [sharpDual_grouped]
  have ha : 0 < 2 * (1 - σ) := by linarith
  apply mul_nonpos_of_nonpos_of_nonneg
  · apply mul_nonpos_of_nonpos_of_nonneg
      (RiemannResearch.RH.riemannZeta_ofReal_re_neg _ ha (by linarith)).le
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t h
    exact Real.rpow_nonneg (div_nonneg (by linarith only [h.1,ht]) (by positivity)) _
  · exact gcdForm_nonneg ha N _

theorem sharpRemainder_eq_dual_add (σ y T : ℝ) (N : ℕ) :
    sharpRemainder σ y T N =
      (∑ q ∈ sharpRatios N, sharpRatioWeight σ y N q * sharpDual σ T q) +
        twoPoleRemainder σ y T N := by
  unfold sharpRemainder twoPoleRemainder
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

def movingTwoPoleRemainder (T : ℝ) (k : ℕ) : ℝ :=
  twoPoleRemainder (movingSigma T k) (movingScale T k) T (movingLength T k)

theorem movingRemainder_le_twoPole {B : ℝ} (_hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
    movingRemainder T k ≤ movingTwoPoleRemainder T k := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (moving_ratio_tendsto_zero B).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)]
    with T ht hcap
  intro k hk hb
  have hl := Real.log_pos ht
  rw [← mul_div_assoc] at hcap
  have hq := (div_le_div_of_nonneg_right hb hl.le).trans hcap
  have hk0 : 0 < k := by omega
  have hs : 1 / 2 < movingSigma T k :=
    lt_add_of_pos_right _ (by positivity : 0 < (k : ℝ) / Real.log T)
  have hs' : movingSigma T k < 1 := by unfold movingSigma; linarith only [hq]
  rw [movingRemainder,sharpRemainder_eq_dual_add,movingTwoPoleRemainder]
  exact add_le_of_nonpos_left (sharpDual_nonpos hs hs' (zero_lt_one.trans ht) _ _)

/-- After removing both kernels the only unbounded term here is the
signed sharp-interval remainder. The linear error saves any fixed power. -/
theorem moving_energy_twoPole_upper {B : ℝ} (hB : 0 < B) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingEnergy T k ≤ (4 * Real.exp 2 + 4) * T * Real.exp (-2 * (k : ℝ)) +
        movingTwoPoleRemainder T k + C * T / Real.log T ^ A := by
  obtain ⟨C,hC,h⟩ := moving_linear_log_saving hB A
  refine ⟨2 * C,by positivity,?_⟩
  filter_upwards [h, movingLength_bounds hB, moving_firstPole_bound hB,
    movingRemainder_le_twoPole hB,eventually_gt_atTop (1 : ℝ)] with T hj hlen hp hr ht
  intro k hk hb
  obtain ⟨hy,hN,_,_⟩ := hlen k hk hb
  have hy1 : 1 < movingScale T k := by linarith only [hy]
  let J := ∫ t in T / 2..T, movingProduct T k t - 1
  have hJ : ‖J‖ ≤ C * T / Real.log T ^ A :=
    (le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos ht) _)).mpr (hj k hk hb)
  have hlo := (abs_le.mp ((Complex.abs_re_le_norm J).trans hJ)).1
  rw [movingEnergy_signed_identity (zero_lt_one.trans ht) hy1 hN,
    show 2 * C * T / Real.log T ^ A = 2 * (C * T / Real.log T ^ A) by ring]
  unfold J at hlo
  linarith only [hp k hk hb,hr k hk hb,hlo]

theorem moving_energy_of_twoPole_log {B A : ℝ} (hB : 0 < B) (hA : 2 * B ≤ A)
    (hr : ∃ K H : ℝ, 0 ≤ K ∧ ∀ T : ℝ, H ≤ T →
      T ∈ Set.range (fun j : ℕ => (2 : ℝ) ^ j) →
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ B * Real.log (Real.log T) →
      movingTwoPoleRemainder T k ≤ K * T / Real.log T ^ A) :
    MovingEnergyUpper B := by
  apply MovingRemainderLogUpper.energy hB hA
  obtain ⟨K,H,hK,h⟩ := hr
  obtain ⟨U,hU⟩ := eventually_atTop.mp (movingRemainder_le_twoPole hB)
  refine ⟨K,max H U,hK,?_⟩
  intro T ht hd k hk hb
  exact (hU T ((le_max_right _ _).trans ht) k hk hb).trans
    (h T ((le_max_left _ _).trans ht) hd k hk hb)

end RiemannResearch.Analysis.ConreyBaluyot
