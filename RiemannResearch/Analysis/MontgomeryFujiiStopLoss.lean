import RiemannResearch.Analysis.SelbergShortWindowMeanSquare
import RiemannResearch.Analysis.SelbergPrimeCubeIncrement
import RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.ActualZeroDiscrepancy
import RiemannResearch.Analysis.HighMomentTransfer
import RiemannResearch.Analysis.GLSSZeroCounts
import Mathlib.Tactic

/-!
# A simultaneous argument bound from one untranslated approximation

The classical unshifted estimate is recorded in Goldston, Notes on pair
correlation of zeros and prime numbers, Theorem 8 (10.5),
https://arxiv.org/pdf/math/0412313. This module proves a transfer and
keeps that analytic premise explicit. Height-dependent constants in the
untranslated approximation cancel before the prime moment estimate.
-/
noncomputable section
open Filter MeasureTheory
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open RiemannResearch.HighMomentTransfer ActualZeroDiscrepancy MicroscopicSelbergPrimeTrace

def CenteredSelbergApproximation : Prop :=
  ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ T : ℝ in atTop, ∃ a : ℝ,
    evenMoment (fun t => discrepancy t - (polynomial (primeCutoff (2 * T)) t + a))
      1 0 (2 * T) ≤ T * V

theorem UnshiftedSelbergMeanSquare.centered (hs : UnshiftedSelbergMeanSquare) :
    CenteredSelbergApproximation := by
  obtain ⟨V, h⟩ := hs
  refine ⟨|V|, abs_nonneg _, ?_⟩
  filter_upwards [h, eventually_ge_atTop (0:ℝ)] with T ht hp
  refine ⟨0, ?_⟩
  simp only [add_zero]
  exact ht.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp)

theorem pureMoment_le_unshifted {T r V a : ℝ} (ht : 2 ≤ T) (hr : 0 ≤ r)
    (hrT : r ≤ unfoldedLength T)
    (ha : evenMoment (fun t => discrepancy t - (polynomial (primeCutoff (2 * T)) t + a))
      1 0 (2 * T) ≤ T * V) :
    pureArgumentWidthMoment T r ≤ 10080 * Real.log (1 + (8 * Real.pi * r)^2) + 6 * V := by
  let L := Real.log T / (2 * Real.pi)
  let h := r / L
  let f := fun t => polynomial (primeCutoff (2 * T)) t + a
  have hf : Continuous f := by unfold f polynomial; fun_prop
  have ht0 : 0 < T := by linarith
  have hl : 0 < L := div_pos (Real.log_pos (by linarith)) (by positivity)
  have hh : 0 ≤ h := div_nonneg hr hl.le
  have hhT : h ≤ T := (div_le_iff₀ hl).mpr (by
    rw [show T * L = unfoldedLength T by unfold L unfoldedLength; ring]
    exact hrT)
  have hp : evenMoment (fun t => f (t + h) - f t) 1 0 T ≤
      T * (3360 * Real.log (1 + (8 * Real.pi * r)^2)) := by
    have hv := uniform_prime_window_second_moment ht hr
    rw [div_le_iff₀ ht0, mul_comm (3360 * _) T] at hv
    have hu : h = 2 * Real.pi * r / Real.log T := by
      unfold h L
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    simpa only [evenMoment, f, hu, add_sub_add_right_eq_sub, Real.norm_eq_abs, Nat.mul_one] using hv
  have hu := discrepancy_increment_of_unshifted_l2 f hf hh hhT hp ha
  apply (div_le_iff₀ ht0).mpr
  change (∫ t in (0:ℝ)..T, (discrepancy (t + h) - discrepancy t)^2) ≤ _
  linarith only [hu]

theorem CenteredSelbergApproximation.uniform_moment (hs : CenteredSelbergApproximation) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ T : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ unfoldedLength T →
      pureArgumentWidthMoment T r ≤ 10080 * Real.log (1 + (8 * Real.pi * r)^2) + 6 * V := by
  obtain ⟨V, hV, h⟩ := hs
  refine ⟨V, hV, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2:ℝ)] with T hu ht
  obtain ⟨a, ha⟩ := hu
  exact fun _ hr hrT => pureMoment_le_unshifted ht hr hrT ha

theorem CenteredSelbergApproximation.fujii (hs : CenteredSelbergApproximation) :
    FujiiArgumentIncrementUpper := by
  obtain ⟨V, hV, h⟩ := hs.uniform_moment
  let K := 1 + (8 * Real.pi)^2
  have hK : 1 ≤ K := le_add_of_nonneg_right (sq_nonneg _)
  have hK0 := zero_lt_one.trans_le hK
  have hl := Real.log_nonneg hK
  refine ⟨10080 * (Real.log K + 2) + 6 * V, by positivity, ?_⟩
  intro r hr
  have hr0 := zero_le_one.trans hr
  have hu : 1 ≤ Real.log (r + 2) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hx : 1 + (8 * Real.pi * r)^2 ≤ K * (r + 2)^2 := by
    unfold K
    have hy : r^2 ≤ (r + 2)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg (8 * Real.pi)),
      show 1 ≤ (r + 2)^2 by nlinarith]
  have hv := Real.log_le_log (show 0 < 1 + (8 * Real.pi * r)^2 by positivity) hx
  rw [Real.log_mul hK0.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at hv
  filter_upwards [h, eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (r * (2 * Real.pi))] with T hb ht hL
  have hrT : r ≤ unfoldedLength T := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    exact hL.trans (le_mul_of_one_le_left (Real.log_nonneg ht) ht)
  linarith only [hb r hr0 hrT, hv, mul_le_mul_of_nonneg_left hu hl,
    mul_le_mul_of_nonneg_left hu hV]

/-- info: 'RiemannResearch.Analysis.MontgomeryPositiveGap.CenteredSelbergApproximation.fujii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CenteredSelbergApproximation.fujii

end RiemannResearch.Analysis.MontgomeryPositiveGap
