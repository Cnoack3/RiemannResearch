/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.AriasRodgersDyadicFirstGap
import RiemannResearch.Analysis.AriasRodgersSpacingCondition
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.PrimeTwoDyadicSine
import RiemannResearch.Analysis.ActualZeroReciprocalConstant
import RiemannResearch.Analysis.OrdinateLagPhase
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cosine and sine losses in the signed zero contour

Source: the requested unconditional ShortSigned estimate. The comparison
with the tangent uses every consecutive pair and retains truncation at R.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open Set ActualZeroOrdinate AriasRodgersHeight MontgomeryPositiveGap PrimeCountingWindow
open OrdinateLagPhase DyadicFirstGapContour ThreePrimeFirstGap AriasRodgersSpacing

private theorem gap_pos' {T : ℝ} (hT : 1 < T) (j : ℕ) : 0 ≤ gap T j := by
  have he : gap T j = MontgomeryPositiveGap.unfoldingScale T * PrimeTwoDyadicSine.physical j := by
    simp only [gap, PrimeTwoDyadicSine.physical, contourOrdinate_eq zero_lt_one
      ActualZeroReciprocalConstant.cutoff_one_empty]
  rw [he]
  exact mul_nonneg (DyadicAnchoredSinePairs.scale_pos hT).le
    (PrimeTwoDyadicSine.physical_bounds j).1

private theorem card_eq {T : ℝ} (ht : 1 < T) :
    (dyadicGapStarts T).card = Ncount T (2 * T) := by
  have he := Ncount_add (a := 0) (b := T) (zero_lt_one.trans ht).le
    (show T ≤ 2*T by linarith)
  simp [dyadicGapStarts,he]

/-- The cosine deficit and the loss relative to the tangent of sine at zero.
The latter includes the full height of the portion beyond R. -/
def cosLoss (T q R : ℝ) : ℝ :=
  (∑ j ∈ dyadicGapStarts T, (1 - Real.cos (q * min (gap T j) R))) / (Ncount T (2 * T) : ℝ)

def sinLoss (T q R : ℝ) : ℝ :=
  (∑ j ∈ dyadicGapStarts T, (q * gap T j - Real.sin (q * min (gap T j) R))) /
    (Ncount T (2 * T) : ℝ)

theorem cosLoss_nn (T q R : ℝ) : 0 ≤ cosLoss T q R :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)

theorem sinLoss_nn {T q R : ℝ} (ht : 1 < T) (hq : 0 ≤ q) (hr : 0 ≤ R) :
    0 ≤ sinLoss T q R := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro j _
  apply sub_nonneg.mpr
  have hp := mul_nonneg hq (le_min (gap_pos' ht j) hr)
  exact (Real.sin_le hp).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hq)

theorem contour_re {T R : ℝ} (ht : 1 < T) (hn : 0 < Ncount T (2 * T)) (hr : 0 ≤ R)
    (q : ℝ) : (contourIntegral T q R).re = 1 - cosLoss T q R := by
  rw [contourIntegral_eq_clipped ht hr hn,← Complex.ofReal_natCast,Complex.div_ofReal_re,
    Complex.re_sum,cosLoss,Finset.sum_sub_distrib,Finset.sum_const,card_eq ht,nsmul_eq_mul,
    mul_one,sub_div,div_self (by positivity),sub_sub_cancel]
  simp only [phase, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

theorem contour_im {T R : ℝ} (ht : 1 < T) (hn : 0 < Ncount T (2 * T)) (hr : 0 ≤ R)
    (q : ℝ) : (contourIntegral T q R).im = q * meanGap T - sinLoss T q R := by
  rw [contourIntegral_eq_clipped ht hr hn,← Complex.ofReal_natCast,Complex.div_ofReal_im,
    Complex.im_sum,meanGap,sinLoss,Finset.sum_sub_distrib,← Finset.mul_sum,sub_div,
    mul_div_assoc,sub_sub_cancel]
  simp only [phase,mul_comm Complex.I,Complex.exp_ofReal_mul_I_im]

/-- Without an empirical second moment a uniform linear bound still holds. -/
theorem contour_dist_one {T R : ℝ} (ht : 1 < T) (hn : 0 < Ncount T (2 * T))
    (hr : 0 ≤ R) (q : ℝ) :
    ‖contourIntegral T q R - 1‖ ≤ |q| * meanGap T := by
  have hs : (∑ _ ∈ dyadicGapStarts T, (1:ℂ)) = Ncount T (2 * T) := by
    simp [card_eq ht]
  have he : contourIntegral T q R - 1 =
      (∑ j ∈ dyadicGapStarts T, (phase q (min (gap T j) R) - 1)) /
          (Ncount T (2 * T) : ℂ) := by
    rw [contourIntegral_eq_clipped ht hr hn,Finset.sum_sub_distrib,hs,sub_div,
      div_self (by exact_mod_cast hn.ne' : (Ncount T (2 * T) : ℂ) ≠ 0)]
  rw [he,norm_div,Complex.norm_natCast,meanGap,← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have hh := phase_norm_sub_le q (min (gap T j) R) 0
  rw [show phase q 0 = 1 by simp [phase],sub_zero,abs_of_nonneg
    (le_min (gap_pos' ht j) hr)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))

/-- The exact fourth-order loss at the two adjacent frequencies. -/
theorem quartic_loss (T q R : ℝ) :
    4 * cosLoss T q R - cosLoss T (2*q) R =
      (∑ j ∈ dyadicGapStarts T, 2 * (1 - Real.cos (q * min (gap T j) R))^2) /
        (Ncount T (2 * T) : ℝ) := by
  rw [cosLoss,cosLoss,← mul_div_assoc,← sub_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc (2:ℝ) q,Real.cos_two_mul]
  ring

theorem quartic_loss_nn (T q R : ℝ) : 0 ≤ 4 * cosLoss T q R - cosLoss T (2*q) R := by
  rw [quartic_loss]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

/-- A second sine contrast integrates the nonnegative cosine square. -/
theorem sine_contrast (x : ℝ) :
    (∫ t in (0:ℝ)..x, 4 * (1 - Real.cos t)^2) =
      6*x - 8*Real.sin x + Real.sin (2*x) := by
  let f := fun u : ℝ => 6*u - 8*Real.sin u + Real.sin (2*u)
  have hd (u : ℝ) (_ : u ∈ Set.uIcc 0 x) :
      HasDerivAt f (4 * (1 - Real.cos u)^2) u := by
    have h1 := (hasDerivAt_id' u).const_mul (6:ℝ)
    have h2 := (Real.hasDerivAt_sin u).const_mul (8:ℝ)
    have h3 := ((hasDerivAt_id' u).const_mul (2:ℝ)).sin
    rw [show 4 * (1 - Real.cos u)^2 =
      6*1 - 8*Real.cos u + Real.cos (2*u)*(2*1) by rw [Real.cos_two_mul]; ring]
    exact (h1.sub h2).add h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun t : ℝ => 4 * (1 - Real.cos t)^2)).intervalIntegrable _ _)]
  simp [f]

theorem quintic_loss (T q R : ℝ) :
    8 * sinLoss T q R - sinLoss T (2*q) R =
      (∑ j ∈ dyadicGapStarts T, (6*q*(gap T j - min (gap T j) R) +
        ∫ t in (0:ℝ)..(q * min (gap T j) R), 4 * (1 - Real.cos t)^2)) /
      (Ncount T (2 * T) : ℝ) := by
  rw [sinLoss,sinLoss,← mul_div_assoc,← sub_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [sine_contrast,mul_assoc (2:ℝ) q]
  ring

theorem quintic_loss_nn {T q R : ℝ} (ht : 1 < T) (hq : 0 ≤ q) (hr : 0 ≤ R) :
    0 ≤ 8 * sinLoss T q R - sinLoss T (2*q) R := by
  rw [quintic_loss]
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro j _
  apply add_nonneg
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (min_le_left _ _))
  · exact intervalIntegral.integral_nonneg (mul_nonneg hq (le_min (gap_pos' ht j) hr))
      fun t _ => by positivity

/--
info: 'RiemannResearch.Analysis.HarmonicGap.quartic_loss'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quartic_loss

/--
info: 'RiemannResearch.Analysis.HarmonicGap.sine_contrast'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sine_contrast

/--
info: 'RiemannResearch.Analysis.HarmonicGap.quintic_loss'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quintic_loss

/--
info: 'RiemannResearch.Analysis.HarmonicGap.quintic_loss_nn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quintic_loss_nn

/--
info: 'RiemannResearch.Analysis.HarmonicGap.cosLoss_nn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cosLoss_nn

/--
info: 'RiemannResearch.Analysis.HarmonicGap.sinLoss_nn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sinLoss_nn

/--
info: 'RiemannResearch.Analysis.HarmonicGap.contour_re'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contour_re

/--
info: 'RiemannResearch.Analysis.HarmonicGap.contour_im'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contour_im

/--
info: 'RiemannResearch.Analysis.HarmonicGap.contour_dist_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contour_dist_one

end RiemannResearch.Analysis.HarmonicGap
