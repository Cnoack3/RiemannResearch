/-
Copyright (c) 2026 RiemannResearch contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicInversePrefix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Centered weights in the full-inverse detector

Section “A short-interval mean square for the terminal coefficients” of
`RiemannResearch/RH/DyadicInverseDetectorEndpoint.md` motivates the weighted
localization. Integration by parts gives the exact signed covariance before
the local mass or total variation is bounded. The finite Dirichlet block
uses the repository's Montgomery--Vaughan diagonal remainder bound,
from *Hilbert's Inequality*, https://doi.org/10.1112/jlms/s2-8.1.73.
-/

noncomputable section
open MeasureTheory Set
namespace RiemannResearch.Analysis.InghamInverse

/-- Average of the mollified weight on the physical height interval. -/
def intervalWeightMean (w : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, w t) / (b - a)

/-- Primitive of the centered weight. Its two boundary values vanish. -/
def centeredWeightPrimitive (w : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  ∫ t in a..x, w t - intervalWeightMean w a b

theorem centeredWeightPrimitive_endpoints (w : ℝ → ℝ) (hw : Continuous w)
    {a b : ℝ} (hab : a < b) :
    centeredWeightPrimitive w a b a = 0 ∧ centeredWeightPrimitive w a b b = 0 := by
  constructor
  · simp [centeredWeightPrimitive]
  · unfold centeredWeightPrimitive intervalWeightMean
    rw [intervalIntegral.integral_sub (hw.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [(sub_pos.mpr hab).ne']
    ring

theorem centeredWeightPrimitive_hasDerivAt (w : ℝ → ℝ) (hw : Continuous w)
    (a b x : ℝ) :
    HasDerivAt (centeredWeightPrimitive w a b) (w x - intervalWeightMean w a b) x := by
  have hc : Continuous (fun t => w t - intervalWeightMean w a b) :=
    hw.sub continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Exact signed part of a mixed second moment. For the inverse detector,
the two factors are the mollified zeta energy and the middle inverse energy. -/
theorem mixed_energy_eq_means_sub_centered_primitive (w P V : ℝ → ℝ)
    (hw : Continuous w) (hP : Continuous P) (hV : Continuous V)
    (hd : ∀ t, HasDerivAt P (V t) t) {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, w t * P t) =
      intervalWeightMean w a b * (∫ t in a..b, P t) -
      ∫ t in a..b, centeredWeightPrimitive w a b t * V t := by
  let m := intervalWeightMean w a b
  let W := centeredWeightPrimitive w a b
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := P) (v := W) (u' := V) (v' := fun t => w t - m) (a := a) (b := b)
    (fun t _ => hd t) (fun t _ => centeredWeightPrimitive_hasDerivAt w hw a b t)
    (hV.intervalIntegrable _ _) ((hw.sub continuous_const).intervalIntegrable _ _)
  obtain ⟨ha, hb⟩ := centeredWeightPrimitive_endpoints w hw hab
  change W a = 0 at ha
  change W b = 0 at hb
  rw [ha, hb] at hparts
  have he : (fun t => P t * (w t - m)) = fun t => w t * P t - m * P t := by
    funext t; ring
  rw [he, intervalIntegral.integral_sub (f := fun t => w t * P t) (g := fun t => m * P t)
    ((hw.mul hP).intervalIntegrable _ _)
    ((continuous_const.mul hP).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hparts
  have hc' : (fun t => V t * W t) = fun t => W t * V t := by
    funext t; exact mul_comm _ _
  rw [hc'] at hparts
  change (∫ t in a..b, w t * P t) = m * (∫ t in a..b, P t) -
    ∫ t in a..b, W t * V t
  linarith only [hparts]

/-- An absolute discrepancy bound is sufficient. A constant weight has zero
centered primitive and hence no error, even when its total mass is large. -/
theorem mixed_energy_error_le_variation (w P V : ℝ → ℝ)
    (hw : Continuous w) (hP : Continuous P) (hV : Continuous V)
    (hd : ∀ t, HasDerivAt P (V t) t) {a b D : ℝ} (hab : a < b)
    (hD : ∀ t ∈ Icc a b, |centeredWeightPrimitive w a b t| ≤ D) :
    |(∫ t in a..b, w t * P t) - intervalWeightMean w a b * (∫ t in a..b, P t)| ≤
      D * (∫ t in a..b, |V t|) := by
  let W := centeredWeightPrimitive w a b
  have hW : Continuous W := continuous_iff_continuousAt.mpr
    (fun t => (centeredWeightPrimitive_hasDerivAt w hw a b t).continuousAt)
  rw [mixed_energy_eq_means_sub_centered_primitive w P V hw hP hV hd hab]
  rw [show ∀ x y : ℝ, (x-y)-x = -y by intros; ring, abs_neg]
  calc
    |∫ t in a..b, W t * V t| ≤ ∫ t in a..b, |W t * V t| :=
      intervalIntegral.abs_integral_le_integral_abs hab.le
    _ ≤ ∫ t in a..b, D * |V t| := by
      apply intervalIntegral.integral_mono_on hab.le ((hW.mul hV).abs.intervalIntegrable _ _)
        ((continuous_const.mul hV.abs).intervalIntegrable _ _)
      intro t ht
      exact (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hD t ht) (abs_nonneg _))
    _ = _ := by rw [intervalIntegral.integral_const_mul]

/-- For a nonnegative weight, centering replaces a local cumulative mass by
an error no larger than the entire cell's mass. -/
theorem centeredWeightPrimitive_abs_le_mass (w : ℝ → ℝ) (hw : Continuous w)
    (hw₀ : ∀ t, 0 ≤ w t) {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) :
    |centeredWeightPrimitive w a b x| ≤ ∫ t in a..b, w t := by
  let M := ∫ t in a..b, w t
  let m := intervalWeightMean w a b
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le hw₀
  have hm : 0 ≤ m := div_nonneg hM (sub_pos.mpr hab).le
  have hmass : (b - a) * m = M := by
    dsimp [m, intervalWeightMean, M]
    field_simp [(sub_pos.mpr hab).ne']
  have hmain := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hw.intervalIntegrable a x) (hw.intervalIntegrable x b)
  have hp := intervalIntegral.integral_nonneg_of_forall (μ := volume) hx.1 hw₀
  have hs := intervalIntegral.integral_nonneg_of_forall (μ := volume) hx.2 hw₀
  have hb : (∫ t in a..x, w t) ≤ M := by dsimp [M]; linarith only [hmain, hs]
  have hlin : (x - a) * m ≤ M := (mul_le_mul_of_nonneg_right
    (sub_le_sub_right hx.2 a) hm).trans_eq hmass
  have hlin₀ := mul_nonneg (sub_nonneg.mpr hx.1) hm
  unfold centeredWeightPrimitive
  rw [intervalIntegral.integral_sub (hw.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, abs_le]
  change -M ≤ (∫ t in a..x, w t) - (x - a) * m ∧ (∫ t in a..x, w t) - (x - a) * m ≤ M
  constructor <;> linarith only [hp, hb, hlin, hlin₀]

/-- Cellwise localization for the terminal inverse. Local mass enters with
constant one, and the signed discrepancy theorem can give less. -/
theorem mixed_energy_cell_le_mass_times_variation (w P V : ℝ → ℝ)
    (hw : Continuous w) (hw₀ : ∀ t, 0 ≤ w t) (hP : Continuous P) (hV : Continuous V)
    (hd : ∀ t, HasDerivAt P (V t) t) {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, w t * P t) ≤
      (∫ t in a..b, w t) * ((∫ t in a..b, P t) / (b - a) + ∫ t in a..b, |V t|) := by
  have hb := (abs_le.mp (mixed_energy_error_le_variation w P V hw hP hV hd hab
    (fun _ hx => centeredWeightPrimitive_abs_le_mass w hw hw₀ hab hx))).2
  unfold intervalWeightMean at hb
  calc
    _ ≤ ((∫ t in a..b, w t) / (b - a)) * (∫ t in a..b, P t) +
        (∫ t in a..b, w t) * (∫ t in a..b, |V t|) := by linarith only [hb]
    _ = _ := by ring

/-- Localization on a finite partition of the physical height interval.
The denominator is the shortest admitted cell length. The numerator bound
is the largest admitted weight mass of one cell. -/
theorem mixed_energy_partition_le (w P V : ℝ → ℝ) (hw : Continuous w)
    (hw₀ : ∀ t, 0 ≤ w t) (hP : Continuous P) (hP₀ : ∀ t, 0 ≤ P t)
    (hV : Continuous V) (hd : ∀ t, HasDerivAt P (V t) t)
    (x : ℕ → ℝ) (n : ℕ) {d A : ℝ} (hd₀ : 0 < d)
    (hwidth : ∀ k < n, d ≤ x (k + 1) - x k)
    (hmass : ∀ k < n, (∫ t in x k..x (k + 1), w t) ≤ A) :
    (∫ t in x 0..x n, w t * P t) ≤
      A * ((∫ t in x 0..x n, P t) / d + ∫ t in x 0..x n, |V t|) := by
  have hsum (f : ℝ → ℝ) (hf : Continuous f) :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := x) (n := n)
      (fun k _ => hf.intervalIntegrable (x k) (x (k + 1)))
  calc
    _ = ∑ k ∈ Finset.range n, ∫ t in x k..x (k + 1), w t * P t :=
      (hsum _ (hw.mul hP)).symm
    _ ≤ ∑ k ∈ Finset.range n, A * ((∫ t in x k..x (k + 1), P t) / d +
        ∫ t in x k..x (k + 1), |V t|) := by
      apply Finset.sum_le_sum
      intro k hk
      have hwid := hwidth k (Finset.mem_range.mp hk)
      have hlt : x k < x (k + 1) := sub_pos.mp (hd₀.trans_le hwid)
      have hp₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hlt.le hP₀
      have hv₀ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hlt.le
        (fun t => abs_nonneg (V t))
      have hw₁ := intervalIntegral.integral_nonneg_of_forall (μ := volume) hlt.le hw₀
      have hfrac := div_le_div_of_nonneg_left hp₀ hd₀ hwid
      have hcell := mixed_energy_cell_le_mass_times_variation w P V hw hw₀ hP hV hd hlt
      calc
        _ ≤ _ := hcell
        _ ≤ A * ((∫ t in x k..x (k + 1), P t) / d + ∫ t in x k..x (k + 1), |V t|) :=
          mul_le_mul (hmass k (Finset.mem_range.mp hk)) (add_le_add hfrac le_rfl)
            (add_nonneg (div_nonneg hp₀ (sub_pos.mpr hlt).le) hv₀)
            (hw₁.trans (hmass k (Finset.mem_range.mp hk)))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, hsum P hP,
        hsum _ hV.abs]

/-- The ordinary Montgomery--Vaughan diagonal and its explicit error
control the mean part for every finite inverse block. Only the last
term still couples the weight to the Dirichlet polynomial. -/
theorem weighted_inverse_block_le_coefficients_sub_covariance
    (w V : ℝ → ℝ) (c : ℕ → ℂ) (X N : ℕ) (hw : Continuous w)
    (hw₀ : ∀ t, 0 ≤ w t) (hV : Continuous V)
    (hd : ∀ t, HasDerivAt
      (fun s => ‖DirichletMeanSquare.tailPartial c (1 / 2) X N s‖ ^ 2) (V t) t)
    {a b : ℝ} (hab : a < b) :
    (∫ t in a..b, w t * ‖DirichletMeanSquare.tailPartial c (1 / 2) X N t‖ ^ 2) ≤
      intervalWeightMean w a b * ((b - a) * (∑ k ∈ Finset.range N,
        DirichletMeanSquare.coefficientSquareWeight c 1 (k + X + 1)) +
        52 * (∑ k ∈ Finset.range N,
        DirichletMeanSquare.coefficientSquareWeight c 0 (k + X + 1))) -
      ∫ t in a..b, centeredWeightPrimitive w a b t * V t := by
  have h := DirichletMeanSquare.abs_tailPartial_mean_square_sub_diagonal_le c (1 / 2) X N a b
  norm_num only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, sub_self] at h
  have hm : 0 ≤ intervalWeightMean w a b :=
    div_nonneg (intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le hw₀)
      (sub_nonneg.mpr hab.le)
  rw [mixed_energy_eq_means_sub_centered_primitive w
    (fun s => ‖DirichletMeanSquare.tailPartial c (1 / 2) X N s‖ ^ 2) V hw
    ((DirichletMeanSquare.continuous_tailPartial c (1 / 2) X N).norm.pow 2) hV hd hab]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (by linarith only [(abs_le.mp h).2]) hm) _

/-- Under separate mean budgets, the mixed moment has linear growth exactly
when its signed centered-primitive term admits a one-sided linear bound. -/
theorem dyadic_mixed_energy_iff_signed_covariance (w P V : ℝ → ℝ → ℝ)
    (hc : ∀ S, Continuous (w S) ∧ Continuous (P S) ∧ Continuous (V S))
    (hd : ∀ S t, HasDerivAt (P S) (V S t) t)
    {H B : ℝ} (hH : 0 < H)
    (hbudget : ∀ S, H ≤ S →
      |intervalWeightMean (w S) (2 * S / 3) (3 * S) *
        (∫ t in 2 * S / 3..3 * S, P S t)| ≤ B * S) :
    (∃ K : ℝ, ∀ S, H ≤ S → (∫ t in 2 * S / 3..3 * S, w S t * P S t) ≤ K * S) ↔
    (∃ K : ℝ, ∀ S, H ≤ S →
      -(∫ t in 2 * S / 3..3 * S,
        centeredWeightPrimitive (w S) (2 * S / 3) (3 * S) t * V S t) ≤ K * S) := by
  have hident (S : ℝ) (hS : H ≤ S) :=
    mixed_energy_eq_means_sub_centered_primitive (w S) (P S) (V S)
      (hc S).1 (hc S).2.1 (hc S).2.2 (hd S) (show 2 * S / 3 < 3 * S by linarith)
  constructor <;> rintro ⟨K, hK⟩ <;> refine ⟨K + B, ?_⟩ <;> intro S hS
  · have hb := (abs_le.mp (hbudget S hS)).1
    linarith only [hident S hS, hK S hS, hb, add_mul K B S]
  · have hb := (abs_le.mp (hbudget S hS)).2
    linarith only [hident S hS, hK S hS, hb, add_mul K B S]

/-- The full centered detector and its signed middle-block covariance have
equivalent linear budgets once the removed blocks and separate means have
linear budgets. All three estimates concern the same physical interval. -/
theorem dyadic_detector_iff_signed_middle_covariance
    (full pre tail : ℝ → ℝ → ℂ) (w P V : ℝ → ℝ → ℝ)
    (hcF : ∀ S, Continuous (full S) ∧ Continuous (pre S) ∧ Continuous (tail S))
    (hsplit : ∀ S t, full S t = pre S t + tail S t)
    (hc : ∀ S, Continuous (w S) ∧ Continuous (P S) ∧ Continuous (V S))
    (hd : ∀ S t, HasDerivAt (P S) (V S t) t)
    (hprod : ∀ S t, ‖tail S t‖ ^ 2 = w S t * P S t)
    {H C B : ℝ} (hH : 0 < H)
    (hpre : ∀ S, H ≤ S → (∫ t in 2 * S / 3..3 * S, ‖pre S t‖ ^ 2) ≤ C * S)
    (hbudget : ∀ S, H ≤ S →
      |intervalWeightMean (w S) (2 * S / 3) (3 * S) *
        (∫ t in 2 * S / 3..3 * S, P S t)| ≤ B * S) :
    (∃ K : ℝ, ∀ S, H ≤ S → (∫ t in 2 * S / 3..3 * S, ‖full S t‖ ^ 2) ≤ K * S) ↔
    (∃ K : ℝ, ∀ S, H ≤ S →
      -(∫ t in 2 * S / 3..3 * S,
        centeredWeightPrimitive (w S) (2 * S / 3) (3 * S) t * V S t) ≤ K * S) := by
  rw [dyadic_full_second_iff_tail full pre tail hcF hsplit hH.le hpre]
  simp_rw [hprod]
  exact dyadic_mixed_energy_iff_signed_covariance w P V hc hd hH hbudget

end RiemannResearch.Analysis.InghamInverse
