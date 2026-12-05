/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandBulk
import RiemannResearch.Analysis.BandBound
import RiemannResearch.Analysis.BandFlatLimit

/-! # The filtered power of the horizontal contour

The projected amplitude after subtraction of the constant density is
the Abel transform of the inclusive horizontal argument plus the error
in the continuous density. A quadratic inequality, Plancherel for that
error and the unconditional logarithmic bound for the projected band
power show that the difference of the two energies tends to zero.
The conclusion holds for every fixed band, including frequencies above
one. No pointwise approximation of a microscopic zero configuration is
used. The sharp upper bound for the remaining horizontal square is open.
The inputs are the signed split, band Plancherel and the local mass
estimate in BandContourSplit, BandBulk and BandBound respectively.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap

def filteredBandPower (T r B : ℝ) (f : ℝ → ℂ) : ℝ :=
  (∫ α in Ioo (-B) B, zeroSumFilter r α * ‖f α‖^2) / flatBandMass T

def horizontalBandAmplitude (T α : ℝ) : ℂ :=
  ordinateAbelAmplitude inclusiveHorizontalArgument T (α * Real.log T)

def horizontalBandEnergy (T r B : ℝ) : ℝ :=
  filteredBandPower T r B (horizontalBandAmplitude T)

def flatCenteredAmplitude (T α : ℝ) : ℂ :=
  ordinateSum T (α * Real.log T) - flatBandAmplitude T α

theorem continuous_flatCenteredAmplitude (T : ℝ) : Continuous (flatCenteredAmplitude T) :=
  (flatProjected_continuous T).sub (continuous_flatBandAmplitude T)

/-- The discrepancy between the flat-centered and horizontal amplitudes is continuous bulk error. -/
theorem horizontalBandAmplitude_eq {T : ℝ} (hT : 1 < T) :
    horizontalBandAmplitude T = fun α => flatCenteredAmplitude T α - bandBulkFlatError T α := by
  funext α
  simp only [flatCenteredAmplitude, bandBulkFlatError, bandTransform, horizontalBandAmplitude,
    ordinateSum_eq_horizontal_add_bulk hT.le]
  ring

private theorem abs_sq_diff_le (x y : ℂ) {d : ℝ} (hd : 0 < d) :
    |‖x-y‖^2-‖x‖^2| ≤ ‖x‖^2/d + (1+d)*‖y‖^2 := by
  have ht := abs_norm_sub_norm_le (x-y) x
  rw [show x-y-x = -y by ring, norm_neg] at ht
  have hsum := norm_sub_le x y
  rw [show ‖x-y‖^2-‖x‖^2 = (‖x-y‖-‖x‖)*(‖x-y‖+‖x‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ ‖y‖*(2*‖x‖+‖y‖) := mul_le_mul ht (by linarith) (by positivity) (norm_nonneg _)
    _ ≤ _ := by
      have hu : 2*‖x‖*‖y‖-d*‖y‖^2 ≤ ‖x‖^2/d := by
        apply (le_div_iff₀ hd).mpr
        nlinarith only [sq_nonneg (‖x‖ - d*‖y‖)]
      nlinarith only [hu]

theorem filteredBandPower_sub_bound {T r B d : ℝ} (hT : 1 < T) (hd : 0 < d)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    |filteredBandPower T r B (fun α => f α - g α) - filteredBandPower T r B f| ≤
      filteredBandPower T r B f / d + (1+d) * filteredBandPower T r B g := by
  let s := Ioo (-B) B
  let w := fun (h : ℝ → ℂ) (α : ℝ) => zeroSumFilter r α * ‖h α‖^2
  have hi {h : ℝ → ℂ} (hh : Continuous h) : IntegrableOn (w h) s :=
    ((flatFilter_continuous r).mul (hh.norm.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ha : (∫ α in s, |w (f-g) α - w f α|) ≤ (∫ α in s, w f α / d + (1+d) * w g α) := by
    apply integral_mono ((hi (hf.sub hg)).sub (hi hf)).abs
      (((hi hf).div_const d).add ((hi hg).const_mul _))
    intro α
    change |zeroSumFilter r α * ‖f α-g α‖^2 - zeroSumFilter r α * ‖f α‖^2| ≤
      w f α / d + (1+d) * w g α
    rw [← mul_sub, abs_mul, abs_of_nonneg (zeroSumFilter_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left (abs_sq_diff_le _ _ hd) (zeroSumFilter_nonneg _ _)).trans_eq
      (by dsimp only [w]; ring)
  have hb := (abs_integral_le_integral_abs (μ := volume.restrict s)
    (f := fun α => w (f-g) α - w f α)).trans ha
  rw [integral_sub (hi (hf.sub hg)) (hi hf),
    integral_add ((hi hf).div_const _) ((hi hg).const_mul _), integral_div,
    integral_const_mul] at hb
  unfold filteredBandPower
  rw [← sub_div, abs_div, abs_of_pos (flatBandMass_pos hT)]
  exact (div_le_div_of_nonneg_right hb (flatBandMass_pos hT).le).trans_eq
    (by dsimp only [w, s]; ring)

theorem filteredBandPower_bulk_bound (r : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T B : ℝ}, 1 < T → 0 ≤ B →
      filteredBandPower T r B (bandBulkFlatError T) ≤ K / Real.log T ^ 2 := by
  obtain ⟨C,hC,h⟩ := bandBulkFlat_error_integral
  refine ⟨8*r^2*C, by positivity, ?_⟩
  intro T B ht hb
  have hi := (continuous_bandBulkFlatError T).norm.pow 2
  have hh : (∫ α in (-B)..B, zeroSumFilter r α * ‖bandBulkFlatError T α‖^2) ≤
      (∫ α in (-B)..B, (8*r^2) * ‖bandBulkFlatError T α‖^2) :=
    intervalIntegral.integral_mono_on (neg_le_self hb)
      (((flatFilter_continuous r).mul hi).intervalIntegrable _ _)
      ((continuous_const.mul hi).intervalIntegrable _ _)
      (fun α _ => mul_le_mul_of_nonneg_right (flatFilter_le _ _) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hh
  unfold filteredBandPower
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (neg_le_self hb)]
  apply (div_le_div_of_nonneg_right hh (flatBandMass_pos ht).le).trans
  rw [mul_div_assoc, mul_div_assoc (8*r^2) C]
  exact mul_le_mul_of_nonneg_left (h ht hb) (by positivity)

theorem eventual_flatCenteredBand_le_log (r : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, flatCenteredBandEnergy T r B ≤ C*Real.log T := by
  obtain ⟨C,hC,h⟩ := eventual_zeroSumFilterBandEnergy_le_log r B hb
  refine ⟨2*C+2*(4*r^2+1), by positivity, ?_⟩
  filter_upwards [h, (flatBandEnergy_tendsto r (zero_lt_one.trans_le hb)).eventually_lt_const
    (lt_add_one (4*r^2)), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℝ)] with T ht he hl hT
  have hdiff := (abs_le.mp (filteredBandPower_sub_bound (r := r) (B := B) hT zero_lt_one
    (flatProjected_continuous T) (continuous_flatBandAmplitude T))).2
  have hf : filteredBandPower T r B (fun α => ordinateSum T (α * Real.log T)) =
      zeroSumFilterBandEnergy T r B := by
    unfold filteredBandPower zeroSumFilterBandEnergy
    change _ = (∫ α in {x : ℝ | B ≤ |x|}ᶜ, zeroSumFilter r α * projectedZeroPower T α) /
      flatBandMass T
    rw [show {x : ℝ | B ≤ |x|}ᶜ = Ioo (-B) B by ext x; simp [abs_lt]]
    simp only [projectedZeroPower, bandContour_amplitude_eq_ordinateSum]
  rw [hf, div_one] at hdiff
  change flatCenteredBandEnergy T r B - zeroSumFilterBandEnergy T r B ≤
    zeroSumFilterBandEnergy T r B + (1+1)*flatBandEnergy T r B at hdiff
  nlinarith only [hdiff, ht, he, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*r^2+1)]

theorem horizontalBandEnergy_sub_centered_bound (r : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      |horizontalBandEnergy T r B - flatCenteredBandEnergy T r B| ≤ C / Real.sqrt (Real.log T) := by
  obtain ⟨C,hC,h⟩ := eventual_flatCenteredBand_le_log r hb
  obtain ⟨K,hK,hk⟩ := filteredBandPower_bulk_bound r
  refine ⟨C+2*K, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hcen hT hlog
  let L := Real.log T
  let s := Real.sqrt L
  have hL : 0 < L := Real.log_pos hT
  have hs : 0 < s := Real.sqrt_pos.mpr hL
  have hs' : s^2 = L := Real.sq_sqrt hL.le
  have hs₁ : 1 ≤ s := by nlinarith only [hs',hs,hlog]
  have hd : 1 ≤ L*s := one_le_mul_of_one_le_of_one_le hlog hs₁
  have hmix := filteredBandPower_sub_bound (r := r) (B := B) hT (mul_pos hL hs)
    (continuous_flatCenteredAmplitude T) (continuous_bandBulkFlatError T)
  rw [← horizontalBandAmplitude_eq hT] at hmix
  change |horizontalBandEnergy T r B - flatCenteredBandEnergy T r B| ≤
      flatCenteredBandEnergy T r B / (L*s) +
      (1+L*s)*filteredBandPower T r B (bandBulkFlatError T) at hmix
  calc
    _ ≤ _ := hmix
    _ ≤ (C*L)/(L*s) + (1+L*s)*(K/L^2) :=
      add_le_add (div_le_div_of_nonneg_right hcen (mul_nonneg hL.le hs.le))
        (mul_le_mul_of_nonneg_left (hk hT (zero_le_one.trans hb)) (by positivity))
    _ ≤ (C*L)/(L*s) + (2*L*s)*(K/L^2) :=
      by
        have hm : 1 + L*s ≤ 2*L*s := by linarith only [hd]
        linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ K/L^2 by positivity)]
    _ = (C+2*K)/s := by field_simp [hL.ne',hs.ne']; rw [← hs']; ring

theorem horizontalBandEnergy_sub_centered_tendsto (r : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    Tendsto (fun T : ℝ => horizontalBandEnergy T r B - flatCenteredBandEnergy T r B)
      atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := horizontalBandEnergy_sub_centered_bound r hb
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs, Function.comp_apply] using h)
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_div_atTop C)

end RiemannResearch.Analysis.MontgomeryPrimeTrace
