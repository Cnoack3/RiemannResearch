/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.BandHorizontal
import RiemannResearch.Analysis.BandHorizontalPrefix

/-! # Removing the endpoints from the horizontal band energy

The signed horizontal Abel amplitude includes its two boundary values.
Their normalized filtered square is at most a constant times log T / T
on each fixed band. The full horizontal energy grows at most logarithmically.
The quadratic comparison therefore allows removal of both endpoints with
a vanishing error even after taking the square. The remaining energy is
an ordinary Fourier integral of the horizontal argument. The squared
frequency from the derivative cancels the denominator of the filter.
The resulting sine polynomial is explicit on the entire band.

The logarithmic bound for the prefix follows from the project's Backlund
estimate and the signed contour identity. The energy comparison uses
`BandHorizontal` and the exact Abel formula of `BandHorizontalPrefix`.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate MontgomeryPositiveGap PositiveGapFourierTruncation
  MarkedFourierTail TentFourierInversion ZeroOrdinate

/-- The two endpoint terms of the Abel form. -/
def horizontalBoundaryAmplitude (T α : ℝ) : ℂ :=
  (bandHorizontalPrefix T : ℂ) * phase (α * Real.log T) T -
    (bandHorizontalPrefix 1 : ℂ) * phase (α * Real.log T) 1

/-- The derivative term of the Abel form, with its sign. -/
def horizontalTransformAmplitude (T α : ℝ) : ℂ :=
  -(bandPrefixTransform T α * (((α*Real.log T : ℝ):ℂ)*Complex.I))

def horizontalTransformEnergy (T r B : ℝ) : ℝ :=
  filteredBandPower T r B (horizontalTransformAmplitude T)

theorem horizontalTransformAmplitude_eq {T : ℝ} (hT : 1 ≤ T) :
    horizontalTransformAmplitude T =
      fun α => horizontalBandAmplitude T α - horizontalBoundaryAmplitude T α := by
  funext α
  rw [horizontalBandAmplitude, bandPrefix_abel_eq hT]
  unfold horizontalTransformAmplitude horizontalBoundaryAmplitude
  ring

theorem continuous_horizontalBoundaryAmplitude (T : ℝ) :
    Continuous (horizontalBoundaryAmplitude T) := by
  unfold horizontalBoundaryAmplitude phase
  fun_prop

private theorem boundary_norm {T A : ℝ} (hT : 1 ≤ T)
    (hb : ∀ t ∈ Icc (1:ℝ) T, |bandHorizontalPrefix t| ≤ A) (α : ℝ) :
    ‖horizontalBoundaryAmplitude T α‖ ≤ 2*A := by
  have hp (t : ℝ) :
      ‖(bandHorizontalPrefix t:ℂ)*phase (α*Real.log T) t‖ = |bandHorizontalPrefix t| := by
    rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  unfold horizontalBoundaryAmplitude
  calc
    _ ≤ ‖(bandHorizontalPrefix T:ℂ)*phase (α*Real.log T) T‖ +
        ‖(bandHorizontalPrefix 1:ℂ)*phase (α*Real.log T) 1‖ := norm_sub_le _ _
    _ ≤ 2*A := by rw [hp, hp, two_mul]; exact add_le_add (hb T ⟨hT,le_rfl⟩) (hb 1 ⟨le_rfl,hT⟩)

/-- Uniformity in frequency throughout each fixed band includes frequencies above one. -/
theorem horizontalBoundaryPower_bound (r : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      filteredBandPower T r B (horizontalBoundaryAmplitude T) ≤ C * Real.log T / T := by
  obtain ⟨K,hK,h⟩ := bandHorizontalPrefix_log_bound
  refine ⟨128*Real.pi*B*r^2*K^2, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with T hb hT
  have hL := Real.log_pos hT
  have hh : (∫ α in (-B)..B, zeroSumFilter r α * ‖horizontalBoundaryAmplitude T α‖^2) ≤
      (∫ _ in (-B)..B, 8*r^2*(2*(K*Real.log T))^2) :=
    intervalIntegral.integral_mono_on (neg_le_self hB)
      (((flatFilter_continuous r).mul
        ((continuous_horizontalBoundaryAmplitude T).norm.pow 2)).intervalIntegrable _ _)
      intervalIntegrable_const (fun α _ => mul_le_mul (flatFilter_le r α)
        (pow_le_pow_left₀ (norm_nonneg _) (boundary_norm hT.le hb α) 2)
        (sq_nonneg _) (by positivity))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  unfold filteredBandPower
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (neg_le_self hB)]
  calc
    _ ≤ (B-(-B)) * (8*r^2*(2*(K*Real.log T))^2) / flatBandMass T :=
      div_le_div_of_nonneg_right hh (flatBandMass_pos hT).le
    _ = _ := by
      unfold flatBandMass
      field_simp
      ring

theorem eventual_horizontalBandEnergy_le_log (r : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, horizontalBandEnergy T r B ≤ C * Real.log T := by
  obtain ⟨C,hC,h⟩ := eventual_flatCenteredBand_le_log r hb
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [h,
    (horizontalBandEnergy_sub_centered_tendsto r hb).eventually_lt_const zero_lt_one,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hcen hdiff hl
  linarith only [hcen, hdiff, hl]

/-- After normalization the cost of discarding the endpoints in the squared amplitude
is at most a constant times 1/log T. -/
theorem horizontalTransformEnergy_sub_horizontal_bound (r : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop,
      |horizontalTransformEnergy T r B - horizontalBandEnergy T r B| ≤ C / Real.log T := by
  obtain ⟨C,hC,h⟩ := eventual_horizontalBandEnergy_le_log r hb
  obtain ⟨K,hK,hk⟩ := horizontalBoundaryPower_bound r (zero_le_one.trans hb)
  have hsmall : Tendsto (fun T : ℝ => Real.log T ^ 4 / T) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 (by norm_num)
  refine ⟨C+2*K, by positivity, ?_⟩
  filter_upwards [h, hk, eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hsmall.eventually_lt_const zero_lt_one] with T hcen hbound hT hlog hpow
  let L := Real.log T
  have hL : 0 < L := Real.log_pos hT
  have h₁ : 1 ≤ L := hlog
  have hfour : L^4 ≤ T := (div_le_one (zero_lt_one.trans hT)).mp hpow.le
  have hboundary : filteredBandPower T r B (horizontalBoundaryAmplitude T) ≤ K/L^3 := by
    calc
      _ ≤ K*L/T := hbound
      _ ≤ K*L/(L^4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hfour
      _ = K/L^3 := by field_simp
  have hhor : Continuous (horizontalBandAmplitude T) :=
    (continuous_horizontalAbelAmplitude hT.le).comp (continuous_id.mul continuous_const)
  have hm := filteredBandPower_sub_bound (r := r) (B := B) hT (sq_pos_of_pos hL)
    hhor (continuous_horizontalBoundaryAmplitude T)
  rw [← horizontalTransformAmplitude_eq hT.le] at hm
  change |horizontalTransformEnergy T r B - horizontalBandEnergy T r B| ≤
    horizontalBandEnergy T r B / L^2 +
      (1+L^2)*filteredBandPower T r B (horizontalBoundaryAmplitude T) at hm
  calc
    _ ≤ _ := hm
    _ ≤ C*L/L^2 + (1+L^2)*(K/L^3) :=
      add_le_add (div_le_div_of_nonneg_right hcen (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hboundary (by positivity))
    _ ≤ C*L/L^2 + (2*L^2)*(K/L^3) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by nlinarith only [h₁]) (by positivity))
    _ = (C+2*K)/L := by field_simp

theorem horizontalTransformEnergy_sub_horizontal_tendsto (r : ℝ) {B : ℝ} (hb : 1 ≤ B) :
    Tendsto (fun T : ℝ => horizontalTransformEnergy T r B - horizontalBandEnergy T r B)
      atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := horizontalTransformEnergy_sub_horizontal_bound r hb
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h)
    (Real.tendsto_log_atTop.const_div_atTop C)

/-- The resulting Fourier integral has an explicit, bounded, oscillatory multiplier. -/
theorem horizontalTransformEnergy_eq_sine {T : ℝ} (hT : 1 < T) (r B : ℝ) :
    horizontalTransformEnergy T r B = (8 * Real.log T / (Real.pi*T)) *
      ∫ α in Ioo (-B) B, Real.sin (Real.pi*r*α)^2*(1+Real.sin (Real.pi*r*α)^2) *
        ‖bandPrefixTransform T α‖^2 := by
  have hL := Real.log_pos hT
  have hm (α : ℝ) : zeroSumFilter r α * ‖horizontalTransformAmplitude T α‖^2 =
      (4 * Real.log T ^ 2 / Real.pi ^ 2) *
      (Real.sin (Real.pi*r*α)^2*(1+Real.sin (Real.pi*r*α)^2)*‖bandPrefixTransform T α‖^2) := by
    rw [horizontalTransformAmplitude, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, zeroSumFilter_eq]
    by_cases ha : α = 0
    · simp [ha]
    · rw [tentTransform, if_neg ha]
      field_simp [ha, Real.pi_ne_zero]
  unfold horizontalTransformEnergy filteredBandPower
  simp_rw [hm]
  rw [integral_const_mul, flatBandMass]
  field_simp
  ring

end RiemannResearch.Analysis.MontgomeryPrimeTrace
