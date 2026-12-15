import RiemannResearch.Analysis.IntegerPowerTests
import RiemannResearch.Analysis.PositivePowerCriterion
import RiemannResearch.Analysis.HighBandPairCriterion
import RiemannResearch.Analysis.PositiveSpectralDilation
import RiemannResearch.Analysis.UnfoldedRawSpectrum
import RiemannResearch.Analysis.UnfoldedSpectralEnergy
import RiemannResearch.Analysis.UnfoldedSpectralTail
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.LogarithmicFejerPositiveMajorant
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import Mathlib.Tactic

/-! # An unconditional range of the integer power comparison

A finite band extending past one can use at most half of the full
model integral for c = 8 when its cutoff times the width is small.
The constant and height threshold are simultaneous in both parameters.
-/
noncomputable section
open Filter Set MeasureTheory
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open DyadicAnchoredSinePairs TentFourierIntegral TentFourierInversion MarkedFourierTail
open DyadicGapVarianceDuality (sineTriangle_bounds)

theorem rawPower_le_centered {T ξ : ℝ} (hd : 1 ≤ countD T) (hl : 0 ≤ lengthU T)
    (hx : 1 ≤ |ξ|) : rawPower T ξ ≤ 3 * (periodogram T ξ + 1) := by
  have hs := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_one] at hs
  have he : 2 / (1*Real.sqrt (countD T)) ≤ 2 := by
    rw [one_mul,div_le_iff₀ (zero_lt_one.trans_le hs)]
    linarith
  have hm := (abs_le.mp (power_change hd hl le_rfl hx)).2
  linarith only [hm,mul_le_mul_of_nonneg_right he (add_nonneg (periodogram_nonneg T ξ) zero_le_one)]

theorem bandPower_quadratic :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ r B : ℝ, 1 ≤ B →
      bandPower 8 T r B ≤ K*B*r^2 := by
  obtain ⟨K,hK,h⟩ := small_majorant
  refine ⟨192*K,by positivity,?_⟩
  filter_upwards [h,countD_atTop.eventually (eventually_ge_atTop 1),
    lengthU_atTop.eventually (eventually_ge_atTop 0)] with T ht hd hl
  intro r B hb
  have hp : 0 < B := zero_lt_one.trans_le hb
  let d := 1/(2*B)
  have hd' : 0 ≤ d := by unfold d; positivity
  have hu : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let M := 384*B^2*r^2
  have hM : 0 ≤ M := by unfold M; positivity
  have hi := (majorant_integrable T hd').const_mul M
  have hx (ξ X : ℝ) (hξ : |ξ| < B) (hx : X ≤ 3*(periodogram T ξ+1)) :
      positiveWeight 8 r ξ * X ≤ M * majorant T d ξ := by
    have he : d*B = 1/2 := by unfold d; field_simp
    have h1 := FractionalFejer.tentTransform_lower hd'
      ((mul_le_mul_of_nonneg_left hξ.le hd').trans_eq he)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg B)
    rw [show B^2 * d^2 = 1/4 by rw [← mul_pow,mul_comm B,he]; norm_num] at h2
    have h3 : positiveWeight 8 r ξ * 3 ≤ M * tentTransform d ξ := by
      unfold M
      linarith only [(positiveWeight_bounds (by norm_num : (4:ℝ) ≤ 8) r ξ).2,
        tentTransform_le_mass r ξ,mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]
    refine (mul_le_mul_of_nonneg_left hx (positiveWeight_bounds (by norm_num) r ξ).1).trans ?_
    rw [majorant,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (add_nonneg (periodogram_nonneg _ _) zero_le_one)
  have h1 : (∫ ξ in core 1, positiveWeight 8 r ξ * periodogram T ξ) ≤
      ∫ ξ in core 1, M * majorant T d ξ := by
    refine setIntegral_mono_of_nonneg (fun ξ _ => mul_nonneg
      (positiveWeight_bounds (by norm_num) r ξ).1 (periodogram_nonneg _ _)) ?_ hi.integrableOn
    intro ξ hξ
    exact hx ξ _ (lt_of_lt_of_le hξ hb) (by linarith [periodogram_nonneg T ξ])
  have h2 : (∫ ξ in band 1 B, positiveWeight 8 r ξ * rawPower T ξ) ≤
      ∫ ξ in band 1 B, M * majorant T d ξ := by
    exact setIntegral_mono_of_nonneg (fun ξ _ => mul_nonneg
      (positiveWeight_bounds (by norm_num) r ξ).1 (rawPower_nonneg _ _))
      (fun ξ hξ => hx ξ _ hξ.2 (rawPower_le_centered hd hl hξ.1)) hi.integrableOn
  refine (add_le_add h1 h2).trans ?_
  rw [← core_split hb hi]
  refine (setIntegral_le_integral hi (ae_of_all _ fun _ =>
    mul_nonneg hM (majorant_nonneg _ _ _))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (ht d hd' hu) hM).trans ?_
  unfold M d
  exact le_of_eq (by field_simp; ring)

theorem sinePower_eight_lower {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1 / 2) :
    2*r ≤ sinePower 8 r := by
  unfold sinePower
  linarith only [(sineTriangle_bounds hr).1,sine_le_square (by positivity : 0 ≤ 2*r),
    mul_le_mul_of_nonneg_left hu hr]

theorem small_width_half :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∀ r B : ℝ, 0 ≤ r → 1 ≤ B → B*r ≤ δ →
      bandPower 8 T r B ≤ sinePower 8 r / 2 := by
  obtain ⟨K,hK,h⟩ := bandPower_quadratic
  refine ⟨min (1/2) (1/K),by positivity,?_⟩
  filter_upwards [h] with T ht
  intro r B hr hb hbr
  obtain ⟨h1,h2⟩ := le_min_iff.mp hbr
  have hu : r ≤ 1/2 := by linarith only [h1,mul_le_mul_of_nonneg_right hb hr]
  have hk := (le_div_iff₀ hK).mp h2
  linarith only [ht r B hb,sinePower_eight_lower hr hu,mul_le_mul_of_nonneg_right hk hr]

end RiemannResearch.Analysis.ExactDyadicUnfolding
