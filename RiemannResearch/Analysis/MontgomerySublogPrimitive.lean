import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.MontgomeryMesoscopicGapCount
import RiemannResearch.Analysis.MontgomeryMacroscopicGapSecondTerm
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.DyadicZeroWassersteinLaws
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ActualZeroWindowVariance
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# The strict positive-gap primitive at sublogarithmic radii

Source: user-provided *The modular map and zeta-zero discrepancy*,
equation (15), for the normalization and positive-gap triangle.
See also Goldston, Lee, Schettler and Suriajaya, §6,
https://arxiv.org/abs/2503.15449. Only the finite triangle identity,
the count asymptotic with its second term, and positivity of the
actual variance are used in the one-sided transfer.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPositiveGap
open ActualZeroOrdinate ActualZeroWindowVariance ActualZeroCollisionCertificate
open MontgomeryPrimeTrace DyadicZeroWasserstein

/-- The integral of the strict positive-gap count in units of N(T).
The underlying positiveGapMass is in units of T log(T)/(2π). -/
def strictGapPrimitive (T r : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..r, positiveGapMass T u) / copyIntensity T

/-- The radius requested in the question, in units of the mean spacing. -/
def cubeRootRadius (T : ℝ) : ℝ := unfoldingScale T ^ (1 / 3 : ℝ)

theorem cubeRootRadius_rates :
    Tendsto cubeRootRadius atTop atTop ∧
    Tendsto (fun T => cubeRootRadius T / unfoldingScale T) atTop (𝓝 0) := by
  have hL : Tendsto unfoldingScale atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (b * (2 * Real.pi))] with T h
    exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr h
  refine ⟨(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hL, ?_⟩
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hL
  apply (h.const_div_atTop 1).congr'
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ))] with T ht
  change 1 / unfoldingScale T ^ (2 / 3 : ℝ) = unfoldingScale T ^ (1 / 3 : ℝ) / unfoldingScale T
  rw [div_eq_div_iff (by positivity) ht.ne', one_mul, ← Real.rpow_add ht]
  norm_num

theorem gap_intensity_pos {T : ℝ} (ht : 1 < T) (hn : 0 < Ncount 0 T) :
    0 < copyIntensity T :=
  div_pos (by exact_mod_cast hn) (unfoldedLength_pos ht)

/-- Exact remainder with all ties, the signed intensity correction and the
nonnegative centered second moment. The physical width must fit below
the first ordinate, which holds eventually in the application. -/
theorem strictGapPrimitive_identity {T r : ℝ} (ht : 1 < T)
    (hn : 0 < Ncount 0 T) (hr : 0 ≤ r)
    (hw : ∀ i : Copies T, r / unfoldingScale T ≤ i.1.1.im) :
    2 * strictGapPrimitive T r = r ^ 2 +
      r * (r * (copyIntensity T - 1) - normalizedOrdinateCollision T / copyIntensity T) +
      unfoldedWindowVariance T r / copyIntensity T := by
  have hp := zero_lt_one.trans ht
  have hl : 0 < unfoldingScale T := div_pos (Real.log_pos ht) (by positivity)
  have hd := gap_intensity_pos ht hn
  have hmean : (Ncount 0 T : ℝ) * (r / unfoldingScale T) =
      T * unfoldedWindowMean T r := by
    unfold unfoldedWindowMean unfoldingScale
    field_simp [hp.ne']
  have hmu : unfoldedWindowMean T r = copyIntensity T * r := by
    unfold unfoldedWindowMean copyIntensity unfoldedLength
    rw [show T * Real.log T / (2 * Real.pi) = T * (Real.log T / (2 * Real.pi)) by ring]
    ring
  have hv := actual_triangle_eq_mean_sq_add_variance T _ _ hp (div_nonneg hr hl.le) hw hmean
  change unfoldedWindowEnergy T r = unfoldedWindowMean T r ^ 2 + unfoldedWindowVariance T r at hv
  rw [hmu, unfoldedWindowEnergy, physicalTriangle_eq_collision_add_positive_gaps ht hr] at hv
  change r * normalizedOrdinateCollision T + 2 * (∫ u in (0 : ℝ)..r, positiveGapMass T u) =
    (copyIntensity T * r) ^ 2 + unfoldedWindowVariance T r at hv
  rw [strictGapPrimitive, ← mul_div_assoc,
    show 2 * (∫ u in (0 : ℝ)..r, positiveGapMass T u) =
      (copyIntensity T * r) ^ 2 + unfoldedWindowVariance T r - r * normalizedOrdinateCollision T
      by linarith only [hv]]
  field_simp [hd.ne']
  <;> ring

/-- Qualitative N(T) ~ Tℓ alone would not justify this at moving widths. -/
theorem sublog_intensity_drift {r : ℝ → ℝ}
    (hs : Tendsto (fun T => r T / unfoldingScale T) atTop (𝓝 0)) :
    Tendsto (fun T => r T * (copyIntensity T - 1)) atTop (𝓝 0) := by
  have h := (hs.mul (log_mul_count_ratio_sub_one actual_cumulativeRvM)).div_const (2 * Real.pi)
  rw [zero_mul, zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht
  have hl := Real.log_pos ht
  change r T / (Real.log T / (2 * Real.pi)) *
      (Real.log T * (copyIntensity T - 1)) / (2 * Real.pi) = _
  field_simp
  <;> ring

/-- General one-sided transfer. The radius may be any eventually positive
function of height with r/ℓ tending to zero. -/
theorem sublog_primitive_lower {r : ℝ → ℝ} {b c : ℝ} (hbc : b < c)
    (hr : ∀ᶠ T in atTop, 0 < r T)
    (hs : Tendsto (fun T => r T / unfoldingScale T) atTop (𝓝 0))
    (hb : ∀ᶠ T in atTop, normalizedOrdinateCollision T < b) :
    ∀ᶠ T : ℝ in atTop, ((r T) ^ 2 - c * r T) / 2 < strictGapPrimitive T (r T) := by
  have hi : Tendsto copyIntensity atTop (𝓝 1) := tendsto_count_div_mainTerm
  have hlim := ((sublog_intensity_drift hs).add_const c).mul hi
  rw [zero_add, mul_one] at hlim
  obtain ⟨d, hd, hf⟩ := exists_ordinate_floor
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos, hr, hb,
    hs.eventually_le_const hd, hlim.eventually_const_lt hbc] with T ht hn hp hu hw hv
  have hi' := gap_intensity_pos ht hn
  have h1 : normalizedOrdinateCollision T / copyIntensity T <
      r T * (copyIntensity T - 1) + c := (div_lt_iff₀ hi').mpr (hu.trans hv)
  have h2 : 0 ≤ unfoldedWindowVariance T (r T) / copyIntensity T :=
    div_nonneg (div_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (zero_lt_one.trans ht).le) hi'.le
  have hx := strictGapPrimitive_identity ht hn hp.le fun i => hw.trans (hf T i)
  linarith only [hx, h2, mul_lt_mul_of_pos_left h1 hp]

end RiemannResearch.Analysis.MontgomeryPositiveGap
