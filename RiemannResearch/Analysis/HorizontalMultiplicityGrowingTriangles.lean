import RiemannResearch.Analysis.PositiveGapFourierTruncation
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.OrdinateCollisionCertificate
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# Growing triangle widths under horizontal multiplicity

The exact diagonal-centering error is the width times the ordered tie excess
in density-main-term units. HMH supplies convergence of that density, but no
specified rate. An explicit adaptive width tends to infinity slowly enough
that both the diagonal and the whole-line Ingham-strip centering errors vanish.
The divergence of the chosen width is conditional on HMH.

Source for the HMH terminology and collision count: Goldston–Lee–Schettler–
Suriajaya, arXiv:2503.15449, §7. The width choice is an elementary consequence
of the exact identities in PositiveGapFourierTruncation, developed for the
user-requested signed radial count and whole-line triangle continuation.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PositiveGapFourierTruncation

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open PrimeCountingWindow MontgomeryPositiveGap Asymptotics

/-- Ordered distinct-label ties in density-main-term units. -/
def triangleTieDensity (T : ℝ) : ℝ :=
  (occurrenceExcess (copyOrdinate T) : ℝ) /
    (T * Real.log T / (2 * Real.pi))

/-- An adaptive width; its rate is allowed to depend on the actual tie excess. -/
def hmhGrowingWidth (T : ℝ) : ℝ :=
  (Real.sqrt (triangleTieDensity T + (Real.log T)⁻¹))⁻¹

theorem triangleTieDensity_nonneg {T : ℝ} (hT : 1 < T) :
    0 ≤ triangleTieDensity T := by
  unfold triangleTieDensity
  exact div_nonneg (Nat.cast_nonneg _)
    (div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le)
      (by positivity))

theorem hmhGrowingWidth_nonneg (T : ℝ) : 0 ≤ hmhGrowingWidth T := by
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem triangleTieDensity_tendsto_of_horizontalMultiplicity
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    Tendsto triangleTieDensity atTop (𝓝 0) := by
  have h := (horizontalMultiplicity_iff_excess_ratio.mp hm).mul
    tendsto_count_div_mainTerm
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_count_pos] with T hN
  change ((occurrenceExcess (copyOrdinate T) : ℝ) / (Ncount 0 T : ℝ)) *
      ((Ncount 0 T : ℝ) / (T * Real.log T / (2 * Real.pi))) =
    (occurrenceExcess (copyOrdinate T) : ℝ) /
      (T * Real.log T / (2 * Real.pi))
  rw [← mul_div_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne']

/-- The adaptive width diverges, is sublogarithmic, and absorbs the full tie
excess. The two products are both bounded by the same vanishing square root. -/
theorem hmhGrowingWidth_rates
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    Tendsto hmhGrowingWidth atTop atTop ∧
      Tendsto (fun T : ℝ => hmhGrowingWidth T / Real.log T) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ => hmhGrowingWidth T * triangleTieDensity T)
        atTop (𝓝 0) := by
  let s : ℝ → ℝ := fun T => triangleTieDensity T + (Real.log T)⁻¹
  have he0 := triangleTieDensity_tendsto_of_horizontalMultiplicity hm
  have hb0 : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hs0 : Tendsto s atTop (𝓝 0) := by
    simpa only [s, add_zero] using he0.add hb0
  have hsqrt0 : Tendsto (fun T => Real.sqrt (s T)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs0
  have hdata : ∀ᶠ T : ℝ in atTop,
      0 ≤ triangleTieDensity T ∧ 0 < (Real.log T)⁻¹ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact ⟨triangleTieDensity_nonneg hT, inv_pos.mpr (Real.log_pos hT)⟩
  have hsqrtPos : ∀ᶠ T : ℝ in atTop, 0 < Real.sqrt (s T) := by
    filter_upwards [hdata] with T h
    exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos h.1 h.2)
  have htop : Tendsto hmhGrowingWidth atTop atTop := by
    have hwithin : Tendsto (fun T => Real.sqrt (s T)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsqrt0, hsqrtPos⟩
    change Tendsto (fun T : ℝ => (Real.sqrt (s T))⁻¹) atTop atTop
    exact tendsto_inv_nhdsGT_zero.comp hwithin
  have hbounds : ∀ᶠ T : ℝ in atTop,
      hmhGrowingWidth T * triangleTieDensity T ≤ Real.sqrt (s T) ∧
      hmhGrowingWidth T * (Real.log T)⁻¹ ≤ Real.sqrt (s T) := by
    filter_upwards [hdata] with T h
    have hs : 0 < s T := add_pos_of_nonneg_of_pos h.1 h.2
    have hr : 0 < Real.sqrt (s T) := Real.sqrt_pos.mpr hs
    have hsum : hmhGrowingWidth T * s T = Real.sqrt (s T) := by
      change (Real.sqrt (s T))⁻¹ * s T = Real.sqrt (s T)
      calc
        _ = (Real.sqrt (s T))⁻¹ *
            (Real.sqrt (s T) * Real.sqrt (s T)) := by
          rw [Real.mul_self_sqrt hs.le]
        _ = Real.sqrt (s T) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    constructor
    · exact (mul_le_mul_of_nonneg_left
        (show triangleTieDensity T ≤ s T by dsimp [s]; linarith only [h.2])
        (hmhGrowingWidth_nonneg T)).trans_eq hsum
    · exact (mul_le_mul_of_nonneg_left
        (show (Real.log T)⁻¹ ≤ s T by dsimp [s]; linarith only [h.1])
        (hmhGrowingWidth_nonneg T)).trans_eq hsum
  have heprod : Tendsto (fun T => hmhGrowingWidth T * triangleTieDensity T)
      atTop (𝓝 0) :=
    squeeze_zero'
      (hdata.mono fun T h => mul_nonneg (hmhGrowingWidth_nonneg T) h.1)
      (hbounds.mono fun T h => h.1) hsqrt0
  have hbprod : Tendsto (fun T => hmhGrowingWidth T * (Real.log T)⁻¹)
      atTop (𝓝 0) :=
    squeeze_zero'
      (hdata.mono fun T h => mul_nonneg (hmhGrowingWidth_nonneg T) h.2.le)
      (hbounds.mono fun T h => h.2) hsqrt0
  refine ⟨htop, ?_, heprod⟩
  simpa only [div_eq_mul_inv] using hbprod

/-- A width-rate hypothesis is exactly what the diagonal-center identity
requires for uniformity over the entire moving interval of widths. -/
theorem diagonalCenter_uniform_of_width_rate {Q : ℝ → ℝ}
    (hsmall : Tendsto (fun T : ℝ => Q T * triangleTieDensity T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ Icc (0 : ℝ) (Q T),
      |centeredTriangle T q ((Ncount 0 T : ℝ) /
          (T * Real.log T / (2 * Real.pi))) -
        2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| < ε := by
  have hs := hsmall.eventually (gt_mem_nhds hε)
  filter_upwards [hs, eventually_gt_atTop (1 : ℝ)] with T hs hT
  intro q hq
  have he := triangleTieDensity_nonneg hT
  have hid : centeredTriangle T q ((Ncount 0 T : ℝ) /
          (T * Real.log T / (2 * Real.pi))) -
        2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u) =
      q * triangleTieDensity T := by
    rw [diagonalCenteredTriangle_exact hT hq.1]
    unfold triangleTieDensity
    ring
  rw [hid, abs_of_nonneg (mul_nonneg hq.1 he)]
  exact (mul_le_mul_of_nonneg_right hq.2 he).trans_lt hs

/-- The whole-line Ingham bound is uniform over any moving interval whose
largest width is sublogarithmic. -/
theorem stripCenter_uniform_of_width_rate {Q : ℝ → ℝ}
    (hslow : Tendsto (fun T : ℝ => Q T / Real.log T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ Icc (0 : ℝ) (Q T),
      |centeredTriangle T q (stripCenter T (3 * Real.log (Real.log T))) -
        2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| < ε := by
  obtain ⟨K, hK, hbound⟩ := wholeLine_triangle_ingham_slack
  have hs := (hslow.const_mul K).eventually
    (gt_mem_nhds (show K * (0 : ℝ) < ε by simpa using hε))
  filter_upwards [hs, hbound, eventually_gt_atTop (1 : ℝ)] with T hs hb hT
  intro q hq
  have hle : K * q / Real.log T ≤ K * Q T / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq.2 hK)
      (Real.log_pos hT).le
  have htarget : K * Q T / Real.log T < ε := by
    simpa only [mul_div_assoc] using hs
  exact ((hb q hq.1).trans hle).trans_lt htarget

/-- HMH gives a concrete growing family on which both centerings have the
same strict-positive-gap triangle, uniformly over every retained width. -/
theorem hmhGrowingWidth_uniform_centering
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ Icc (0 : ℝ) (hmhGrowingWidth T),
      |centeredTriangle T q ((Ncount 0 T : ℝ) /
          (T * Real.log T / (2 * Real.pi))) -
        2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| < ε ∧
      |centeredTriangle T q (stripCenter T (3 * Real.log (Real.log T))) -
        2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| < ε := by
  obtain ⟨_, hslow, htie⟩ := hmhGrowingWidth_rates hm
  filter_upwards [diagonalCenter_uniform_of_width_rate htie hε,
    stripCenter_uniform_of_width_rate hslow hε] with T hd hs
  intro q hq
  exact ⟨hd q hq, hs q hq⟩

theorem exists_growingWidth_uniform_centering
    (hm : (fun T : ℝ => ∑ τ ∈ actualOrdinateSupport T,
      (actualOrdinateMultiplicity T τ : ℝ)^2)
        ~[atTop] (fun T => (Ncount 0 T : ℝ))) :
    ∃ Q : ℝ → ℝ, (∀ T, 0 ≤ Q T) ∧ Tendsto Q atTop atTop ∧
      Tendsto (fun T : ℝ => Q T / Real.log T) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ q ∈ Icc (0 : ℝ) (Q T),
        |centeredTriangle T q ((Ncount 0 T : ℝ) /
            (T * Real.log T / (2 * Real.pi))) -
          2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| < ε ∧
        |centeredTriangle T q (stripCenter T (3 * Real.log (Real.log T))) -
          2 * (∫ u in (0 : ℝ)..q, positiveGapMass T u)| < ε := by
  obtain ⟨htop, hslow, _⟩ := hmhGrowingWidth_rates hm
  exact ⟨hmhGrowingWidth, hmhGrowingWidth_nonneg, htop, hslow,
    fun _ hε => hmhGrowingWidth_uniform_centering hm hε⟩

#print axioms hmhGrowingWidth_rates
#print axioms hmhGrowingWidth_uniform_centering
#print axioms exists_growingWidth_uniform_centering

end RiemannResearch.Analysis.PositiveGapFourierTruncation
