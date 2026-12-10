/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GLSSZeroCounts
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.SignedPrimeContourGapTrace
import RiemannResearch.Analysis.MontgomerySignedGapPacking

/-!
# Secants of the actual argument variance

Compare the signed increments at the two endpoints of a positive width
interval with the change in the bare argument's second moment. The
complete horizontal atom occurs on both sides of the comparison.
Fujii's upper estimate (Goldston, Lee, Schettler and Suriajaya,
arXiv:2503.15449, Proposition 2) yields a height-independent logarithmic
upper bound for each fixed width. The analytic input is explicit.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap

private theorem signed_gap_drift_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q - positiveGapMass T q + q)
      atTop (𝓝 0) := by
  apply ((sampledArgument_sub_gap_first_correction hq).div_atTop Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact mul_div_cancel_left₀ _ (Real.log_pos hT).ne'

private theorem pure_width_nonneg {T : ℝ} (hT : 0 ≤ T) (q : ℝ) :
    0 ≤ pureArgumentWidthMoment T q := by
  apply div_nonneg _ hT
  exact intervalIntegral.integral_nonneg hT (fun _ _ => sq_nonneg _)

/-- At two fixed positive widths, the difference in actual argument
second moments bounds the two signed observations, with the entire
equal-ordinate atom retained. -/
theorem eventually_signed_variance_secant {u v ε : ℝ}
    (hu : 0 < u) (huv : u < v) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      let M := (pureArgumentWidthMoment T v - pureArgumentWidthMoment T u) / (2 * (v - u))
      let C := normalizedOrdinateCollision T
      sampledArgumentIncrement T u + C / 2 ≤ (v - u) / 2 + M + ε ∧
      -(v - u) / 2 + M - ε ≤ sampledArgumentIncrement T v + C / 2 := by
  let W := unfoldedWindowEnergy
  let V := pureArgumentWidthMoment
  let E (T q : ℝ) := W T q - q ^ 2 - V T q
  let M (T : ℝ) := (V T v - V T u) / (2 * (v - u))
  let err (T : ℝ) := (E T v - E T u) / (2 * (v - u))
  let drift (T r : ℝ) := sampledArgumentIncrement T r - positiveGapMass T r + r
  have he (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun T => E T r) atTop (𝓝 0) :=
    unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hr
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [sub_zero, zero_div] using
      ((he v (hu.trans huv).le).sub (he u hu.le)).div_const (2 * (v - u))
  have hsmall (r : ℝ) (hr : 0 < r) :
      Tendsto (fun T => err T + drift T r) atTop (𝓝 0) := by
    simpa only [zero_add] using herr.add (signed_gap_drift_zero hr)
  filter_upwards [eventually_gt_atTop (1 : ℝ), (hsmall u hu).eventually_lt_const hε,
    (hsmall v (hu.trans huv)).eventually_const_lt (neg_lt_zero.mpr hε)] with T hT h₁ h₂
  let sec := (W T v - W T u) / (v - u) / 2
  let C := normalizedOrdinateCollision T
  have hw := unfoldedWindowEnergy_secant_bounds hT hu.le huv
  change C + 2 * positiveGapMass T u ≤ (W T v - W T u) / (v-u) ∧
    (W T v - W T u) / (v-u) ≤ C + 2 * positiveGapMass T v at hw
  have hup : sampledArgumentIncrement T u + C / 2 ≤
      sec + (sampledArgumentIncrement T u - positiveGapMass T u) := by
    dsimp only [sec]
    linarith only [hw.1]
  have hlo : sec + (sampledArgumentIncrement T v - positiveGapMass T v) ≤
      sampledArgumentIncrement T v + C / 2 := by
    dsimp only [sec]
    linarith only [hw.2]
  have hrewrite (r : ℝ) : sec + (sampledArgumentIncrement T r - positiveGapMass T r) =
      (v + u) / 2 - r + M T + (err T + drift T r) := by
    dsimp only [sec, M, err, E, drift]
    field_simp [(sub_pos.mpr huv).ne']
    <;> ring
  rw [hrewrite] at hup hlo
  change err T + drift T u < ε at h₁
  change -ε < err T + drift T v at h₂
  change sampledArgumentIncrement T u + C / 2 ≤ (v-u)/2 + M T + ε ∧
    -(v-u)/2 + M T - ε ≤ sampledArgumentIncrement T v + C / 2
  constructor <;> linarith only [hup, hlo, h₁, h₂]

/-- With Fujii's upper estimate as input, every positive width has a
height-independent bound. The secant step d can be chosen for that width. -/
theorem signed_secant_upper_of_fujii (hf : FujiiArgumentIncrementUpper) :
    ∃ K : ℝ, 0 < K ∧ ∀ q d : ℝ, 0 < q → 0 < d → 1 ≤ q + d →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        sampledArgumentIncrement T q + normalizedOrdinateCollision T / 2 ≤
          d / 2 + K * Real.log (q + d + 2) / (2 * d) + ε := by
  obtain ⟨K, hK, hbound⟩ := hf
  refine ⟨K, hK, ?_⟩
  intro q d hq hd hqd ε hε
  filter_upwards [eventually_signed_variance_secant hq (show q < q + d by linarith) hε,
    hbound (q + d) hqd, eventually_gt_atTop (0 : ℝ)] with T hs hv hT
  have hw := hs.1
  rw [show q + d - q = d by ring] at hw
  have hnum : pureArgumentWidthMoment T (q + d) - pureArgumentWidthMoment T q ≤
      K * Real.log (q+d+2) := by linarith only [hv, pure_width_nonneg hT.le q]
  have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ 2 * d by positivity)
  linarith only [hw, hdiv]

/-- The unit secant step and the full diagonal lower bound give a
logarithmic upper estimate at every fixed positive width, with Fujii's
estimate as the only domain-specific premise. -/
theorem signed_bounds_at_every_width_of_fujii (hf : FujiiArgumentIncrementUpper) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℝ, 0 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop,
        -q + 2 * q / Real.log T < sampledArgumentIncrement T q ∧
        sampledArgumentIncrement T q ≤ K * Real.log (q + 3) / 2 + ε := by
  obtain ⟨K, hK, hupper⟩ := signed_secant_upper_of_fujii hf
  refine ⟨K, hK, ?_⟩
  intro q hq ε hε
  filter_upwards [hupper q 1 hq zero_lt_one (by linarith) (ε/2) (by positivity),
    tendsto_count_div_mainTerm.eventually_const_lt (show 1 - ε < 1 by linarith),
    signed_increment_first_order_lower hq, eventually_gt_atTop (1 : ℝ)] with T hs hN hsign hT
  have hcard : Ncount 0 T ≤ actualCollision T := by
    rw [actualCollision_eq_count_add_excess]
    omega
  have hlow : 1 - ε ≤ normalizedOrdinateCollision T := hN.le.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hcard)
      (div_nonneg (mul_nonneg (zero_lt_one.trans hT).le (Real.log_pos hT).le) (by positivity)))
  rw [show q + 1 + 2 = q + 3 by ring, mul_one] at hs
  constructor
  · linarith only [hsign, positiveGapMass_nonneg hT q]
  · linarith only [hs, hlow]

/-- The horizontal atom and the signed increment together have a two-sided
bound on any admissible centered width interval. The step d remains free. -/
theorem centered_signed_bound_of_fujii (hf : FujiiArgumentIncrementUpper) :
    ∃ K : ℝ, 0 < K ∧ ∀ q d : ℝ, 0 < d → 1 ≤ q - d →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
        |sampledArgumentIncrement T q + normalizedOrdinateCollision T / 2| ≤
          d / 2 + K * Real.log (q + d + 2) / (2 * d) + ε := by
  obtain ⟨K, hK, hbound⟩ := hf
  refine ⟨K, hK, ?_⟩
  intro q d hd hqd ε hε
  have hu : 0 < q - d := zero_lt_one.trans_le hqd
  have hq : 0 < q := by linarith
  have hlog : Real.log (q - d + 2) ≤ Real.log (q + d + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  filter_upwards [eventually_signed_variance_secant hu (show q - d < q by linarith) hε,
    eventually_signed_variance_secant hq (show q < q + d by linarith) hε,
    hbound (q - d) hqd, hbound (q + d) (by linarith), eventually_gt_atTop (0 : ℝ)]
    with T hleft hright hvl hvr hT
  have h₁ := hleft.2
  have h₂ := hright.1
  rw [show q - (q - d) = d by ring] at h₁
  rw [show q + d - q = d by ring] at h₂
  have h0 := pure_width_nonneg hT.le q
  have hLo : -(K * Real.log (q + d + 2)) ≤
      pureArgumentWidthMoment T q - pureArgumentWidthMoment T (q - d) := by
    linarith only [hvl, h0, mul_le_mul_of_nonneg_left hlog hK.le]
  have hHi : pureArgumentWidthMoment T (q + d) - pureArgumentWidthMoment T q ≤
      K * Real.log (q + d + 2) := by linarith only [hvr, h0]
  have hden : 0 ≤ 2 * d := by positivity
  have hb₁ := div_le_div_of_nonneg_right hLo hden
  have hb₂ := div_le_div_of_nonneg_right hHi hden
  rw [neg_div] at hb₁
  exact abs_le.mpr ⟨by linarith only [h₁, hb₁], by linarith only [h₂, hb₂]⟩

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.eventually_signed_variance_secant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_signed_variance_secant

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.signed_bounds_at_every_width_of_fujii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signed_bounds_at_every_width_of_fujii

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.centered_signed_bound_of_fujii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centered_signed_bound_of_fujii

end RiemannResearch.Analysis.MontgomeryPrimeTrace
