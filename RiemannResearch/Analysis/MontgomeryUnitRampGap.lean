import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.MontgomeryIntervalIdentity
import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy
import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import RiemannResearch.Analysis.SignedPrimeContourGapTrace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite spectral corrections to the unit ramp for positive zeta gaps

The unit-ramp model has regular form factor `min |h| 1`. Its positive-gap
mass is `sineGapMass`. The integral of an even Fourier mode over a forward
gap window of width `q` is `q * sinc (2πqh)`. Finite positive measures
describe a candidate excess and deficit relative to the ramp, including
atoms. If the actual spectrum agrees with the model on the closed unit band,
the positive and negative parts of its spectral correction give that band
zero mass. The representation for the actual counts is an arithmetic hypothesis.

Positivity of strict gap counts at fixed positive rational widths, followed by
the limit in width at zero, bounds the entire deficit mass by the excess mass.
The proof uses the ordinary strict occurrence count. For the distinction
between the complex-zero unit band and the ordinate form factor, see Baluyot,
Goldston, Suriajaya and Turnage-Butterbaugh, arXiv:2501.14545, §3.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap ActualZeroOrdinate ActualZeroDiscrepancy

/-- Integration over the full frequency ramp gives the sine hole at each
physical width. The zero frequency uses the continuous value of sinc. -/
theorem sineHole_eq_unit_ramp {q : ℝ} (hq : 0 ≤ q) :
    (∫ x in (0 : ℝ)..q, Real.sinc (Real.pi * x) ^ 2) =
      q * ∫ h in (-1 : ℝ)..1, (1 - |h|) * Real.sinc (2 * Real.pi * q * h) := by
  let F (x h : ℝ) := (1 - |h|) * Real.cos (2 * Real.pi * x * h)
  have hc : Continuous (Function.uncurry F) := by
    dsimp [Function.uncurry, F]
    fun_prop
  have htri (x : ℝ) :
      (∫ h in (-1 : ℝ)..1, F x h) = Real.sinc (Real.pi * x) ^ 2 := by
    have ht := OrdinateCollisionCertificate.triangular_cos_transform zero_lt_one (2 * Real.pi * x)
    simpa [F, OrdinateCollisionCertificate.sincSquared,
      show 2 * Real.pi * x / 2 = Real.pi * x by ring] using ht
  have hswap : (∫ x in (0 : ℝ)..q, ∫ h in (-1 : ℝ)..1, F x h) =
      ∫ h in (-1 : ℝ)..1, ∫ x in (0 : ℝ)..q, F x h := by
    simp only [intervalIntegral.integral_of_le hq,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    apply integral_integral_swap
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hmode (h : ℝ) : (∫ x in (0 : ℝ)..q, Real.cos (2 * Real.pi * x * h)) =
      q * Real.sinc (2 * Real.pi * q * h) := by
    have he (x : ℝ) : 2 * Real.pi * x * h = x * (2 * Real.pi * h) := by ring
    simp_rw [he]
    rw [MontgomeryFormFactor.integral_cosineWindow]
    by_cases hh : 2 * Real.pi * h = 0
    · simp [MontgomeryFormFactor.cosineWindow, hh]
    by_cases hz : q = 0
    · simp [MontgomeryFormFactor.cosineWindow, hz, hh]
    rw [MontgomeryFormFactor.cosineWindow, if_neg hh, Real.sinc_of_ne_zero (mul_ne_zero hz hh)]
    simp only [zero_mul, Real.sin_zero, sub_zero]
    field_simp [hz, hh]
  calc
    _ = ∫ x in (0 : ℝ)..q, ∫ h in (-1 : ℝ)..1, F x h :=
      intervalIntegral.integral_congr fun x _ => (htri x).symm
    _ = ∫ h in (-1 : ℝ)..1, ∫ x in (0 : ℝ)..q, F x h := hswap
    _ = ∫ h in (-1 : ℝ)..1, q * ((1 - |h|) * Real.sinc (2 * Real.pi * q * h)) := by
      apply intervalIntegral.integral_congr
      intro h _
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul, hmode]
      ring
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- Unconditional lower bound for the actual signed comparison. Strict pair
positivity controls a possible negative error to cubic order in the width.
The smooth count supplies the first logarithmic correction at fixed width. -/
theorem eventually_sampledArgument_sineHole_cubic_lower {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, -(Real.pi ^ 2 / 9) * q ^ 3 +
      (2 * (1 + Real.log (2 * Real.pi)) * q - ε) / Real.log T <
        sampledArgumentIncrement T q + (∫ x in (0 : ℝ)..q, Real.sinc (Real.pi * x) ^ 2) := by
  have h := (sampledArgument_sub_gap_first_correction hq).eventually_const_lt
    (sub_lt_self (2 * (1 + Real.log (2 * Real.pi)) * q) hε)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T ht hT
  have h' : (2 * (1 + Real.log (2 * Real.pi)) * q - ε) / Real.log T <
      sampledArgumentIncrement T q - positiveGapMass T q + q :=
    (div_lt_iff₀ (Real.log_pos hT)).mpr (by
      simpa only [mul_comm (Real.log T)
        (sampledArgumentIncrement T q - positiveGapMass T q + q)] using ht)
  rw [primeSineHoleMass_eq]
  linarith only [h', positiveGapMass_nonneg hT q, ActualZeroOrdinate.sineGapMass_le_cubic hq.le]

/-- One height threshold works for every positive width in a bounded
interval, even when the width tends to zero with the height. -/
theorem eventually_sampledArgument_sineHole_uniform_lower {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ q ∈ Ioc (0 : ℝ) R,
      -(Real.pi ^ 2 / 9) * q ^ 3 - ε * q ≤
        sampledArgumentIncrement T q + (∫ x in (0 : ℝ)..q, Real.sinc (Real.pi * x) ^ 2) := by
  filter_upwards [eventually_sampledSmooth_relative_uniform hR hε, eventually_gt_atTop (1 : ℝ)]
    with T hsm hT
  intro q hq
  have hs := (abs_le.mp (hsm q hq)).2
  have hupper : sampledHeightIncrement smoothCount T q ≤ (ε + 1) * q :=
    (div_le_iff₀ hq.1).mp (by linarith only [hs])
  rw [sampledArgumentIncrement_eq_gap_sub_smooth hT hq.1, primeSineHoleMass_eq]
  linarith only [hupper, positiveGapMass_nonneg hT q,
    ActualZeroOrdinate.sineGapMass_le_cubic hq.1.le]

/-- Mean cosine transform across the physical window, including the zero mode. -/
def spectralWindowMean (μ : Measure ℝ) (q : ℝ) : ℝ :=
  ∫ h : ℝ, Real.sinc (2 * Real.pi * q * h) ∂μ

theorem continuous_spectralWindowMean (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (spectralWindowMean μ) := by
  unfold spectralWindowMean
  refine continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ)) (fun q => ?_)
    (fun q => ?_) (integrable_const 1) ?_
  · exact (show Continuous (fun h : ℝ => Real.sinc (2 * Real.pi * q * h)) by
      fun_prop).aestronglyMeasurable
  · filter_upwards with h
    simpa only [Real.norm_eq_abs] using (Real.abs_sinc_le_one (2 * Real.pi * q * h))
  · exact Eventually.of_forall (fun h => by fun_prop)

@[simp] theorem spectralWindowMean_zero_width (μ : Measure ℝ) [IsFiniteMeasure μ] :
    spectralWindowMean μ 0 = μ.real univ := by
  simp [spectralWindowMean]

theorem abs_spectralWindowMean_le (μ : Measure ℝ) [IsFiniteMeasure μ] (q : ℝ) :
    |spectralWindowMean μ q| ≤ μ.real univ := by
  unfold spectralWindowMean
  have hb : ∀ᵐ h ∂μ, ‖Real.sinc (2 * Real.pi * q * h)‖ ≤ (1 : ℝ) := by
    filter_upwards with h
    simpa only [Real.norm_eq_abs] using (Real.abs_sinc_le_one (2 * Real.pi * q * h))
  simpa only [Real.norm_eq_abs, one_mul, mul_one] using
    (norm_integral_le_of_norm_le_const hb)

/-- A signed finite spectral correction for every fixed rational window of the
actual strict pair count. Both signs and any spectral atoms are retained. -/
def RepresentsGapCorrection (excess deficit : Measure ℝ) : Prop :=
  ∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ => positiveGapMass T q) atTop
    (𝓝 (sineGapMass q + (q : ℝ) *
      (spectralWindowMean excess q - spectralWindowMean deficit q)))

/-- The strict pair mass is nonnegative. Its sine-model contribution divided
by the width vanishes at zero, so even a singular finite deficit has to be
balanced by at least its mass in spectral excess. -/
theorem spectralDeficit_mass_le_excess {excess deficit : Measure ℝ}
    [IsFiniteMeasure excess] [IsFiniteMeasure deficit]
    (hrep : RepresentsGapCorrection excess deficit) :
    deficit.real univ ≤ excess.real univ := by
  have hw (q : ℚ) (hq : 0 < q) :
      spectralWindowMean deficit q - spectralWindowMean excess q ≤
        (Real.pi ^ 2 / 9) * (q : ℝ) ^ 2 := by
    have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
    have hn := ge_of_tendsto (hrep q hq) (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      exact positiveGapMass_nonneg hT q)
    have hu := ActualZeroOrdinate.sineGapMass_le_cubic hqr.le
    apply (mul_le_mul_iff_of_pos_right hqr).mp
    linarith only [hn, hu]
  let q (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hz : Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 0) := by
    simpa [q] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hleft := ((continuous_spectralWindowMean deficit).sub
    (continuous_spectralWindowMean excess)).tendsto (0 : ℝ)
  have hright : Continuous (fun r : ℝ => (Real.pi ^ 2 / 9) * r ^ 2) := by fun_prop
  have h := le_of_tendsto_of_tendsto' (hleft.comp hz) ((hright.tendsto 0).comp hz)
    (fun n => hw (q n) (hq n))
  simpa using h

/-- Quantitative error in a fixed-width positive-gap limit, paid only by the
spectral excess once the strict-count representation has been established. -/
theorem spectralGapCorrection_le_twice_excess {excess deficit : Measure ℝ}
    [IsFiniteMeasure excess] [IsFiniteMeasure deficit]
    (hrep : RepresentsGapCorrection excess deficit) {q : ℝ} (hq : 0 ≤ q) :
    |q * (spectralWindowMean excess q - spectralWindowMean deficit q)| ≤
      2 * q * excess.real univ := by
  have htriangle : |spectralWindowMean excess q - spectralWindowMean deficit q| ≤
      |spectralWindowMean excess q| + |spectralWindowMean deficit q| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (spectralWindowMean excess q)
      (spectralWindowMean deficit q)
  have hmass := spectralDeficit_mass_le_excess hrep
  have hle : |spectralWindowMean excess q - spectralWindowMean deficit q| ≤
      2 * excess.real univ := by
    linarith only [htriangle, abs_spectralWindowMean_le excess q,
      abs_spectralWindowMean_le deficit q, hmass]
  rw [abs_mul, abs_of_nonneg hq]
  exact (mul_le_mul_of_nonneg_left hle hq).trans_eq (by ring)

/-- The same finite spectral correction gives the limit of the signed
increment after adding the full unit-ramp contribution. -/
theorem sampledArgument_sineHole_tendsto_of_spectralCorrection {excess deficit : Measure ℝ}
    (hrep : RepresentsGapCorrection excess deficit) (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q +
      (∫ x in (0 : ℝ)..(q : ℝ), Real.sinc (Real.pi * x) ^ 2)) atTop
      (𝓝 ((q : ℝ) * (spectralWindowMean excess q - spectralWindowMean deficit q))) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hdrift : Tendsto (fun T : ℝ => sampledArgumentIncrement T q - positiveGapMass T q + q)
      atTop (𝓝 0) := by
    apply ((sampledArgument_sub_gap_first_correction hqr).div_atTop Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact mul_div_cancel_left₀ _ (Real.log_pos hT).ne'
  have h := (hdrift.add (hrep q hq)).sub_const (sineGapMass q)
  rw [zero_add, add_sub_cancel_left] at h
  apply h.congr'
  filter_upwards with T
  rw [primeSineHoleMass_eq]
  ring

/-- A finite one-sided spectral loss cannot cause any discrepancy at a
positive rational width in the actual signed argument. -/
theorem sampledArgumentIncrement_of_no_spectral_excess {deficit : Measure ℝ}
    [IsFiniteMeasure deficit] (hrep : RepresentsGapCorrection 0 deficit)
    (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q) atTop
      (𝓝 (-(∫ x in (0 : ℝ)..(q : ℝ), Real.sinc (Real.pi * x) ^ 2))) := by
  have hq' : 0 ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hb := spectralGapCorrection_le_twice_excess hrep hq'
  have he : (q : ℝ) * (spectralWindowMean 0 q - spectralWindowMean deficit q) = 0 := by
    apply abs_nonpos_iff.mp
    simpa using hb
  have h := sampledArgument_sineHole_tendsto_of_spectralCorrection hrep q hq
  rw [he] at h
  have hsub := h.sub_const (∫ x in (0 : ℝ)..(q : ℝ), Real.sinc (Real.pi * x) ^ 2)
  rw [zero_sub] at hsub
  apply hsub.congr'
  filter_upwards with T
  ring

#print axioms sineHole_eq_unit_ramp
#print axioms eventually_sampledArgument_sineHole_uniform_lower
#print axioms sampledArgumentIncrement_of_no_spectral_excess

end RiemannResearch.Analysis.MontgomeryPrimeTrace
