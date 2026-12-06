/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.DyadicSignedPairRemainder
import RiemannResearch.Analysis.GammaLaplaceKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The unit-band main term for dyadic signed pair tests

The dyadic complex-difference estimate of Baluyot, Goldston, Suriajaya and
Turnage-Butterbaugh, arXiv:2501.14545v3, Section 3 (3.2), supplies the stated
relative error bound on paper. It is an explicit hypothesis in this module.
We integrate its central spike with total mass one and keep the signed outer
band in the final comparison. No hypothesis is made on individual real parts.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology SchwartzMap FourierTransform ContDiff
namespace RiemannResearch.Analysis.DyadicSignedPairRemainder
open GammaLaplaceKernel

private def lap (s : ℝ) : ℝ := Real.exp (-2 * |s|)

private theorem lap_cont : Continuous lap := by unfold lap; fun_prop

private theorem lap_nonneg (s : ℝ) : 0 ≤ lap s := (Real.exp_pos _).le

private theorem lap_integrable : Integrable lap := by
  exact (integrable_evenExponential (a := 2) (by norm_num)).re

private theorem lap_mass : (∫ s : ℝ, (lap s : ℂ)) = 1 := by
  have h := integral_exp_neg_abs_mul (a := 2) (by norm_num) 0
  norm_num [lap, evenExponential] at h ⊢
  exact h

/-- The atom profile at the origin of the unfolded frequency scale. -/
def centralSpike (T u : ℝ) : ℝ := Real.log T * lap (Real.log T * u)

private theorem spike_rescale {l : ℝ} (hl : 0 < l) (w : ℝ → ℂ) :
    (∫ u in Icc (-1 : ℝ) 1, w u * ((l * lap (l * u) : ℝ) : ℂ)) =
      ∫ x : ℝ, (Icc (-1 : ℝ) 1).indicator w (x / l) * (lap x : ℂ) := by
  let k := fun x : ℝ => (Icc (-1 : ℝ) 1).indicator w (x / l) * (lap x : ℂ)
  have he (u : ℝ) : (Icc (-1 : ℝ) 1).indicator
      (fun v => w v * ((l * lap (l * v) : ℝ) : ℂ)) u = (l : ℂ) * k (l * u) := by
    dsimp only [k]
    rw [show l * u / l = u by field_simp]
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · simp only [indicator_of_mem hu, Complex.ofReal_mul]
      ring
    · simp [indicator_of_notMem hu]
  rw [← integral_indicator measurableSet_Icc]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hl)]
  simp [Complex.real_smul, hl.ne', k]

/-- The central spike converges to a unit atom for every bounded continuous weight. -/
theorem centralSpike_pairing_tendsto (w : ℝ → ℂ) (hw : Continuous w) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ x, ‖w x‖ ≤ M) :
    Tendsto (fun T : ℝ => ∫ u in Icc (-1 : ℝ) 1, w u * (centralSpike T u : ℂ))
      atTop (𝓝 (w 0)) := by
  let K := fun (T x : ℝ) => (Icc (-1 : ℝ) 1).indicator w (x / Real.log T) * (lap x : ℂ)
  have H : Tendsto (fun T : ℝ => ∫ x : ℝ, K T x) atTop
      (𝓝 (∫ x : ℝ, w 0 * (lap x : ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => M * lap x)
    · refine Eventually.of_forall fun T => ?_
      exact (((hw.measurable.indicator measurableSet_Icc).comp (measurable_id.div_const _)).mul
        (Complex.measurable_ofReal.comp lap_cont.measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun T => Eventually.of_forall fun x => ?_
      by_cases hx : x / Real.log T ∈ Icc (-1 : ℝ) 1
      · simp only [K, indicator_of_mem hx, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (lap_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hb _) (lap_nonneg _)
      · simp [K, indicator_of_notMem hx, mul_nonneg hM (lap_nonneg x)]
    · exact lap_integrable.const_mul M
    · refine Eventually.of_forall fun x => ?_
      have hx : Tendsto (fun T : ℝ => x / Real.log T) atTop (𝓝 0) :=
        Real.tendsto_log_atTop.const_div_atTop x
      have hh := ((hw.tendsto 0).comp hx).mul_const (lap x : ℂ)
      apply hh.congr'
      filter_upwards [hx.eventually (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1))] with T hT
      change x / Real.log T ∈ Icc (-1 : ℝ) 1 at hT
      simp only [K, indicator_of_mem hT, Function.comp_apply]
  rw [integral_const_mul, lap_mass, mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  simpa only [centralSpike, Complex.ofReal_mul, K] using
    (spike_rescale (Real.log_pos hT) w).symm

private theorem eventually_spike_mass_le_two :
    ∀ᶠ T : ℝ in atTop, (∫ u in Icc (-1 : ℝ) 1, centralSpike T u) ≤ 2 := by
  have H := centralSpike_pairing_tendsto (fun _ => (1 : ℂ)) continuous_const
    (M := 1) (by norm_num) (by simp)
  have hr := (Complex.continuous_re.tendsto (1 : ℂ)).comp H
  have eqf (T : ℝ) : (∫ u in Icc (-1 : ℝ) 1, (1 : ℂ) * (centralSpike T u : ℂ)).re =
      ∫ u in Icc (-1 : ℝ) 1, centralSpike T u := by
    simp only [one_mul, integral_complex_ofReal, Complex.ofReal_re]
  have hr' : Tendsto (fun T : ℝ => ∫ u in Icc (-1 : ℝ) 1, centralSpike T u) atTop (𝓝 (1 : ℝ)) := by
    change Tendsto (fun T : ℝ => (∫ u in Icc (-1 : ℝ) 1, (1 : ℂ) *
      (centralSpike T u : ℂ)).re) atTop (𝓝 ((1 : ℂ).re)) at hr
    simpa only [eqf, Complex.one_re] using hr
  exact (hr'.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h => le_of_lt h

/-- Qualitative normalized consequence of BGSTB (3.2), on the actual dyadic block. -/
def DyadicComplexUnitEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (-1 : ℝ) 1,
    ‖complexPower T u - ((centralSpike T u + |u| : ℝ) : ℂ)‖ ≤ ε * (centralSpike T u + 1)

private theorem continuous_spike (T : ℝ) : Continuous (centralSpike T) := by
  unfold centralSpike
  exact continuous_const.mul (lap_cont.comp (continuous_const.mul continuous_id))

private theorem published_error_tendsto (h : DyadicComplexUnitEstimate) (w : ℝ → ℂ)
    (hw : Continuous w) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ u, ‖w u‖ ≤ M) :
    Tendsto (fun T : ℝ => ∫ u in Icc (-1 : ℝ) 1,
      w u * (complexPower T u - ((centralSpike T u + |u| : ℝ) : ℂ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε / (8 * (M + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  filter_upwards [h d hd, eventually_spike_mass_le_two, eventually_gt_atTop (1 : ℝ)] with T he hm hT
  let s := centralSpike T
  have hs : Continuous s := continuous_spike T
  let e := fun u : ℝ => w u * (complexPower T u - ((s u + |u| : ℝ) : ℂ))
  have hC := continuous_complexPower T
  have hce : Continuous e :=
    hw.mul (hC.sub (Complex.continuous_ofReal.comp (hs.add continuous_abs)))
  have hg : Continuous (fun u => M * d * (s u + 1)) :=
    continuous_const.mul (hs.add continuous_const)
  have hbound : ‖∫ u in Icc (-1 : ℝ) 1, e u‖ ≤ M * d * 4 := by
    calc
      _ ≤ ∫ u in Icc (-1 : ℝ) 1, ‖e u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Icc (-1 : ℝ) 1, M * d * (s u + 1) := by
        apply setIntegral_mono_on hce.norm.integrableOn_Icc hg.integrableOn_Icc measurableSet_Icc
        intro u hu
        unfold e
        rw [norm_mul]
        calc
          _ ≤ M * (d * (s u + 1)) := mul_le_mul (hb u) (he u hu) (norm_nonneg _) hM
          _ = _ := by ring
      _ = M * d * ((∫ u in Icc (-1 : ℝ) 1, s u) + 2) := by
        rw [integral_const_mul, integral_add hs.integrableOn_Icc
          (continuous_const.integrableOn_Icc)]
        congr 1
        norm_num [Real.volume_Icc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith : (∫ u in Icc (-1 : ℝ) 1, s u) + 2 ≤ 4)
        (mul_nonneg hM hd.le)
  rw [dist_zero_right]
  refine hbound.trans_lt ?_
  have hh : d * (8 * (M + 1)) = ε := by dsimp [d]; field_simp
  nlinarith [mul_nonneg hM hd.le]

/-- The published complex-zero estimate, once supplied, has exactly the physical sine main term. -/
theorem unitBandReading_tendsto_of_complex_estimate (h : DyadicComplexUnitEstimate)
    (f : 𝓢(ℝ, ℂ)) : Tendsto (fun T => unitBandReading T f) atTop (𝓝 (sinePairing f)) := by
  let w : ℝ → ℂ := ⇑(𝓕 f : 𝓢(ℝ, ℂ))
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕 f)
  have hb (u : ℝ) : ‖w u‖ ≤ M := SchwartzMap.norm_le_seminorm ℝ (𝓕 f) u
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0)
  have hsp := centralSpike_pairing_tendsto w (𝓕 f).continuous hM hb
  have herr := published_error_tendsto h w (𝓕 f).continuous hM hb
  let tri := ∫ u in Icc (-1 : ℝ) 1, w u * ((1 - |u| : ℝ) : ℂ)
  have hh := (hsp.sub_const tri).add herr
  rw [add_zero] at hh
  rw [sinePairing_eq_fourier_triangle]
  apply hh.congr'
  refine Eventually.of_forall fun T => ?_
  have hC := continuous_complexPower T
  have hs := continuous_spike T
  have hw : Continuous w := (𝓕 f).continuous
  have i₁ : IntegrableOn (fun u : ℝ => w u * (centralSpike T u : ℂ)) (Icc (-1 : ℝ) 1) :=
    (hw.mul (Complex.continuous_ofReal.comp hs)).integrableOn_Icc
  have i₂ : IntegrableOn (fun u : ℝ => w u * ((1 - |u| : ℝ) : ℂ)) (Icc (-1 : ℝ) 1) :=
    (hw.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs))).integrableOn_Icc
  have i₃ : IntegrableOn (fun u : ℝ => w u * (complexPower T u -
      ((centralSpike T u + |u| : ℝ) : ℂ))) (Icc (-1 : ℝ) 1) :=
    (hw.mul (hC.sub (Complex.continuous_ofReal.comp (hs.add continuous_abs)))).integrableOn_Icc
  have i₁₂ : IntegrableOn (fun u : ℝ => w u * (centralSpike T u : ℂ) -
      w u * ((1 - |u| : ℝ) : ℂ)) (Icc (-1 : ℝ) 1) := i₁.sub i₂
  change (∫ u in Icc (-1 : ℝ) 1, w u * (centralSpike T u : ℂ)) - tri + _ = _
  unfold tri unitBandReading
  rw [← integral_sub i₁ i₂, ← integral_add i₁₂ i₃]
  apply integral_congr_ae
  filter_upwards with u
  simp only [w, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- The unknown signed pair limit is precisely the remaining arithmetic input. -/
theorem remainder_iff_actual_sine_of_complex_estimate (h : DyadicComplexUnitEstimate)
    (f : ℝ → ℂ) (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) :
    Tendsto (fun T => remainder T (hc.toSchwartzMap hs)) atTop (𝓝 0) ↔
    Tendsto (fun T => pairTest T f) atTop (𝓝 (sinePairing f)) :=
  remainder_tendsto_iff (unitBandReading_tendsto_of_complex_estimate h (hc.toSchwartzMap hs))

#print axioms centralSpike_pairing_tendsto
#print axioms unitBandReading_tendsto_of_complex_estimate
#print axioms remainder_iff_actual_sine_of_complex_estimate

end RiemannResearch.Analysis.DyadicSignedPairRemainder
