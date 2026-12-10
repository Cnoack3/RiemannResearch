import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Interval average of the reduced sine-Palm first-gap CDF.
The input to the estimate is the model theorem in SinePalmFirstGapFredholm.
The coefficients and the integrated remainder follow the signed detector coverage note, §2. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.Analysis.SinePalmGapBlockSieve

def palmCoverageLoss (q : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..q, palmFirstGapCDF s) / q

open AriasRodgersSpacing ThreePrimeFirstGap

private theorem shortfall_integral_eq_cdf (Q : ProbabilityMeasure ℝ) {q : ℝ} (hq : 0 < q) :
    (∫ x, max (q - max x 0) 0 / q ∂Q) = (∫ s in (0 : ℝ)..q, (Q : Measure ℝ).real (Iic s)) / q := by
  let F (s x : ℝ) : ℝ := if x ≤ s then 1 else 0
  have hm : Measurable (Function.uncurry F) := by
    change Measurable (fun z : ℝ × ℝ => if z.2 ≤ z.1 then (1 : ℝ) else 0)
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Icc (0 : ℝ) q)).prod (Q : Measure ℝ)) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound hm.aestronglyMeasurable 1
    apply ae_of_all
    intro z
    change ‖if z.2 ≤ z.1 then (1 : ℝ) else 0‖ ≤ 1
    split_ifs <;> norm_num
  have row (s : ℝ) : (∫ x, F s x ∂Q) = (Q : Measure ℝ).real (Iic s) := by
    have he : F s = (Iic s).indicator (1 : ℝ → ℝ) := by
      funext x
      by_cases h : x ≤ s <;> simp [F, Set.indicator_apply, h]
    rw [he, integral_indicator_one measurableSet_Iic]
  have col (x : ℝ) : (∫ s in Icc (0 : ℝ) q, F s x) = max (q - max x 0) 0 := by
    have he : (fun s => F s x) = (Ici x).indicator (1 : ℝ → ℝ) := by
      funext s
      by_cases h : x ≤ s <;> simp [F, Set.indicator_apply, h]
    have hset : Icc 0 q ∩ Ici x = Icc (max x 0) q := by
      ext s
      simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]
      tauto
    rw [he, setIntegral_indicator measurableSet_Ici, hset]
    simp [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
  have hswap : (∫ s in Icc (0 : ℝ) q, (∫ x, F s x ∂Q)) =
      ∫ x, (∫ s in Icc (0 : ℝ) q, F s x) ∂Q := integral_integral_swap hi
  simp_rw [row, col] at hswap
  rw [intervalIntegral.integral_of_le hq.le, ← integral_Icc_eq_integral_Ioc, hswap]
  simp only [div_eq_mul_inv, integral_mul_const]

/-- The averaged CDF is the expectation of the normalized shortfall under
the reduced Palm forward-gap law. The bounded payoff has value one at a zero gap. -/
theorem palmCoverageLoss_eq_expected_shortfall {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) {q : ℝ} (hq : 0 < q) :
    palmCoverageLoss q = ∫ x, max (q - max x 0) 0 / q ∂(firstPalmLaw P) := by
  rw [shortfall_integral_eq_cdf _ hq, palmCoverageLoss]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le hq.le
  intro s hs
  have h := measureReal_add_measureReal_compl
    (μ := (firstPalmLaw P : Measure ℝ)) (s := Iic s) measurableSet_Iic
  rw [compl_Iic, SinePalmFirstGapContour.firstPalm_survival hP hs.1.le] at h
  have hone : (firstPalmLaw P : Measure ℝ).real univ = 1 := by simp
  rw [hone] at h
  unfold palmFirstGapCDF
  linarith

def palmCoverageErrorConst : ℝ :=
  2 * Real.pi ^ 4 / 225 + (Real.pi ^ 2 / 3) ^ 2 * Real.exp (Real.pi ^ 2 / 3)

theorem palmCoverageLoss_cubic_error {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hπq : Real.pi * q ≤ 1) :
    |palmCoverageLoss q - (Real.pi ^ 2 / 36) * q ^ 3| ≤
      palmCoverageErrorConst / 6 * q ^ 5 := by
  have hF : IntervalIntegrable palmFirstGapCDF volume 0 q :=
    ContinuousOn.intervalIntegrable_of_Icc hq.le
      (continuousOn_palmFirstGapCDF.mono fun _ hs => hs.1)
  have hp : Continuous (fun s : ℝ => (Real.pi ^ 2 / 9) * s ^ 3) := by fun_prop
  have hb : Continuous (fun s : ℝ => palmCoverageErrorConst * s ^ 5) := by fun_prop
  have herr : |∫ s in (0 : ℝ)..q, palmFirstGapCDF s - (Real.pi ^ 2 / 9) * s ^ 3| ≤
      ∫ s in (0 : ℝ)..q, palmCoverageErrorConst * s ^ 5 := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hq.le _ (hb.intervalIntegrable _ _)
    exact ae_of_all _ fun s hs => by
      rw [Real.norm_eq_abs]
      exact palmFirstGapCDF_cubic_error hs.1 (hs.2.trans hq₁)
        ((mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le).trans hπq)
  have hmain : (∫ s in (0 : ℝ)..q, (Real.pi ^ 2 / 9) * s ^ 3) =
      ((Real.pi ^ 2 / 36) * q ^ 3) * q := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have herror : (∫ s in (0 : ℝ)..q, palmCoverageErrorConst * s ^ 5) =
      (palmCoverageErrorConst / 6 * q ^ 5) * q := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [intervalIntegral.integral_sub hF (hp.intervalIntegrable _ _), hmain, herror] at herr
  let I := ∫ s in (0 : ℝ)..q, palmFirstGapCDF s
  let a := Real.pi ^ 2 / 36 * q ^ 3
  change |I / q - a| ≤ _
  have hrewrite : I / q - a = (I - a * q) / q := by
    field_simp [hq.ne']
  rw [hrewrite, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact herr

theorem palmCoverageLoss_tendsto_zero :
    Tendsto palmCoverageLoss (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousAt.continuousWithinAt
  have hmain : Tendsto (fun s : ℝ => Real.pi ^ 2 / 36 * s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hid.pow 3).const_mul (Real.pi ^ 2 / 36)
  have hbound : Tendsto (fun s : ℝ => palmCoverageErrorConst / 6 * s ^ 5)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hid.pow 5).const_mul (palmCoverageErrorConst / 6)
  have herr : Tendsto (fun s : ℝ => palmCoverageLoss s - Real.pi ^ 2 / 36 * s ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' _ hbound
    have hδ : 0 < min 1 Real.pi⁻¹ := lt_min zero_lt_one (inv_pos.mpr Real.pi_pos)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with s hs hlt
    have hp : Real.pi * s ≤ 1 := by
      have H := mul_le_mul_of_nonneg_left (hlt.le.trans (min_le_right _ _)) Real.pi_pos.le
      simpa [Real.pi_ne_zero] using H
    simpa only [Real.norm_eq_abs] using
      palmCoverageLoss_cubic_error hs (hlt.le.trans (min_le_left _ _)) hp
  simpa only [sub_add_cancel, zero_add] using herr.add hmain

/-- A derivative comparison from the origin for the Taylor inequalities below. -/
private theorem nonneg_from_derivative {f d : ℝ → ℝ} (hder : ∀ x, HasDerivAt f (d x) x)
    (hzero : f 0 = 0) (hd : ∀ x, 0 ≤ x → 0 ≤ d x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hder y).continuousAt.continuousWithinAt
    · exact fun y _ => (hder y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hder y).deriv]
      exact hd y (interior_subset hy)
  simpa only [hzero] using hm (by simp : (0 : ℝ) ∈ Ici 0) (show x ∈ Ici 0 from hx) hx

private theorem sin_septic_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x^3/6 + x^5/120 - x^7/5040 ≤ Real.sin x := by
  let f (t : ℝ) := Real.cos t - (1 - t^2/2 + t^4/24 - t^6/720)
  have hf (t : ℝ) : HasDerivAt f (t - t^3/6 + t^5/120 - Real.sin t) t := by
    apply ((Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv
    norm_num
    ring
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t :=
    nonneg_from_derivative hf (by simp [f]) (fun y hy => sub_nonneg.mpr (sin_le_quintic hy)) ht
  let g (t : ℝ) := Real.sin t - (t - t^3/6 + t^5/120 - t^7/5040)
  have hg (t : ℝ) : HasDerivAt g (f t) t := by
    apply ((Real.hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub
      ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub
      ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv
    norm_num [f]
    ring
  exact sub_nonneg.mp (nonneg_from_derivative hg (by simp [g]) hpos hx)

private theorem sinc_squared_remainder {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    |(1 - Real.sinc x ^ 2) - (x^2/3 - 2*x^4/45)| ≤ x^6 := by
  rcases hx.eq_or_lt with he | hp
  · subst x
    norm_num
  let p := 1 - x^2/6 + x^4/120
  have h2 : x^2 ≤ 1 := pow_le_one₀ hp.le hx₁
  have h4 : x^4 ≤ x^2 := by
    calc
      _ = x^2 * x^2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h2
  have h8 : x^8 ≤ x^6 := by
    calc
      _ = x^6 * x^2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h2
  have hl : 1 - x^2/6 ≤ Real.sinc x := by
    rw [Real.sinc_of_ne_zero hp.ne', le_div_iff₀ hp]
    nlinarith only [Real.sin_ge_sub_cube hp.le]
  have hs : 0 ≤ Real.sinc x := by linarith only [hl, h2]
  have hu : Real.sinc x ≤ p := by
    rw [Real.sinc_of_ne_zero hp.ne', div_le_iff₀ hp]
    dsimp only [p]
    nlinarith only [sin_le_quintic hp.le]
  have hdiff : p - Real.sinc x ≤ x^6/5040 := by
    rw [sub_le_comm, Real.sinc_of_ne_zero hp.ne', le_div_iff₀ hp]
    dsimp only [p]
    nlinarith only [sin_septic_lower hp.le]
  have hsum : p + Real.sinc x ≤ 2 := by
    dsimp only [p]
    linarith only [Real.sinc_le_one x, h4, sq_nonneg x]
  have hprod := mul_le_mul hdiff hsum (add_nonneg (hs.trans hu) hs)
    (show 0 ≤ x^6/5040 by positivity)
  have hdpos := mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (hs.trans hu) hs)
  dsimp only [p] at hprod hdpos
  rw [abs_le]
  constructor <;> nlinarith only [hprod, hdpos, h8, pow_nonneg hp.le 6, pow_nonneg hp.le 8]

private theorem sineGapMass_quintic_error {s : ℝ} (hs : 0 ≤ s) (hπ : Real.pi * s ≤ 1) :
    |MontgomeryPositiveGap.sineGapMass s -
      (Real.pi^2/9 * s^3 - 2*Real.pi^4/225 * s^5)| ≤ Real.pi^6/7 * s^7 := by
  let f (x : ℝ) := 1 - Real.sinc (Real.pi*x)^2
  let g (x : ℝ) := Real.pi^2/3 * x^2 - 2*Real.pi^4/45 * x^4
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hm : (∫ x in (0:ℝ)..s, g x) = Real.pi^2/9 * s^3 - 2*Real.pi^4/225 * s^5 := by
    dsimp [g]
    have h₂ : Continuous (fun x : ℝ => Real.pi^2/3*x^2) := by fun_prop
    have h₄ : Continuous (fun x : ℝ => 2*Real.pi^4/45*x^4) := by fun_prop
    rw [intervalIntegral.integral_sub (h₂.intervalIntegrable _ _) (h₄.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hmajor : Continuous (fun x : ℝ => Real.pi^6*x^6) := by fun_prop
  have he : |∫ x in (0:ℝ)..s, f x - g x| ≤ ∫ x in (0:ℝ)..s, Real.pi^6*x^6 := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hs _ (hmajor.intervalIntegrable _ _)
    exact ae_of_all _ fun x hx => by
      have h := sinc_squared_remainder (mul_nonneg Real.pi_pos.le hx.1.le)
        ((mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le).trans hπ)
      have hpoly : g x = (Real.pi*x)^2/3 - 2*(Real.pi*x)^4/45 := by dsimp [g]; ring
      rw [Real.norm_eq_abs, hpoly, ← mul_pow]
      exact h
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), hm,
    intervalIntegral.integral_const_mul, integral_pow] at he
  change |(∫ x in (0:ℝ)..s, f x) - _| ≤ _
  convert he using 1 <;> norm_num <;> ring

/-- An explicit sixth-order remainder after integrating both powers of the Palm CDF. -/
theorem palmCoverageLoss_quintic_error {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hπq : Real.pi * q ≤ 1) :
    |palmCoverageLoss q - (Real.pi^2/36 * q^3 - Real.pi^4/675 * q^5)| ≤
      (((Real.pi^2/3)^2 * Real.exp (Real.pi^2/3) + Real.pi^6/7) / 7) * q^6 := by
  let C := (Real.pi^2/3)^2 * Real.exp (Real.pi^2/3) + Real.pi^6/7
  let g (s : ℝ) := Real.pi^2/9 * s^3 - 2*Real.pi^4/225 * s^5
  have hF : IntervalIntegrable palmFirstGapCDF volume 0 q :=
    ContinuousOn.intervalIntegrable_of_Icc hq.le
      (continuousOn_palmFirstGapCDF.mono fun _ hs => hs.1)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hmajor : Continuous (fun s : ℝ => C*s^6) := by fun_prop
  have herr : |∫ s in (0:ℝ)..q, palmFirstGapCDF s - g s| ≤
      ∫ s in (0:ℝ)..q, C*s^6 := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hq.le _ (hmajor.intervalIntegrable _ _)
    exact ae_of_all _ fun s hs => by
      have hs₁ := hs.2.trans hq₁
      have hs₇ : s^7 ≤ s^6 := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hs.1.le _) hs₁
      have hmass := sineGapMass_quintic_error hs.1.le
        ((mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le).trans hπq)
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |palmFirstGapCDF s - MontgomeryPositiveGap.sineGapMass s| +
            |MontgomeryPositiveGap.sineGapMass s - g s| := abs_sub_le _ _ _
        _ ≤ _ := (add_le_add (palmFirstGapCDF_sub_sineGapMass_le hs.1 hs₁)
          (hmass.trans <| mul_le_mul_of_nonneg_left hs₇ (by positivity))).trans_eq (by
            dsimp [C]; ring)
  have h₃ : Continuous (fun s : ℝ => Real.pi^2/9*s^3) := by fun_prop
  have h₅ : Continuous (fun s : ℝ => 2*Real.pi^4/225*s^5) := by fun_prop
  have hm : (∫ s in (0:ℝ)..q, g s) =
      (Real.pi^2/36 * q^3 - Real.pi^4/675 * q^5)*q := by
    dsimp [g]
    rw [intervalIntegral.integral_sub (h₃.intervalIntegrable _ _) (h₅.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have herror : (∫ s in (0:ℝ)..q, C*s^6) = (C/7*q^6)*q := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [intervalIntegral.integral_sub hF (hg.intervalIntegrable _ _), hm, herror] at herr
  let I := ∫ s in (0:ℝ)..q, palmFirstGapCDF s
  let a := Real.pi^2/36*q^3 - Real.pi^4/675*q^5
  change |I/q - a| ≤ C/7*q^6
  have hrew : I/q - a = (I - a*q)/q := by field_simp [hq.ne']
  rw [hrew, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact herr

end RiemannResearch.Analysis.SinePalmGapBlockSieve
