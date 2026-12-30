import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translation within one unfolded unit

Source: Christian Noack, *Mellin sampling at zeta ordinates*, page 4.
The test function may depend on T. Only measurability and the bound by
one are needed, even for the interchange of the two integrations.
-/

noncomputable section
namespace RiemannResearch.Analysis.MellinSampleTranslation

open Filter MeasureTheory Set
open scoped Topology

def mean (T : ℝ) (f : ℝ → ℝ) : ℝ := (∫ t in Ioc T (2*T), f t) / T

def translated (δ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v in Ioc (0 : ℝ) 1, f (t + δ*v)

variable {f : ℝ → ℝ} {T δ v : ℝ}

/-- The signed difference equals the difference between the two boundary
integrals. This formula also covers shifts larger than T. -/
theorem boundary (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hT : 0 < T) (s : ℝ) :
    (∫ t in Ioc T (2*T), f (t+s)) - (∫ t in Ioc T (2*T), f t) =
      (∫ t in 2*T..2*T+s, f t) - ∫ t in T..T+s, f t := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff]
    unfold Set.uIoc
    apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have h : T ≤ 2*T := by linarith
  rw [← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_add_right]
  linarith only [intervalIntegral.integral_add_adjacent_intervals (hi T (T+s)) (hi (T+s) (2*T+s)),
    intervalIntegral.integral_add_adjacent_intervals (hi T (2*T)) (hi (2*T) (2*T+s))]

theorem shift_bound (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hT : 0 < T) (hδ : 0 ≤ δ) (hv : v ∈ Icc (0 : ℝ) 1) :
    |mean T (fun t => f (t+δ*v)) - mean T f| ≤ 2*δ/T := by
  have hs : 0 ≤ δ*v := mul_nonneg hδ hv.1
  have hh (a : ℝ) : |∫ t in a..a+δ*v, f t| ≤ δ*v := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := a) (b := a+δ*v) (C := 1)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hs, one_mul] using h
  unfold mean
  rw [← sub_div, abs_div, abs_of_pos hT, boundary hf hb hT]
  apply div_le_div_of_nonneg_right _ hT.le
  apply (abs_sub _ _).trans
  linarith only [hh T,hh (2*T),mul_le_of_le_one_right hδ hv.2]

/-- Fubini on the dyadic height interval and the unit interval. -/
theorem translated_mean (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (T δ : ℝ) :
    mean T (translated δ f) = (∫ v in Ioc (0 : ℝ) 1, mean T (fun t => f (t+δ*v))) ∧
      IntegrableOn (fun v => mean T (fun t => f (t+δ*v))) (Ioc (0 : ℝ) 1) := by
  let F : ℝ → ℝ → ℝ := fun t v => f (t+δ*v)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc T (2*T))).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hm : Measurable (Function.uncurry F) :=
      hf.comp (measurable_fst.add (measurable_const.mul measurable_snd))
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hb _)
  constructor
  · unfold mean translated
    rw [integral_div, integral_integral_swap (f := F) hi]
  · exact hi.integral_prod_right.div_const T

theorem averaged_bound (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hT : 0 < T) (hδ : 0 ≤ δ) :
    |mean T (translated δ f) - mean T f| ≤ 2*δ/T := by
  obtain ⟨he,hi⟩ := translated_mean hf hb T δ
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Ioc (0 : ℝ) 1) (C := 2*δ/T) (f := fun v => mean T (fun t => f (t+δ*v)) - mean T f)
    (by simp) (fun v hv => by
      rw [Real.norm_eq_abs]
      exact shift_bound hf hb hT hδ ⟨hv.1.le,hv.2⟩)
  rw [integral_sub hi (integrable_const _), setIntegral_const,
    Real.volume_real_Ioc, Real.norm_eq_abs] at h
  rw [he]
  simpa using h

def spacing (T : ℝ) := 2*Real.pi / Real.log T

theorem shift_limit (F : ℝ → ℝ → ℝ)
    (hf : ∀ T, Measurable (F T)) (hb : ∀ T x, |F T x| ≤ 1) :
    Tendsto (fun T => mean T (F T) - mean T (translated (spacing T) (F T)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℝ => 4*Real.pi/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (1 : ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with T hT hL
  have hp : 0 < T := by linarith
  have hδ : 0 ≤ spacing T := div_nonneg (by positivity) (by linarith)
  rw [Real.norm_eq_abs, abs_sub_comm]
  apply (averaged_bound (hf T) (hb T) hp hδ).trans
  apply div_le_div_of_nonneg_right _ hp.le
  unfold spacing
  linarith [div_le_self (by positivity : 0 ≤ 2*Real.pi) hL]

end RiemannResearch.Analysis.MellinSampleTranslation
