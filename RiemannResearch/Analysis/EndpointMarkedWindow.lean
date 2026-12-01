/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualBGSTBDyadicEndpoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.ConditionalProbability

/-!
# Inclusive endpoint marks in a uniformly started revolution

The starting interval includes the negative starts down to -H. Each positive
ordinate below the fixed cutoff then contributes one interval of length H,
including when H exceeds that ordinate. The window average keeps analytic
multiplicities. The converse from the normalized window average to the
height-normalized count uses a width bounded by a constant times height.
Source: the user's Ingham--Selberg endpoint window argument.
-/

noncomputable section
open Filter Set MeasureTheory Asymptotics
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Original positive-height occurrence labels crossing the inclusive right threshold. -/
def endpointMarks (T : ℝ) : Finset (Copies T) :=
  Finset.univ.filter fun i => bgstbLeftEndpoint T ≤ i.1.1.re

theorem card_endpointMarks (T : ℝ) : ((endpointMarks T).card : ℝ) = bgstbEndpointCount T := by
  classical
  rw [bgstbEndpointCount, rightInclusiveCount, realSum_eq_copies]
  change _ = ∑ i : Copies T, if bgstbLeftEndpoint T ≤ i.1.1.re then (1 : ℝ) else 0
  rw [← Finset.sum_filter]
  simp [endpointMarks]

/-- Each summand selects precisely the original window t < γ ≤ t + H. -/
def endpointMarkedWindowCount (T H t : ℝ) : ℝ :=
  ∑ i ∈ endpointMarks T, (Ico (i.1.1.im - H) i.1.1.im).indicator (fun _ => (1 : ℝ)) t

theorem endpointMarkedWindowCount_eq_card (T H t : ℝ) :
    endpointMarkedWindowCount T H t =
      (((endpointMarks T).filter fun i => t < i.1.1.im ∧ i.1.1.im ≤ t + H).card : ℝ) := by
  classical
  unfold endpointMarkedWindowCount
  have he (i : Copies T) : t ∈ Ico (i.1.1.im - H) i.1.1.im ↔ t < i.1.1.im ∧ i.1.1.im ≤ t + H := by
    change _ ≤ _ ∧ _ < _ ↔ _
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp_rw [Set.indicator_apply, he]
  rw [← Finset.sum_filter]
  simp

/-- Lebesgue integral divided by the length of the starting interval [-H,T]. -/
def endpointMarkedWindowMean (T H : ℝ) : ℝ :=
  (∫ t in Icc (-H) T, endpointMarkedWindowCount T H t) / (T + H)

/-- The normalized interval integral is expectation under Lebesgue measure
conditioned on the starting interval. -/
theorem endpointMarkedWindowMean_eq_expectation {T H : ℝ} (ht : 0 ≤ T) (hh : 0 < H) :
    endpointMarkedWindowMean T H = ∫ t, endpointMarkedWindowCount T H t
      ∂(ProbabilityTheory.cond volume (Icc (-H) T)) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc, sub_neg_eq_add,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (add_nonneg ht hh.le), smul_eq_mul,
    endpointMarkedWindowMean, div_eq_mul_inv, mul_comm]

theorem endpointMarkedWindowMean_eq {T H : ℝ} (hH : 0 ≤ H) :
    endpointMarkedWindowMean T H = H * bgstbEndpointCount T / (T + H) := by
  classical
  unfold endpointMarkedWindowMean endpointMarkedWindowCount
  have hint (i : Copies T) :
      Integrable ((Ico (i.1.1.im - H) i.1.1.im).indicator (fun _ => (1 : ℝ))) := by
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  rw [integral_finsetSum _ (fun i _ => (hint i).integrableOn)]
  have he (i : Copies T) :
      (∫ t in Icc (-H) T, (Ico (i.1.1.im - H) i.1.1.im).indicator (fun _ => (1 : ℝ)) t) = H := by
    have ho := (mem_cutoff.mp i.1.2).2
    have hsub : Ico (i.1.1.im - H) i.1.1.im ⊆ Icc (-H) T := by
      intro t ht
      exact ⟨by linarith [ht.1, ho.1], ht.2.le.trans ho.2⟩
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub, setIntegral_const]
    simp [Real.volume_real_Ico, hH, smul_eq_mul]
  simp_rw [he]
  simp [card_endpointMarks, mul_comm]

theorem endpointMarkedWindowMean_div_width {T H : ℝ} (hH : 0 < H) :
    endpointMarkedWindowMean T H / H = bgstbEndpointCount T / (T + H) := by
  rw [endpointMarkedWindowMean_eq hH.le]
  field_simp

private theorem endpointLittleO_iff_ratio :
    (bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1)) ↔
    Tendsto (fun T : ℝ => bgstbEndpointCount T / T) atTop (𝓝 0) := by
  have hne : ∀ᶠ T : ℝ in atTop, T / Real.exp 1 = 0 → bgstbEndpointCount T = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    exact fun h => ((div_pos ht (Real.exp_pos _)).ne' h).elim
  rw [isLittleO_iff_tendsto' hne]
  constructor
  · intro h
    apply (show Tendsto (fun T : ℝ => (bgstbEndpointCount T / (T / Real.exp 1)) / Real.exp 1)
        atTop (𝓝 0) from by simpa using h.div_const (Real.exp 1)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
    field_simp
  · intro h
    apply (show Tendsto (fun T : ℝ => Real.exp 1 * (bgstbEndpointCount T / T))
        atTop (𝓝 0) from by simpa using h.const_mul (Real.exp 1)).congr'
    filter_upwards with T
    change Real.exp 1 * (bgstbEndpointCount T / T) = bgstbEndpointCount T / (T / Real.exp 1)
    rw [div_div_eq_mul_div]
    ring

/-- The exact window identity gives the endpoint equivalence for every eventually
positive width bounded by a constant times T. -/
theorem endpointLittleO_iff_markedWindowMean {H : ℝ → ℝ}
    (hp : ∀ᶠ T in atTop, 0 < H T) (hw : ∃ C : ℝ, ∀ᶠ T in atTop, H T ≤ C * T) :
    (bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1)) ↔
      ((fun T => endpointMarkedWindowMean T (H T)) =o[atTop] H) := by
  rw [endpointLittleO_iff_ratio, isLittleO_iff_tendsto' (hp.mono fun _ h eq => (h.ne' eq).elim)]
  obtain ⟨C, hC⟩ := hw
  have he : (fun T => endpointMarkedWindowMean T (H T) / H T) =ᶠ[atTop]
      (fun T => bgstbEndpointCount T / (T + H T)) :=
    hp.mono fun T ht => endpointMarkedWindowMean_div_width ht
  constructor
  · intro h
    apply (show Tendsto (fun T => bgstbEndpointCount T / (T + H T)) atTop (𝓝 0) from ?_).congr'
      he.symm
    apply squeeze_zero' _ _ h
    · filter_upwards [hp, eventually_gt_atTop (0 : ℝ)] with T hp hT
      exact div_nonneg (rightInclusiveCount_nonneg _ _) (by positivity)
    · filter_upwards [hp, eventually_gt_atTop (0 : ℝ)] with T hp hT
      exact div_le_div_of_nonneg_left (rightInclusiveCount_nonneg _ _) hT (by linarith)
  · intro h
    have hh := h.congr' he
    apply squeeze_zero' _ _ (show Tendsto (fun T => (1 + C)*(bgstbEndpointCount T/(T + H T)))
        atTop (𝓝 0) from by simpa using hh.const_mul (1 + C))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact div_nonneg (rightInclusiveCount_nonneg _ _) hT.le
    · filter_upwards [hp, hC, eventually_gt_atTop (0 : ℝ)] with T hp hw hT
      have hsum : 0 < T + H T := by positivity
      rw [← mul_div_assoc, div_le_div_iff₀ hT hsum]
      have h := mul_le_mul_of_nonneg_left hw (rightInclusiveCount_nonneg T (bgstbLeftEndpoint T))
      change bgstbEndpointCount T * H T ≤ bgstbEndpointCount T * (C * T) at h
      nlinarith only [h]

/-- At one revolution, the two natural rescalings of the expected marked count
differ by the exact constant 2π. -/
theorem oneTurn_markedWindow_scaling {T u : ℝ} (ht : 1 < T) (hu : u ≠ 0) :
    (endpointMarkedWindowMean T (2 * Real.pi / |u|) / (Real.log T / |u|)) / (1 / Real.log T) =
      2 * Real.pi * (endpointMarkedWindowMean T (2 * Real.pi / |u|) / (2 * Real.pi / |u|)) := by
  have hl := (Real.log_pos ht).ne'
  have ha := (abs_pos.mpr hu).ne'
  field_simp [hl, ha, Real.pi_ne_zero]

theorem endpointLittleO_iff_oneTurn_mean_per_m {u : ℝ → ℝ}
    (hu : ∀ᶠ T in atTop, u T ≠ 0)
    (hw : ∃ C : ℝ, ∀ᶠ T in atTop, 2 * Real.pi / |u T| ≤ C * T) :
    (bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1)) ↔
      ((fun T => endpointMarkedWindowMean T (2 * Real.pi / |u T|) / (Real.log T / |u T|))
        =o[atTop] (fun T => 1 / Real.log T)) := by
  let H := fun T : ℝ => 2 * Real.pi / |u T|
  have hp : ∀ᶠ T in atTop, 0 < H T := hu.mono fun _ h =>
    div_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr h)
  rw [endpointLittleO_iff_markedWindowMean hp hw,
    isLittleO_iff_tendsto' (hp.mono fun _ h eq => (h.ne' eq).elim),
    isLittleO_iff_tendsto' (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
                               exact fun eq => ((one_div_pos.mpr (Real.log_pos hT)).ne' eq).elim)]
  have he := (hu.and (eventually_gt_atTop (1 : ℝ))).mono
    (fun T h => oneTurn_markedWindow_scaling h.2 h.1)
  have hc : 2 * Real.pi ≠ 0 := by positivity
  constructor
  · intro h
    apply (show Tendsto (fun T => 2 * Real.pi*(endpointMarkedWindowMean T (H T) / H T))
      atTop (𝓝 0) from by simpa using h.const_mul (2 * Real.pi)).congr'
    exact he.mono fun _ eq => eq.symm
  · intro h
    have hh : Tendsto (fun T => 2 * Real.pi*(endpointMarkedWindowMean T (H T) / H T))
      atTop (𝓝 0) := h.congr' he
    simpa [hc] using hh.div_const (2 * Real.pi)


/-- A shrinking one-revolution schedule automatically satisfies the width condition. -/
theorem endpointLittleO_iff_shrinking_turn {u : ℝ → ℝ}
    (hu : Tendsto (fun T => |u T|) atTop atTop) :
    (bgstbEndpointCount =o[atTop] (fun T : ℝ => T / Real.exp 1)) ↔
      ((fun T => endpointMarkedWindowMean T (2 * Real.pi / |u T|) / (Real.log T / |u T|))
        =o[atTop] (fun T => 1 / Real.log T)) := by
  apply endpointLittleO_iff_oneTurn_mean_per_m
  · exact (hu.eventually_gt_atTop 0).mono fun _ h => abs_pos.mp h
  · have hH : Tendsto (fun T => 2 * Real.pi / |u T|) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hu
    refine ⟨1, ?_⟩
    filter_upwards [hH.eventually_le_const zero_lt_one, eventually_ge_atTop (1 : ℝ)] with T h ht
    simpa using h.trans ht

end RiemannResearch.Analysis.ActualZeroOrdinate
