import RiemannResearch.Analysis.ActualRationalJointVoid
import RiemannResearch.Analysis.MicroscopicDyadicMoments
import RiemannResearch.RH.MellinProjectionDPP
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The random-height obstruction for a finite Mellin sample

Use the physical sampling convention of Arias de Reyna and Rodgers,
https://arxiv.org/abs/2311.13441, Theorem 2(i). The same independent
uniform translation of a global finite sample pays for every window hit
from its total number of labels. The actual zero comparison below uses
the project's unconditional first and second moments. This argument does
not concern a Mellin process unfolded at a fixed center.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MellinMovingHeight
open AriasRodgersHeight MontgomeryPositiveGap VerticalDisk
open RiemannResearch.RH.Pareto.MellinFrequency

/-- An arbitrary deterministic recoding of a countable sample space misses
almost every Mellin configuration. This includes maps acting on the entire
integer tuple jointly. -/
theorem mellin_avoids_countable_image {n : ℕ} (hn : 0 < n)
    {α : Type*} [Countable α] (f : α → Fin n → ℝ) :
    mellinLaw n (Set.range f) = 0 := by
  let _ : NullSingletonClass frequencyMeasure := by
    constructor
    intro t
    simp [frequencyMeasure, Measure.smul_apply]
  let _ : NullSingletonClass (Measure.pi fun _ : Fin n => frequencyMeasure) := by
    constructor
    intro x
    rw [Measure.pi_singleton]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,hn⟩ : Fin n)) (measure_singleton _)
  rw [mellinLaw_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ ((Set.countable_range f).measure_zero _)

/-- A point at x is in the unfolded window (0,1] for these sampling heights. -/
def strip (T x : ℝ) : Set ℝ := Ico (x - 1 / unfoldingScale T) x

theorem strip_iff {T : ℝ} (hT : 1 < T) (x t : ℝ) :
    t ∈ strip T x ↔ unfoldingScale T * (x - t) ∈ Ioc (0 : ℝ) 1 := by
  have hp : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  rw [strip, mem_Ico, mem_Ioc, mul_pos_iff_of_pos_left hp, mul_comm,
    ← le_div_iff₀ hp]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- The real indicator that at least one sampled label hits the unit window. -/
def hit {n : ℕ} (T : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  min 1 (∑ i, (strip T (x i)).indicator (1 : ℝ → ℝ) t)

/-- Exact mean count with the boundary strips retained. -/
theorem count_mean {n : ℕ} {T : ℝ} (hT : 1 < T) (x : Fin n → ℝ) :
    (∫ t, ∑ i, (strip T (x i)).indicator (1 : ℝ → ℝ) t ∂heightMeasure T) =
      (∑ i, volume.real (strip T (x i) ∩ Ioo T (2*T))) / T := by
  have hp : 0 < T := zero_lt_one.trans hT
  let _ := heightMeasure_probability hp
  rw [integral_finsetSum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [strip, integral_indicator_one measurableSet_Ico, heightMeasure, measureReal_def,
      Measure.smul_apply, Measure.restrict_apply measurableSet_Ico, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
    ring
  · exact fun i _ => (integrable_const (1 : ℝ)).indicator measurableSet_Ico

theorem hit_bound {n : ℕ} {T : ℝ} (hT : 1 < T) (x : Fin n → ℝ) :
    (∫ t, hit T x t ∂heightMeasure T) ≤ (n : ℝ) / (T * unfoldingScale T) := by
  have hp : 0 < T := zero_lt_one.trans hT
  have hL : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  let _ := heightMeasure_probability hp
  have hi : Integrable (fun t => ∑ i, (strip T (x i)).indicator (1 : ℝ → ℝ) t)
      (heightMeasure T) :=
    integrable_finsetSum _ fun i _ => (integrable_const (1 : ℝ)).indicator measurableSet_Ico
  refine (integral_mono ((integrable_const (μ := heightMeasure T) (1 : ℝ)).inf hi) hi
    (fun _ => min_le_right _ _)).trans ?_
  rw [count_mean hT]
  have h (i : Fin n) : volume.real (strip T (x i) ∩ Ioo T (2*T)) ≤ 1 / unfoldingScale T := by
    have hm := measureReal_mono (μ := volume)
      (inter_subset_left (s := strip T (x i)) (t := Ioo T (2*T)))
      (by rw [strip, Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    rw [strip, Real.volume_real_Ico, sub_sub_cancel, max_eq_left (by positivity)] at hm
    exact hm
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) hp.le).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Average over a global point cloud independent of the sampling height. -/
def movingHit {n : ℕ} (T : ℝ) (μ : Measure (Fin n → ℝ)) : ℝ :=
  ∫ x, ∫ t, hit T x t ∂heightMeasure T ∂μ

/-- The iterated mean is the probability of an event for the independent
cloud and the uniform center. -/
theorem movingHit_eq_probability {n : ℕ} {T : ℝ} (hT : 1 < T)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    movingHit T μ = (μ.prod (heightMeasure T)).real
      {y | ∃ i, unfoldingScale T * (y.1 i - y.2) ∈ Ioc (0 : ℝ) 1} := by
  classical
  let _ := heightMeasure_probability (zero_lt_one.trans hT)
  let A := {y : (Fin n → ℝ) × ℝ | ∃ i, unfoldingScale T * (y.1 i - y.2) ∈ Ioc (0 : ℝ) 1}
  have ha : MeasurableSet A := by
    simp only [A, ofPred_exists]
    apply MeasurableSet.iUnion
    intro i
    exact (measurable_const.mul (((measurable_pi_apply i).comp measurable_fst).sub
      measurable_snd)) measurableSet_Ioc
  have hi : Integrable (A.indicator (1 : ((Fin n → ℝ) × ℝ) → ℝ)) (μ.prod (heightMeasure T)) :=
    (integrable_const (1 : ℝ)).indicator ha
  rw [← integral_indicator_one ha, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : (x,t) ∈ A
  · rw [indicator_of_mem h, Pi.one_apply]
    obtain ⟨i,hi⟩ := h
    unfold hit
    apply min_eq_left
    have hi' := (strip_iff hT (x i) t).mpr hi
    have hl := Finset.single_le_sum (f := fun j => (strip T (x j)).indicator (1 : ℝ → ℝ) t)
      (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) t) (Finset.mem_univ i)
    rw [indicator_of_mem hi', Pi.one_apply] at hl
    exact hl
  · rw [indicator_of_notMem h]
    have h' (i : Fin n) : t ∉ strip T (x i) := fun hi =>
      h ⟨i,(strip_iff hT (x i) t).mp hi⟩
    unfold hit
    rw [Finset.sum_eq_zero (fun i _ => indicator_of_notMem (h' i) _), min_eq_right zero_le_one]

theorem movingHit_bound {n : ℕ} {T : ℝ} (hT : 1 < T)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    0 ≤ movingHit T μ ∧ movingHit T μ ≤ (n : ℝ) / (T * unfoldingScale T) := by
  have hn (x : Fin n → ℝ) : 0 ≤ ∫ t, hit T x t ∂heightMeasure T := by
    apply integral_nonneg
    intro t
    refine le_min zero_le_one (Finset.sum_nonneg fun i _ => ?_)
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  refine ⟨integral_nonneg hn, ?_⟩
  have h := integral_mono_of_nonneg (μ := μ) (ae_of_all _ hn)
    (integrable_const ((n : ℝ) / (T * unfoldingScale T))) (ae_of_all _ (hit_bound hT))
  simpa [movingHit] using h

theorem mellin_hit_vanishes (r : ℝ → ℕ)
    (hr : Tendsto (fun T => (r T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 0)) :
    Tendsto (fun T => movingHit T (mellinLaw (r T))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT using
      (movingHit_bound hT (mellinLaw (r T))).1
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT using
      (movingHit_bound hT (mellinLaw (r T))).2

/-- Actual zeta hit probability, counting multiplicity before clipping. -/
def zeroHit (T : ℝ) : ℝ :=
  ∫ t, min 1 (translatedCount T 0 1 t : ℝ) ∂heightMeasure T

theorem zeroHit_positive : ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, c ≤ zeroHit T := by
  obtain ⟨C,hC,hb⟩ := dyadic_count_moments 0 (A := 2*Real.pi) (by positivity)
  let D := 4 * (C+1)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨1/(4*D), by positivity, ?_⟩
  have hh := translatedCount_first_intensity (a := 0) (b := 1) zero_le_one
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    hh.eventually_const_lt (show (1 : ℝ)/2 < 1-0 by norm_num)] with T hT hm
  have hp : 0 < T := by linarith
  let _ := heightMeasure_probability hp
  let X := fun t => (translatedCount T 0 1 t : ℝ)
  have hi : Integrable X (heightMeasure T) := by
    by_contra hn
    change 1/2 < ∫ t, X t ∂heightMeasure T at hm
    rw [integral_undef hn] at hm
    norm_num at hm
  have he (t : ℝ) : X t = (Ncount t (t + 2*Real.pi / Real.log T) : ℝ) := by
    simp [X, translatedCount, unfoldingScale, one_div]
  have hsq : Integrable (fun t => X t ^ 2) (heightMeasure T) := by
    have hl : 0 ≤ 2 * Real.pi / Real.log T :=
      div_nonneg (by positivity) (Real.log_nonneg (by linarith))
    have hi' := fullCount_integrable 0 hp.le (show T ≤ 2*T by linarith) hl
    rw [heightMeasure]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    simp_rw [he]
    exact (hi'.1.mono_set Ioo_subset_Ioc_self)
  have hs : (∫ t, X t ^ 2 ∂heightMeasure T) ≤ C := by
    simp_rw [he]
    exact (countMoment_iff_uniform_height 2 (2*Real.pi) C).mp hb T hT
  have hint : Integrable (fun t => min 1 (X t)) (heightMeasure T) :=
    (integrable_const (μ := heightMeasure T) (1 : ℝ)).inf hi
  have hpoint (t : ℝ) : X t ≤ D * min 1 (X t) + X t^2 / D := by
    have hx : 0 ≤ X t := Nat.cast_nonneg _
    rcases le_total 1 (X t) with h|h
    · rw [min_eq_left h, mul_one]
      have ha : X t - D ≤ X t^2 / D := by
        rw [le_div_iff₀ hd]
        nlinarith [sq_nonneg (X t-D)]
      linarith
    · rw [min_eq_right h]
      exact le_add_of_le_of_nonneg (le_mul_of_one_le_left hx (by unfold D; linarith))
        (by positivity)
  have hi' := integral_mono hi ((hint.const_mul D).add (hsq.div_const D)) hpoint
  change (∫ t, X t ∂heightMeasure T) ≤
    ∫ t, D * min 1 (X t) + X t ^ 2 / D ∂heightMeasure T at hi'
  rw [integral_add (hint.const_mul D) (hsq.div_const D), integral_const_mul,
    integral_div] at hi'
  change 1/2 < ∫ t, X t ∂heightMeasure T at hm
  have hsmall : (∫ t, X t ^ 2 ∂heightMeasure T) / D ≤ 1/4 := by
    rw [div_le_iff₀ hd]
    unfold D
    linarith
  change 1/(4*D) ≤ ∫ t, min 1 (X t) ∂heightMeasure T
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The occupancy tests separate even when the rank and the sampling law
are allowed to vary with T. In particular this applies to a prime prefix. -/
theorem moving_gap (r : ℝ → ℕ) (μ : ∀ T, Measure (Fin (r T) → ℝ))
    [∀ T, IsProbabilityMeasure (μ T)]
    (hr : Tendsto (fun T => (r T : ℝ) / (T * unfoldingScale T)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, c ≤ zeroHit T - movingHit T (μ T) := by
  obtain ⟨c,hc,hz⟩ := zeroHit_positive
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ), hz,
    hr.eventually_lt_const (half_pos hc)] with T hT ht h
  linarith only [ht, (movingHit_bound hT (μ T)).2, h]

theorem mellin_gap (r : ℝ → ℕ) (hr : ∀ᶠ T in atTop, (r T : ℝ) ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, c ≤ zeroHit T - movingHit T (mellinLaw (r T)) := by
  apply moving_gap
  have hl : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl.inv_tendsto_atTop
  · filter_upwards [eventually_gt_atTop (0 : ℝ),hl.eventually_gt_atTop 0]
      with T hT hL using by positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ),hl.eventually_gt_atTop 0,hr] with T hT hL h
    rw [div_le_iff₀ (by positivity)]
    change (r T : ℝ) ≤ (unfoldingScale T)⁻¹ * (T * unfoldingScale T)
    rw [mul_left_comm,inv_mul_cancel₀ hL.ne',mul_one]
    exact h

#print axioms mellin_gap

end RiemannResearch.Analysis.MellinMovingHeight
