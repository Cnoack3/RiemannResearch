import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleTranslation
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import RiemannResearch.Analysis.AriasRodgersHeightCondition

/-!
# The translated Poisson field on actual dyadic heights

Source: *Mellin sampling at zeta ordinates*, pp. 3–4. Translating the
height before reading the cloud gives the exact field, including both signs
and all multiplicities. Normalization of dyadic height gives an explicit
boundary cost and hence the shift limit for every fixed frequency.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open AriasRodgersHeight PoissonWindow MellinSampleTranslation

def heightSum (s : Finset Center) (T t : ℝ) :=
  ∑ q ∈ s, (actual T).value (basis q) t

theorem heightSum_measurable (s : Finset Center) (T : ℝ) : Measurable (heightSum s T) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold heightSum
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert q s h ih =>
    unfold heightSum at *
    simp only [Finset.sum_insert h]
    exact ((actual T).measurable_value (basis q)).add ih

theorem product_heights (s : Finset Center) (T t : ℝ) :
    product s ((heights T).sample t) = Real.exp (-heightSum s T t) := by
  rw [product_apply, heightSum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rfl

def heightPotential (s : Finset Center) (T t v : ℝ) :=
  heightSum s T (t + spacing T * v)

def heightHoles (s : Finset Center) (T D : ℝ) :=
  (actual T).hole (⋃ q ∈ s, Icc (loc q - D) (loc q + D))

def heightField (s : Finset Center) :=
  fieldOf heights s (heightPotential s) (heightHoles s)

theorem height_probability (s : Finset Center) :
    ∀ᶠ T in atTop, IsProbabilityMeasure ((heightField s).μ T) :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ ht => heights_probability ht

theorem height_measurableCrowd (s : Finset Center) (T K : ℝ) :
    MeasurableSet ((heightField s).crowd T K) := by
  change MeasurableSet {t | K < heightSum s T (t + spacing T * 0)}
  simp only [mul_zero, add_zero]
  exact measurableSet_lt measurable_const (heightSum_measurable s T)

theorem height_measurableHole (s : Finset Center) (T D : ℝ) :
    MeasurableSet ((heightField s).hole T D) :=
  (actual T).measurable_hole (MeasurableSet.biUnion s.countable_toSet
    (fun _ _ => measurableSet_Icc))

def heightProbe (s : Finset Center) (u T t : ℝ) :=
  Real.cos (u * Real.log (Real.exp (4 * Real.pi) + Real.exp (-heightSum s T t)))

theorem heightProbe_measurable (s : Finset Center) (u T : ℝ) : Measurable (heightProbe s u T) :=
  Real.continuous_cos.measurable.comp (measurable_const.mul
    ((measurable_const.add (heightSum_measurable s T).neg.exp).log))

theorem heightProbe_bound (s : Finset Center) (u T t : ℝ) : |heightProbe s u T t| ≤ 1 :=
  Real.abs_cos_le_one _

theorem height_shift_identity (s : Finset Center) (u : ℝ) {T : ℝ} (ht : 0 < T) :
    (heightField s).mean T u -
      (∫ t, MellinSampleDecay.shifted ((heightField s).H T t) u ∂((heightField s).μ T)) =
    mean T (heightProbe s u T) - mean T (translated (spacing T) (heightProbe s u T)) := by
  change (∫ t, Real.cos (u * Real.log (Real.exp (4 * Real.pi) +
    product s ((heights T).sample t))) ∂heightMeasure T) -
    (∫ t, translated (spacing T) (heightProbe s u T) t ∂heightMeasure T) = _
  simp only [product_heights, expected_eq_intervalMean ht,
    intervalIntegral.integral_of_le (show T ≤ 2*T by linarith), mean, heightProbe]

theorem height_shift_bound (s : Finset Center) (u : ℝ) {T : ℝ} (ht : 1 < T) :
    |(heightField s).mean T u -
      (∫ t, MellinSampleDecay.shifted ((heightField s).H T t) u ∂((heightField s).μ T))| ≤
      2 * spacing T / T := by
  have h : 0 < T := by linarith
  rw [height_shift_identity s u h, abs_sub_comm]
  exact averaged_bound (heightProbe_measurable s u T) (heightProbe_bound s u T) h
    (div_nonneg (by positivity) (Real.log_pos ht).le)

theorem height_shiftLimit (s : Finset Center) (u : ℝ) :
    Tendsto (fun T => (heightField s).mean T u -
      ∫ t, MellinSampleDecay.shifted ((heightField s).H T t) u ∂((heightField s).μ T))
      atTop (𝓝 0) := by
  apply (shift_limit (heightProbe s u) (heightProbe_measurable s u) (heightProbe_bound s u)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact (height_shift_identity s u ht).symm

end RiemannResearch.Analysis.UnitProbe.MellinSampling
