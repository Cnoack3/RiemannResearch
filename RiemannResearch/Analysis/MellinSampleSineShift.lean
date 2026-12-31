import RiemannResearch.Analysis.MellinSampleStationarity
import RiemannResearch.Analysis.MellinSampleActual
import RiemannResearch.Analysis.MellinSampleDecay
import RiemannResearch.Analysis.MellinSampleSineHole
import RiemannResearch.Analysis.UnitPoissonReadings
import RiemannResearch.Analysis.SinePoissonIntegrability
import RiemannResearch.Probability.SineProcessExistence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Translating the sine reading

Source: *Mellin sampling at zeta ordinates*, pp. 2–4. The reference
expectation is unchanged by averaging the origin over one unit.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open PoissonWindow MellinSampleTails
open RiemannResearch.Probability.OrderedPalm

def sinePotential (s : Finset Center) (x : Config) (v : ℝ) :=
  ∑ q ∈ s, ∑' i, (basis q).test (pos x i - v)

def sineField (s : Finset Center) :=
  fieldOf (fun _ => readings sineCloud ordinarySine) s (fun _ => sinePotential s)
    (fun _ => sineHole s)

theorem sinePotential_measurable (s : Finset Center) :
    Measurable (Function.uncurry (sinePotential s)) := by
  change Measurable (fun p : Config × ℝ => ∑ q ∈ s, ∑' i, (basis q).test (pos p.1 i - p.2))
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert q s h ih =>
    simp only [Finset.sum_insert h]
    apply Measurable.add _ ih
    exact Measurable.tsum fun i => (basis q).continuous.measurable.comp
      (((measurable_pos i).comp measurable_fst).sub measurable_snd)

theorem product_sine (s : Finset Center) (x : Config) :
    product s ((readings sineCloud ordinarySine).sample x) = Real.exp (-sinePotential s x 0) := by
  rw [product_apply, sinePotential, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp [readings, Cloud.value, sineCloud]

theorem sinePotential_offset (s : Finset Center) (x : Config) {v : ℝ} (hv : 0 ≤ v) :
    sinePotential s (reorigin hv x) 0 = sinePotential s x v := by
  unfold sinePotential
  apply Finset.sum_congr rfl
  intro q _
  simp only [sub_zero]
  exact (Equiv.addLeft (offsetCount v x:ℤ)).tsum_eq (fun i => (basis q).test (pos x i-v))

def sineProbe (s : Finset Center) (u : ℝ) (x : Config) (v : ℝ) :=
  Real.cos (u * Real.log (Real.exp (4*Real.pi) + Real.exp (-sinePotential s x v)))

theorem sineProbe_measurable (s : Finset Center) (u : ℝ) :
    Measurable (Function.uncurry (sineProbe s u)) :=
  Real.continuous_cos.measurable.comp (measurable_const.mul
    ((measurable_const.add (sinePotential_measurable s).neg.exp).log))

private theorem slice_zero {F : Config → ℝ → ℝ} (h : Measurable (Function.uncurry F)) :
    Measurable (fun x => F x 0) :=
  h.comp (show Measurable (fun x : Config => (x,(0:ℝ))) from
    measurable_id.prodMk measurable_const)

theorem sine_measurableCrowd (s : Finset Center) (T K : ℝ) :
    MeasurableSet ((sineField s).crowd T K) := by
  change MeasurableSet {x | K < sinePotential s x 0}
  exact measurableSet_lt measurable_const (slice_zero (sinePotential_measurable s))

set_option maxHeartbeats 600000 in
theorem sine_integral (s : Finset Center) (u : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ x, sineProbe s u x v ∂(ordinarySine : Measure Config)) =
      ∫ x, sineProbe s u x 0 ∂(ordinarySine : Measure Config) := by
  let μ : Measure Config := ordinarySine
  have hp := ordinarySine_spec.1.reorigin_preserving hv
  have hm : Measurable (fun x => sineProbe s u x 0) :=
    slice_zero (sineProbe_measurable s u)
  calc
    _ = ∫ x, sineProbe s u (reorigin hv x) 0 ∂μ := by
      simp only [sineProbe, sinePotential_offset, μ]
    _ = ∫ x, sineProbe s u x 0 ∂μ := by
      have h := integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable
        (μ := μ)
      rw [show Measure.map (reorigin hv) μ = μ from hp.map_eq] at h
      exact h.symm

theorem sine_shift_identity (s : Finset Center) (u T : ℝ) :
    (∫ x, MellinSampleDecay.shifted ((sineField s).H T x) u ∂((sineField s).μ T)) =
      (sineField s).mean T u := by
  let μ : Measure Config := ordinarySine
  have hi : Integrable (Function.uncurry (sineProbe s u))
      (μ.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    apply (integrable_const (1:ℝ)).mono' (sineProbe_measurable s u).aestronglyMeasurable
    exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  change (∫ x, ∫ v in Ioc (0:ℝ) 1, sineProbe s u x v ∂volume ∂μ) =
    (∫ x, Real.cos (u * Real.log (Real.exp (4*Real.pi) +
    product s ((readings sineCloud ordinarySine).sample x))) ∂μ)
  rw [integral_integral_swap (f := sineProbe s u) hi]
  simp only [product_sine]
  calc
    _ = ∫ _v in Ioc (0:ℝ) 1, (∫ x, sineProbe s u x 0 ∂μ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      exact fun v hv => sine_integral s u hv.1.le
    _ = _ := by simp [Real.volume_real_Ioc, sineProbe]

theorem sine_shiftLimit (s : Finset Center) (u : ℝ) :
    Tendsto (fun T => (sineField s).mean T u -
      ∫ x, MellinSampleDecay.shifted ((sineField s).H T x) u ∂((sineField s).μ T))
      atTop (𝓝 0) := by
  simp only [sine_shift_identity,sub_self]
  exact tendsto_const_nhds

end RiemannResearch.Analysis.UnitProbe.MellinSampling
