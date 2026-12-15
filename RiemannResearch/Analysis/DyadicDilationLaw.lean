import RiemannResearch.Analysis.PalmDilationInversion
import RiemannResearch.Analysis.ParetoGapJoint
import RiemannResearch.Analysis.ParetoGapCube
import RiemannResearch.Analysis.ParetoGapWasserstein
import RiemannResearch.Analysis.ParetoGapSurvival
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import RiemannResearch.Analysis.UniformLabelLimits
import RiemannResearch.Analysis.ActualOrdinatePathLaw

/-!
# The rational squared-sinc upper comparison for actual consecutive gaps

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §2, equation (6). Repeated indices implement arbitrary
nonnegative integer coefficients. No positivity or simplicity is assumed
of the actual spacings beyond their proved nonnegativity.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.ParetoGap
open ActualOrdinatePath GapCube PalmDilation
open InfiniteDyadicPrimePath (count count_atTop)

def projectedLaw {d : ℕ} (r : Fin d → ℤ) (Q : ProbabilityMeasure Path) : ProbabilityMeasure ℝ :=
  Q.map (projection_cont r (fun _ => 1)).measurable.aemeasurable

def DilationUpper (Q : ProbabilityMeasure Path) : Prop :=
  ∀ (d : ℕ) (r : Fin d → ℤ), Upper (fun T => projectedLaw r (actualLaw T)) (projectedLaw r Q)

private theorem valid_law {d : ℕ} (r : Fin d → ℤ) (Q : ProbabilityMeasure Path)
    (hp : ∀ᵐ x ∂(Q : Measure Path), nonneg x)
    (hi : Integrable (projection r (fun _ => 1)) (Q : Measure Path)) :
    Valid (projectedLaw r Q) := by
  have hx := (projection_cont r (fun _ => 1)).measurable
  unfold Valid projectedLaw
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hx.aemeasurable
    (show MeasurableSet {y : ℝ | 0 ≤ y} from measurableSet_Ici),
    integrable_map_measure measurable_id.aestronglyMeasurable hx.aemeasurable]
  exact ⟨hp.mono fun _ h => projection_nn r (fun _ => zero_le_one) h, hi⟩

private theorem mean_law {d : ℕ} (r : Fin d → ℤ) (Q : ProbabilityMeasure Path) :
    (∫ y : ℝ, y ∂(projectedLaw r Q : Measure ℝ)) =
      ∫ x, projection r (fun _ => 1) x ∂Q := by
  rw [projectedLaw, ProbabilityMeasure.toMeasure_map, integral_map (f := fun x : ℝ => x)
    (projection_cont _ _).measurable.aemeasurable (by fun_prop)]

theorem projection_upper_iff {Q : ProbabilityMeasure Path} (hq : UnitGaps Q)
    {d : ℕ} (r : Fin d → ℤ) :
    Upper (fun T => projectedLaw r (actualLaw T)) (projectedLaw r Q) ↔
      Tendsto (fun T => projectedLaw r (actualLaw T)) atTop (𝓝 (projectedLaw r Q)) := by
  refine upper_iff ?_ (valid_law r Q hq.support (hq.proj_int _ _)) ?_
  · filter_upwards [eventually_gt_atTop (1:ℝ), count_atTop.eventually_gt_atTop 0] with T ht hc
    exact valid_law r _ (actual_nn ht hc)
      (uniform_integrable hc _ _ (projection_cont _ _).measurable)
  · simp_rw [mean_law]
    have he : (∫ x, projection r (fun _ => 1) x ∂Q) = ∑ _i : Fin d, (1:ℝ) := by
      unfold projection
      rw [integral_finsetSum _ fun i _ => (hq.integrable (r i)).const_mul (1:ℝ)]
      simp only [integral_const_mul, hq.mean_one, mul_one]
    rw [he]
    apply (mean_projection r (fun _ => 1)).congr'
    filter_upwards [count_atTop.eventually_gt_atTop 0] with T hc
    rw [actualLaw, UniformLabels.integral_law _ hc _ _ (projection_cont _ _).measurable]
    rfl

private theorem lap_projected (s : List ℤ) (Q : ProbabilityMeasure Path)
    (hp : ∀ᵐ x ∂(Q : Measure Path), nonneg x) :
    (∫ y, Real.exp (-|y|) ∂projectedLaw s.get Q) = ∫ x, lap s x ∂Q := by
  rw [projectedLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (projection_cont _ _).measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [lap_projection, abs_of_nonneg (projection_nn s.get (fun _ => zero_le_one) hx)]

/-- The target can be any law on nonnegative two-sided paths with each
coordinate of mean one. No convergence of prime averages is an input. -/
theorem dilationUpper_iff_law {Q : ProbabilityMeasure Path} (hq : UnitGaps Q) :
    DilationUpper Q ↔ Tendsto actualLaw atTop (𝓝 Q) := by
  constructor
  · intro h
    have hl (s : List ℤ) : Tendsto (fun T => ∫ x, lap s x ∂actualLaw T) atTop
        (𝓝 (∫ x, lap s x ∂Q)) := by
      have hs := (projection_upper_iff hq s.get).mp (h _ _)
      let f := BoundedContinuousFunction.mkOfBound
        (⟨fun y : ℝ => Real.exp (-|y|), by fun_prop⟩ : C(ℝ, ℝ)) 1 (by
          intro x y
          change |Real.exp (-|x|) - Real.exp (-|y|)| ≤ 1
          have hb (z : ℝ) := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg z))
          rw [abs_le]
          constructor <;> linarith [hb x,hb y,Real.exp_pos (-|x|),Real.exp_pos (-|y|)])
      rw [← lap_projected s Q hq.support]
      apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hs f).congr'
      filter_upwards [eventually_gt_atTop (1:ℝ), count_atTop.eventually_gt_atTop 0] with T ht hc
      exact lap_projected s _ (actual_nn ht hc)
    apply tendsto_iff_seq_tendsto.mpr
    intro t ht
    apply tendsto_of_laplace _ hq.support (fun s => (hl s).comp ht)
    filter_upwards [ht.eventually_gt_atTop 1, (count_atTop.comp ht).eventually_gt_atTop 0]
      with n hn hc
    exact actual_nn hn hc
  · intro h d r
    exact (projection_upper_iff hq r).mpr
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (projection_cont r _))

end RiemannResearch.Analysis.ParetoGap
