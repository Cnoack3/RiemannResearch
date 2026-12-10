import RiemannResearch.Probability.Wiener.BrownianMotion.Gaussian.BrownianMotion
import RiemannResearch.Analysis.ProductBrownianPassageRows

/-! # A Wiener law for the physical passage clock

The upstream continuous modification of the canonical Gaussian process gives
a probability law on whole real paths. Its increments from time −1 are standard
Brownian motion. Its extension to the left of −1 is constant and is never used
on the native comparison window [−1, 2].
-/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells

private def physicalBrownianPath (ω : ℝ≥0 → ℝ) : C(ℝ, ℝ) :=
  ⟨fun x => brownian (x + 1).toNNReal ω, (continuous_brownian ω).comp
    (show Continuous (fun x : ℝ => (x + 1).toNNReal) by fun_prop)⟩

private theorem physicalBrownianPath_measurable : Measurable physicalBrownianPath :=
  (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).2 fun t => measurable_brownian (t + 1).toNNReal

/-- Law of the time-shifted continuous Brownian realization on physical paths. -/
def physicalWienerLaw : Measure C(ℝ, ℝ) := gaussianLimit.map physicalBrownianPath

instance : IsProbabilityMeasure physicalWienerLaw :=
  Measure.isProbabilityMeasure_map physicalBrownianPath_measurable.aemeasurable

/-- The increments measured from the native left endpoint have the standard
Brownian finite-dimensional distributions and continuous paths. -/
theorem physicalWienerLaw_standard :
    IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ, ℝ)) => w ((t : ℝ) - 1) - w (-1)) physicalWienerLaw := by
  constructor
  · constructor
    intro I
    let e := fun (w : C(ℝ, ℝ)) => I.restrict (fun t : ℝ≥0 => w ((t : ℝ) - 1) - w (-1))
    have he : Measurable e := measurable_pi_lambda _ fun _ =>
      (continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable
    refine ⟨he.aemeasurable, ?_⟩
    change (gaussianLimit.map physicalBrownianPath).map e = _
    rw [Measure.map_map he physicalBrownianPath_measurable]
    calc
      _ = gaussianLimit.map (fun ω => I.restrict (brownian · ω)) := by
        apply Measure.map_congr
        filter_upwards [isBrownianReal_brownian.eval_zero_ae_eq_zero] with ω hω
        funext i
        simp [e, physicalBrownianPath, Finset.restrict, hω]
      _ = _ := (isBrownianReal_brownian.hasLaw I).map_eq
  · exact ae_of_all _ fun w =>
      (w.continuous.comp (NNReal.continuous_coe.sub continuous_const)).sub continuous_const

/-- A canonical independent Brownian row ensemble exists at every rank. -/
def nativeWienerRows (K : Set (ℝ × ℝ)) [CompactSpace K]
    [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] (n : ℕ) :
    BrownianRowsLaw K (Measure.pi (fun _ : Fin n => physicalWienerLaw)) n
      (productPassageLaw K physicalWienerLaw n) :=
  productBrownianRowsLaw K physicalWienerLaw physicalWienerLaw_standard n

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.physicalWienerLaw_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms physicalWienerLaw_standard

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
