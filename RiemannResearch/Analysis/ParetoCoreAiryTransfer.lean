import RiemannResearch.Analysis.ParetoCorePassage
import RiemannResearch.Analysis.ParetoCoreMarkedPassage
import RiemannResearch.Analysis.ActualPrimeFieldAiryTransfer
import RiemannResearch.Analysis.PrimeCubicRowTransfer
import RiemannResearch.Analysis.PrimePhaseDirectedPassage
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Brownian/Airy transport for the exactly recovered Pareto core field

Source: the exact finite prime reconstruction and the project's native
prime-passage transfer. The Brownian identification is the classical result
of Dauvergne--Ortmann--Virág, Theorem 1.3,
https://arxiv.org/abs/1812.00309. The theorem below retains the strong-row
coupling and compact Brownian limit as explicit inputs. It neither obtains
Brownian independence from Gram orthogonality nor identifies DPP particles
with zeta zeros. Positive occupations may vary with height because recovery
is exact at every finite height.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
open SharedArray

variable (K : Set (ℝ × ℝ)) [CompactSpace K]
  [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- The exact recovered field has the same cubic weak limit under the
existing row coupling and compact Brownian last-passage limit. -/
theorem coreFieldLaw_tendsto_of_strong_rows (θ : ℝ → ℕ → ℝ)
    (hθ : ∀ T j, 0 < θ T j) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (order : RowOrder)
    (brownian : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => (coreJointLaw K (θ T) (rows T) (mesh T) T order).map
      measurable_snd.aemeasurable) atTop (𝓝 sheet) := by
  have he : (fun T => (coreJointLaw K (θ T) (rows T) (mesh T) T order).map
      measurable_snd.aemeasurable) =
      (fun T => (jointLaw K (rows T) (mesh T) T order).map
        measurable_snd.aemeasurable) := by
    funext T
    rw [coreJointLaw_eq K (θ T) (hθ T)]
  rw [he]
  exact (orbit_and_minimum_of_strong_rows K μ order brownian sheet s hBrownian).1

/-- The entire recovered scalar/field pair retains the native Gaussian-times-
sheet limit under the same schedule and the same three joint comparisons. -/
theorem coreJointLaw_tendsto_product_of_schedule (θ : ℝ → ℕ → ℝ)
    (hθ : ∀ T j, 0 < θ T j) {order : RowOrder} (rows mesh : ℝ → ℕ)
    (haar brownian : ℝ → ProbabilityMeasure (ℝ × C(K, ℝ)))
    (residual : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (hs : ScheduleLimits rows mesh)
    (hfield : Tendsto (fun T => (brownian T).map measurable_snd.aemeasurable)
      atTop (𝓝 sheet))
    (hcompare : JointComparisons K rows mesh haar brownian residual
      (comparisonErrors rows mesh) order) :
    Tendsto (fun T => coreJointLaw K (θ T) (rows T) (mesh T) T order) atTop
      (𝓝 (ProbabilityMeasure.prod
        (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) sheet)) := by
  have he : (fun T => coreJointLaw K (θ T) (rows T) (mesh T) T order) =
      (fun T => jointLaw K (rows T) (mesh T) T order) := by
    funext T
    exact coreJointLaw_eq K (θ T) (hθ T) (rows T) (mesh T) T order
  rw [he]
  exact jointLaw_tendsto_product_of_schedule K rows mesh haar brownian residual sheet
    hs hfield hcompare

/-- The three recovered fields retain one shared sheet in the limit; their
finite signed horizontal-mark differences are the original ones. -/
theorem coreThree_tendsto_diagonal_of_strong_rows (θ : ℝ → ℕ → ℝ)
    (hθ : ∀ T j, 0 < θ T j) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (order : RowOrder)
    (brownian : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (s : CubicStrongRows μ K (cubicHaarField K order) brownian)
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (coreThree K (θ T) order T)) atTop
      (𝓝 (sheet.map (f := diagonal) (continuous_id.prodMk
        (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) := by
  have he : (fun T => sampleLaw T (coreThree K (θ T) order T)) =
      (fun T => sampleLaw T (three K order T)) := by
    funext T
    exact coreThreeLaw_eq K (θ T) (hθ T) order T
  rw [he]
  exact (orbit_and_minimum_of_strong_rows K μ order brownian sheet s hBrownian).2.1

end RiemannResearch.Analysis.PrimePhasePassage.ParetoCore
