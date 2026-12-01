import RiemannResearch.Analysis.SharedPrimeArrayPassage
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The field marginal of actual prime passage

On the atlas's cubic schedule the endpoint field has two comparison errors.
The Brownian input concerns only the two-endpoint field. A Gaussian scalar
and its independence from the field play no role here. The analytic
identification uses Dauvergne, Ortmann and Virág, Theorem 1.3
(https://arxiv.org/pdf/1812.00309), in the decreasing row convention.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray

theorem cubic_schedule_limits : ScheduleLimits rows mesh := by
  simpa only [rows, mesh, powerMesh_three] using
    (power_schedule (α := 1/5) (β := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- Eventual comparisons on the field alone, with the actual cubic error rates. -/
def OrbitFieldComparisons (order : RowOrder)
    (haar brownian : ℝ → ProbabilityMeasure C(K, ℝ)) : Prop :=
  ∀ f : C(K, ℝ) → ℝ, (∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M) →
    (∃ L, LipschitzWith L f) → ∃ c : ℝ, ∀ᶠ T : ℝ in atTop,
      |(∫ x, f x ∂(sampleLaw T (observation K .orbit order T))) - ∫ x, f x ∂(haar T)| ≤
        c * (fejerError (rows T) (mesh T) + modeError (rows T) (mesh T) T) ∧
      |(∫ x, f x ∂(haar T)) - ∫ x, f x ∂(brownian T)| ≤ c * brownianError (rows T) (mesh T)

/-- Two quantitative comparisons and the compact Brownian limit discharge the
orbit-marginal premise used by the shared-array theorems. -/
theorem orbit_marginal_of_field_comparisons (order : RowOrder)
    (haar brownian : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (hcompare : OrbitFieldComparisons K order haar brownian)
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => (jointLaw K (rows T) (mesh T) T order).map measurable_snd.aemeasurable)
      atTop (𝓝 sheet) := by
  simp_rw [← orbit_sampleLaw K order]
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hb hl
  have hi := tendsto_iff_forall_lipschitz_integral_tendsto.mp hBrownian f hb hl
  obtain ⟨c,hc⟩ := hcompare f hb hl
  have hs := cubic_schedule_limits
  have hz := ((hs.smoothing.add hs.modes).const_mul c).add (hs.coupling.const_mul c)
  simp only [add_zero,mul_zero] at hz
  have hd : Tendsto (fun T => (∫ x, f x ∂(sampleLaw T (observation K .orbit order T))) -
      ∫ x, f x ∂(brownian T)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [hc] with T hT
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨h₀,h₁⟩ := hT
    constructor <;> linarith [(abs_le.mp h₀).1,(abs_le.mp h₀).2,
      (abs_le.mp h₁).1,(abs_le.mp h₁).2]
  simpa only [sub_add_cancel, zero_add] using hd.add hi

/-- The actual three-view minimum inherits the named Brownian limit using the
field comparisons and no separate hypothesis on the zeta orbit marginal. -/
theorem minimum_of_field_comparisons (order : RowOrder)
    (haar brownian : ℝ → ProbabilityMeasure C(K, ℝ)) (sheet : ProbabilityMeasure C(K, ℝ))
    (hcompare : OrbitFieldComparisons K order haar brownian)
    (hBrownian : Tendsto brownian atTop (𝓝 sheet)) :
    Tendsto (fun T => sampleLaw T (minimum K ∘ three K order T)) atTop (𝓝 sheet) :=
  minimum_tendsto_sheet K order sheet
    (orbit_marginal_of_field_comparisons K order haar brownian sheet hcompare hBrownian)

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
