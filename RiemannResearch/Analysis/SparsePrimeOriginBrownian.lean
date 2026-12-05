import RiemannResearch.Analysis.SparsePrimeOriginHaar
import RiemannResearch.Analysis.SparsePrimeCellOriginMean

/-!
# The four-cell mean criterion with Brownian inputs

The actual-to-Haar comparison for the growing unbounded test is arithmetic.
The two additional inputs here are the interpolated strong row coupling and
the limit of the Brownian origin means. In the parabolic calibration at the
origin, the latter is the analytic Tracy–Widom mean identification.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped BigOperators Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open ActualInfinitePrimeTorus ActualZeroOrdinate PrimeOrbitCosine PrimeTorusHaar

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [hμ : IsProbabilityMeasure μ]
  (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K,ℝ)] [BorelSpace C(K,ℝ)]
  [SecondCountableTopology C(K,ℝ)] (hK : (0,0) ∈ K)
  (order : RowOrder) (brownian : ℝ → ProbabilityMeasure C(K,ℝ))
  (s : CubicStrongRows μ K (cubicHaarField K order) brownian)

include μ hμ s

/-- Integrability at each sufficiently large cutoff follows from compact
torus support and the integrable row errors in the strong coupling. -/
theorem haar_brownian_origin_mean_difference_tendsto :
    Tendsto (fun T : ℝ => (∫ g : C(K,ℝ), g ⟨(0,0),hK⟩ ∂(cubicHaarField K order T : Measure C(K,ℝ))) -
      ∫ g : C(K,ℝ), g ⟨(0,0),hK⟩ ∂(brownian T : Measure C(K,ℝ))) atTop (𝓝 0) := by
  let z : K := ⟨(0,0),hK⟩
  let f : C(K,ℝ) → ℝ := fun u => u z
  have hf : Continuous f := continuous_eval_const z
  have hfl : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one,one_mul] using ContinuousMap.dist_apply_le_dist (f:=x) (g:=y) z
  let g : ℝ × C(K,ℝ) → ℝ := fun p => f p.2
  have hg : LipschitzWith 1 g := by
    simpa only [g,Function.comp_def,mul_one] using hfl.comp LipschitzWith.prod_snd
  have hcompact := cubic_schedule_limits.rows_atTop.eventually (RowCoupling.eventually_endpoints K)
  have hz := cubic_schedule_limits.coupling.const_mul (2*s.constant)
  simp only [mul_zero] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [hcompact, cubic_schedule_limits.rows_atTop.eventually_ge_atTop 1,
    s.laws, s.bounds] with T hgeom hn hl he
  let w := s.walk T
  let v := s.motion T
  let W := fun ω => RowCoupling.pair K (w ω)
  let V := fun ω => RowCoupling.pair K (v ω)
  have hW : AEMeasurable W μ := s.measurable_walk T
  have hV : AEMeasurable V μ := s.measurable_motion T
  let F := Cells.torusField K (rows T) (mesh T) order
  let P := firstPrimes (dimension (rows T) (mesh T))
  have hct : Continuous (f ∘ F) := hf.comp F.continuous
  have hi : Integrable f ((cubicHaarField K order T):Measure C(K,ℝ)) := by
    change Integrable f ((haar P).map F)
    apply (integrable_map_measure hf.aestronglyMeasurable F.continuous.aemeasurable).mpr
    exact hct.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hl.1] at hi
  have hw : Integrable (fun ω => g (W ω)) μ :=
    (integrable_map_measure hf.aestronglyMeasurable hW.snd).mp hi
  let c := 2*(rows T:ℝ)^(1/6:ℝ)
  have hsum := (integrable_finsetSum Finset.univ (fun i _ => he.2.1 i)).const_mul c
  have hD : Integrable (fun ω => g (V ω)-g (W ω)) μ := by
    apply hsum.mono' ((hg.continuous.measurable.comp_aemeasurable hV).aestronglyMeasurable.sub
      (hg.continuous.measurable.comp_aemeasurable hW).aestronglyMeasurable)
    filter_upwards [he.1] with ω hω
    change ‖g (V ω) - g (W ω)‖ ≤ c * ∑ i, s.error T i ω
    rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
    exact (by simpa only [NNReal.coe_one, one_mul] using hg.dist_le_mul (W ω) (V ω) :
      dist (g (W ω)) (g (V ω)) ≤ dist (W ω) (V ω)).trans
      (RowCoupling.pair_dist_le K hn _ _ _ hgeom hω)
  have hv : Integrable (fun ω => g (V ω)) μ := by
    have hiV : Integrable (fun ω => (g (V ω)-g (W ω)) + g (W ω)) μ := hD.add hw
    simpa only [sub_add_cancel] using hiV
  have hrow := (RowCoupling.integral_pair_test_le K hn w v (s.error T) hgeom he.1 he.2.1 g hg
    hw hv).trans (RowCoupling.kmt_row_budget hn 1 _ he.2.2)
  change ‖(∫ u : C(K,ℝ), f u ∂(cubicHaarField K order T : Measure C(K,ℝ))) -
    ∫ u : C(K,ℝ), f u ∂(brownian T : Measure C(K,ℝ))‖ ≤ _
  rw [Real.norm_eq_abs,hl.1,hl.2, integral_map hW.snd hf.aestronglyMeasurable,
    integral_map hV.snd hf.aestronglyMeasurable]
  simpa only [NNReal.coe_one,mul_one] using hrow

/-- The unbounded origin mean criterion has only the classical strong-row
coupling and Brownian mean limit as analytic inputs. In particular neither
input is a first-moment assertion about zeta zeros. -/
theorem centeredOrigin_limit_iff_RH_of_brownian_mean (q : ℝ)
    (hBrown : Tendsto (fun T : ℝ => ∫ g : C(K,ℝ), g ⟨(0,0),hK⟩ ∂(brownian T : Measure C(K,ℝ))) atTop (𝓝 q))
    (v : View) (hv : v ≠ .orbit) :
    Tendsto (fun T => prefixMean T (centeredOrigin v order T)) atTop (𝓝 q) ↔ RiemannHypothesis := by
  apply centeredOrigin_mean_limit_iff_RH v hv order q
  have hH := original_origin_haar_mean_difference_tendsto K hK order
  have hB := haar_brownian_origin_mean_difference_tendsto μ K hK order brownian s
  have hsum := hH.add (hB.add hBrown)
  simp only [sub_add_cancel,zero_add] at hsum
  apply hsum.congr'
  filter_upwards [eventually_count_pos] with T hN
  let z : K := ⟨(0,0),hK⟩
  let f : C(K,ℝ) → ℝ := fun u => u z
  have he := integral_sampleLaw (E:=C(K,ℝ)) T hN (observation K .orbit order T) f (continuous_eval_const z)
  rw [prefixMean, realSum_eq_copies]
  exact he

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
