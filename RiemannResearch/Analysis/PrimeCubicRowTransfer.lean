import RiemannResearch.Analysis.PrimeOrbitMarginalTransfer
import RiemannResearch.Analysis.PassageRowCoupling

/-!
# The field-law consequence of an interpolated strong row coupling

A single specified probability space carries both row ensembles. It may carry
all heights at once; only an individual height's two marginal laws are used.
The hypotheses are expected row errors on the physical clock, with no
assumption about convergence of the zeta-zero field.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open RowCoupling (Rows)

/-- Coupling inputs for the cubic Haar and Brownian fields. These are supplied
analytically by independent KMT couplings and Brownian bridges. -/
structure CubicStrongRows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    (haar brownian : ℝ → ProbabilityMeasure C(K, ℝ)) where
  walk : (T : ℝ) → Ω → Rows (rows T)
  motion : (T : ℝ) → Ω → Rows (rows T)
  error : (T : ℝ) → Fin (rows T) → Ω → ℝ
  constant : ℝ
  measurable_walk : ∀ T, AEMeasurable (fun ω => RowCoupling.pair K (walk T ω)) μ
  measurable_motion : ∀ T, AEMeasurable (fun ω => RowCoupling.pair K (motion T ω)) μ
  laws : ∀ᶠ T : ℝ in atTop, (haar T : Measure C(K, ℝ)) =
        μ.map (fun ω => (RowCoupling.pair K (walk T ω)).2) ∧
      (brownian T : Measure C(K, ℝ)) = μ.map (fun ω => (RowCoupling.pair K (motion T ω)).2)
  bounds : ∀ᶠ T : ℝ in atTop,
      (∀ᵐ ω ∂μ, ∀ i t, t ∈ Icc (-1 : ℝ) 2 → |walk T ω i t - motion T ω i t| ≤ error T i ω) ∧
      (∀ i, Integrable (error T i) μ) ∧
      (∀ i, (∫ ω, error T i ω ∂μ) ≤ constant * Real.log (2 + (mesh T : ℝ)) / Real.sqrt (mesh T))

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
  [SecondCountableTopology C(K, ℝ)] (haar brownian : ℝ → ProbabilityMeasure C(K, ℝ))

theorem cubicStrongRows_test_bound (s : CubicStrongRows μ K haar brownian)
    {L : ℝ≥0} (f : C(K, ℝ) → ℝ) (hf : LipschitzWith L f)
    (hb : ∃ M : ℝ, ∀ x y, dist (f x) (f y) ≤ M) :
    ∀ᶠ T : ℝ in atTop,
      |(∫ x, f x ∂(haar T)) - ∫ x, f x ∂(brownian T)| ≤
        (2 * (L : ℝ) * s.constant) * brownianError (rows T) (mesh T) := by
  have hK := cubic_schedule_limits.rows_atTop.eventually (RowCoupling.eventually_endpoints K)
  have hn := cubic_schedule_limits.rows_atTop.eventually_ge_atTop 1
  obtain ⟨M,hM⟩ := hb
  let g : ℝ × C(K, ℝ) → ℝ := fun p => f p.2
  have hproj : LipschitzWith 1 (Prod.snd : ℝ × C(K, ℝ) → C(K, ℝ)) := LipschitzWith.prod_snd
  have hg : LipschitzWith L g := by
    simpa only [g, Function.comp_def, mul_one] using hf.comp hproj
  have hd : ∃ M : ℝ, ∀ x y, dist (g x) (g y) ≤ M := ⟨M,fun x y => hM x.2 y.2⟩
  filter_upwards [hK, hn, s.laws, s.bounds] with T hK hn hl he
  have ht := RowCoupling.kmt_pushforward_test K hn (μ := μ)
    (s.walk T) (s.motion T) (s.measurable_walk T) (s.measurable_motion T)
    (s.error T) hK he.1 he.2.1 he.2.2 g hg hd
  have eqn (r : Ω → Rows (rows T))
      (hm : AEMeasurable (fun ω => RowCoupling.pair K (r ω)) μ) :
      (∫ x, f x ∂(μ.map fun ω => (RowCoupling.pair K (r ω)).2)) =
        ∫ p, g p ∂(μ.map fun ω => RowCoupling.pair K (r ω)) := by
    rw [integral_map hm.snd hf.continuous.aestronglyMeasurable,
      integral_map hm hg.continuous.aestronglyMeasurable]
  rw [hl.1,hl.2,eqn _ (s.measurable_walk T),eqn _ (s.measurable_motion T)]
  exact ht

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
