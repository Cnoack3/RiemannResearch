import RiemannResearch.Analysis.CubicStrongRowProduct
import RiemannResearch.Analysis.FiniteKMTKernelMoment
import RiemannResearch.Analysis.CompactAiryFiniteRankCalibration
import RiemannResearch.Analysis.PhysicalWienerPassageRows

/-! # The three native fields share the compact law constructed from Brownian ranks

The row approximation and the comparison between Brownian ranks can live on
different probability spaces. The finite-rank calibration is on the native
decreasing last-passage chart and fixes the limiting law uniquely.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
open Cells

local instance calibratedMarginalPathMeasurable : MeasurableSpace C(ℝ, ℝ) := borel _
local instance calibratedMarginalPathBorel : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

variable (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
  [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)]

/-- Only finite KMT kernels are needed on the native cubic grids. Their sample spaces
may depend on rank. A polynomial bound for the exponential moment supplies the
logarithmic shift, and the Brownian path law is supplied by the Wiener construction. -/
theorem exists_native_cubicStrongRows_of_kernel_moments
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (X G : (n : ℕ) → Ω n → Fin (3 * n^3) → ℝ)
    (hX : ∀ n, 0 < n → HasLaw (X n) (Measure.pi fun _ => rewardLaw) (μ n))
    (hG : ∀ n, 0 < n → HasLaw (G n) (Measure.pi fun _ => gaussianReal 0 1) (μ n))
    {rate A : ℝ} (hr : 0 < rate) (hA : 0 ≤ A) (a : ℕ)
    (hmom : ∀ n, 0 < n →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (rate *
        maxPartial (fun i z => X n z i) (fun i z => G n z i) ω)) ∂(μ n)) ≤
        ENNReal.ofReal (A * ((3 * n^3 : ℕ) : ℝ)^a)) :
    ∃ P : Measure CubicRowExperiments, IsProbabilityMeasure P ∧
      Nonempty (CubicStrongRows P K (cubicHaarField K .decreasing)
        (fun T => productPassageLaw K physicalWienerLaw (rows T))) :=
  exists_cubicStrongRows_of_finite_kmt K μ (div_nonneg (Nat.cast_nonneg _) hr.le) hA hr
    (fun n hn => ⟨scalarKMTRow_of_finite_kernel_moment (μ n) (pow_pos hn 3)
      (X n) (G n) (hX n hn) (hG n hn) hr hA a (hmom n hn)⟩)
    physicalWienerLaw physicalWienerLaw_standard

/-- The compact law of the canonical Wiener passage fields is determined by comparisons
between finite ranks on a common probability space. The path law is constructed in Lean. -/
theorem existsUnique_native_wiener_passage_limit
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (F : ℕ → Lp C(K, ℝ) 1 ν)
    (hF : ∀ n, (productPassageLaw K physicalWienerLaw n : Measure C(K, ℝ)) = ν.map (F n))
    {rate : ℝ} (hr : 0 < rate) (h : FiniteRankMoment F rate) :
    ∃! sheet : ProbabilityMeasure C(K, ℝ),
      CompactDOVMoment K (productPassageLaw K physicalWienerLaw) sheet :=
  existsUnique_compactDOVMoment_of_finiteRanks K _ F hF hr h

/-- No candidate sheet or field-level strong approximation is an input.
The obligations concern the scalar KMT law and comparisons between actual
finite Brownian passage fields with the specified product-row marginals. -/
theorem existsUnique_calibrated_three_marginals
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hkmt : KMTTheoremOneAt μ rewardLaw)
    (W : Measure C(ℝ, ℝ)) [IsProbabilityMeasure W]
    (hW : IsBrownianReal (fun (t : ℝ≥0) (w : C(ℝ, ℝ)) => w ((t : ℝ) - 1) - w (-1)) W)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] (F : ℕ → Lp C(K, ℝ) 1 ν)
    (hF : ∀ n, (productPassageLaw K W n : Measure C(K, ℝ)) = ν.map (F n))
    {rate : ℝ} (hr : 0 < rate) (h : FiniteRankMoment F rate) :
    ∃! sheet : ProbabilityMeasure C(K, ℝ),
      CompactDOVMoment K (productPassageLaw K W) sheet ∧
      (∀ v : View, Tendsto (fun T => sampleLaw T (observation K v .decreasing T)) atTop (𝓝 sheet)) ∧
      Tendsto (fun T => sampleLaw T (three K .decreasing T)) atTop
        (𝓝 (sheet.map (f := diagonal) (continuous_id.prodMk
          (continuous_id.prodMk continuous_id)).measurable.aemeasurable)) ∧
      Tendsto (fun T => sampleLaw T (minimum K ∘ three K .decreasing T)) atTop (𝓝 sheet) := by
  obtain ⟨sheet, hd, unique⟩ := existsUnique_compactDOVMoment_of_finiteRanks K _ F hF hr h
  obtain ⟨P, hP, ⟨s⟩⟩ := exists_cubicStrongRows_of_scalar_kmt K μ hkmt W hW
  letI := hP
  have hB := (CompactDOVMoment.weak K hd).comp cubic_schedule_limits.rows_atTop
  have hobs := orbit_and_minimum_of_strong_rows K P .decreasing _ sheet s hB
  exact ⟨sheet, ⟨hd, all_three_marginals_of_strong_rows K P .decreasing _ sheet s hB,
    hobs.2⟩, fun other ho => unique other ho.1⟩

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.existsUnique_calibrated_three_marginals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_calibrated_three_marginals

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells
