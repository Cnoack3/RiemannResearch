import RiemannResearch.Analysis.PrimePassageUniformRate
import RiemannResearch.Analysis.PrimePassageTracyWidom
import RiemannResearch.Analysis.GUEHermiteGapDamping
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# From finite spectral estimates to the one-ordinate uniform soft edge

The source is the analytic supplement `PrimePhaseTracyWidomProof.tex`,
sections on trace norms and the full-line estimate. The assumptions below
are on finite products, convergence of each Airy coefficient and spectral
displacement. Obtaining them from the Hermite and Airy kernels is open here.
-/
noncomputable section
open Set Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.GUEHermite.SoftEdge

/-- Use a lower trace budget linear in the distance to the left of the origin.
The subtraction of one allows for finite approximation error. -/
def lowerTrace (b s : ℝ) := b * max (-s) 0 - 1

def leftCut (b : ℝ) (n : ℕ) := -((1 + Real.log n) / b)

/-- Analytic input on finite spectra only. The Hermite eigenvalues can
be padded by zeros. The Airy coefficients are the integrals of the actual
kernel determinants. Neither a limiting distribution nor a modulus of
continuity for a limiting CDF is assumed. -/
structure EdgeSpectra where
  airy : ℝ → (k : ℕ) → Fin k → ℝ
  hermite : ℕ → ℝ → (k : ℕ) → Fin k → ℝ
  airy_range : ∀ s k i, airy s k i ∈ Icc (0 : ℝ) 1
  hermite_range : ∀ n s k i, hermite n s k i ∈ Icc (0 : ℝ) 1
  hermite_gap : ∀ n s k, n ≤ k → gapProduct (hermite n s k) = gapCDF n (threshold n s)
  coefficient : ∀ s j, Tendsto (fun k => gapTerm (airy s k) j) atTop (𝓝 (airyTerm s j))
  b : ℝ
  b_pos : 0 < b
  increments : ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ, |s - t| ≤ 1 → ∀ᶠ k in atTop,
    SpectralBound (airy s k) (airy t k) (lowerTrace b s) (L * |s - t|)
  comparison : ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n : ℕ in atTop, ∀ s, leftCut b n ≤ s → ∀ᶠ k in atTop,
    SpectralBound (hermite n s k) (airy s k) (lowerTrace b s)
      (H * (n : ℝ) ^ (-2 / 3 : ℝ))

namespace EdgeSpectra
variable (e : EdgeSpectra)
include e

theorem trace_limit (s : ℝ) :
    Tendsto (fun k => ∑ i, e.airy s k i) atTop (𝓝 (-airyTerm s 1)) := by
  simpa only [gapTerm_one, neg_neg] using (e.coefficient s 1).neg

/-- No independent uniform trace hypothesis is needed. -/
theorem bounded_trace (s : ℝ) : ∃ M, ∀ k, (∑ i, e.airy s k i) ≤ M := by
  obtain ⟨M, hM⟩ := (e.trace_limit s).bddAbove_range
  exact ⟨M, fun k => hM (Set.mem_range_self k)⟩

theorem airy_summable (s : ℝ) : Summable (airyTerm s) := by
  obtain ⟨M, hM⟩ := e.bounded_trace s
  have major := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (Real.exp (2 * M))
  apply Summable.of_norm_bounded major
  intro j
  apply le_of_tendsto (e.coefficient s j).norm
  exact Eventually.of_forall fun k => gapTerm_geometric (e.airy s k)
    (fun i => (e.airy_range s k i).1) (hM k) j

theorem airy_limit (s : ℝ) :
    Tendsto (fun k => gapProduct (e.airy s k)) atTop (𝓝 (airyFredholm s)) := by
  obtain ⟨M, hM⟩ := e.bounded_trace s
  have major := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (Real.exp (2 * M))
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun k => gapTerm (e.airy s k)) major (e.coefficient s)
    (Eventually.of_forall fun k j => gapTerm_geometric (e.airy s k)
      (fun i => (e.airy_range s k i).1) (hM k) j)
  exact h.congr' (Eventually.of_forall fun k => (gapTerm_hasSum _).tsum_eq)

theorem unit_bounds (s : ℝ) : airyFredholm s ∈ Icc (0 : ℝ) 1 := by
  have h := e.airy_limit s
  constructor
  · exact ge_of_tendsto h (Eventually.of_forall fun k =>
      Finset.prod_nonneg (fun i _ => sub_nonneg.mpr (e.airy_range s k i).2))
  · exact le_of_tendsto h (Eventually.of_forall fun k =>
      Finset.prod_le_one (fun i _ => sub_nonneg.mpr (e.airy_range s k i).2)
        (fun i _ => sub_le_self _ (e.airy_range s k i).1))

theorem airy_modulus : ∃ L : ℝ, 0 ≤ L ∧
    ∀ x y, |airyFredholm x - airyFredholm y| ≤ L * |x - y| := by
  obtain ⟨L, hL, h⟩ := e.increments
  refine ⟨max 1 (Real.exp 1 * L), le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro s t
  rcases le_total |s - t| 1 with hst|hst
  · have hh := (spectral_gap_limit (e.airy_range s) (e.airy_range t)
      (e.airy_limit s) (e.airy_limit t) (h s t hst)).2
    rw [← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · have h1 : |airyFredholm s - airyFredholm t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [(e.unit_bounds s).1, (e.unit_bounds s).2,
        (e.unit_bounds t).1, (e.unit_bounds t).2]
    exact (h1.trans hst).trans (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _))

theorem moving_comparison :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n : ℕ in atTop,
      airyFredholm (leftCut e.b n) ≤ 1 / (n : ℝ) ∧ ∀ s, leftCut e.b n ≤ s →
        |gapCDF n (threshold n s) - airyFredholm s| ≤ H * (n : ℝ) ^ (-2 / 3 : ℝ) := by
  obtain ⟨H, hH, h⟩ := e.comparison
  refine ⟨Real.exp 1 * H, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hp : (0 : ℝ) < n := by exact_mod_cast hn0
  have he (s : ℝ) : Tendsto (fun k => gapProduct (e.hermite n s k)) atTop
      (𝓝 (gapCDF n (threshold n s))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (e.hermite_gap n s k hk).symm
  have hh (s : ℝ) (hs : leftCut e.b n ≤ s) :=
    spectral_gap_limit (e.hermite_range n s) (e.airy_range s) (he s) (e.airy_limit s) (hn s hs)
  constructor
  · have hcut : Real.log n ≤ lowerTrace e.b (leftCut e.b n) := by
      unfold lowerTrace leftCut
      rw [neg_neg]
      have hmul := mul_le_mul_of_nonneg_left
        (le_max_left ((1 + Real.log n) / e.b) 0) e.b_pos.le
      rw [mul_div_cancel₀ _ e.b_pos.ne'] at hmul
      linarith
    apply (hh _ le_rfl).1.trans
    exact (Real.exp_le_exp.mpr (neg_le_neg hcut)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log hp, one_div])
  · intro s hs
    rw [mul_assoc]
    exact (hh s hs).2

theorem hermite_limit (s : ℝ) :
    Tendsto (fun n : ℕ => gapCDF n (threshold n s)) atTop (𝓝 (airyFredholm s)) := by
  obtain ⟨H, _, h⟩ := e.moving_comparison
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (-s * e.b)
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul H
  rw [mul_zero] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [h, hlog] with n hn ht
  have hc : leftCut e.b n ≤ s := by
    change -s * e.b ≤ Real.log n at ht
    unfold leftCut
    rw [neg_le, le_div_iff₀ e.b_pos]
    linarith
  rw [Real.norm_eq_abs]
  simpa only [Function.comp_def, neg_div] using hn.2 s hc

/-- The scalar Airy regularity, series and moving determinant comparison
follow from the finite spectral conditions. -/
theorem toMovingEdge :
    PrimePhasePassage.SharedArray.MovingHermiteEdge airyFredholm := by
  obtain ⟨H, hH, hc⟩ := e.moving_comparison
  refine ⟨fun s => (e.airy_summable s).hasSum, fun s => (e.unit_bounds s).1,
    ?_, e.airy_modulus, leftCut e.b, H, hH, hc⟩
  intro x y hxy
  apply le_of_tendsto_of_tendsto (e.hermite_limit x) (e.hermite_limit y)
  filter_upwards with n
  rw [← all_le_probability, ← all_le_probability]
  have hle : threshold n x ≤ threshold n y :=
    add_le_add le_rfl (div_le_div_of_nonneg_right hxy (by positivity))
  exact MeasureTheory.measureReal_mono (fun z hz i => (hz i).trans hle)

/-- Recover the classical pointwise interface used by the earlier passage
and zero-resolution theorems. -/
theorem toClassicalSoftEdge : ClassicalSoftEdge airyFredholm := by
  obtain ⟨L, hL, h⟩ := e.airy_modulus
  have hl : LipschitzWith ⟨L, hL⟩ airyFredholm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact h x y
  exact ⟨hl.continuous, fun s => (e.airy_summable s).hasSum, e.hermite_limit⟩

end EdgeSpectra
end RiemannResearch.Analysis.GUEHermite.SoftEdge

namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open MeasureTheory Cells SparseCells GUEHermite.SoftEdge

/-- Spectral form of the uniform rate. No Airy CDF estimate, continuity,
or convergence of a Fredholm series is assumed separately. -/
theorem occurrenceCDF_of_edgeSpectra
    (K : Set (ℝ × ℝ)) [CompactSpace K] [MeasurableSpace C(K, ℝ)]
    [BorelSpace C(K, ℝ)] [SecondCountableTopology C(K, ℝ)] (hK : (0, 0) ∈ K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hKMT : KMTTheoremOneAt μ rewardLaw) (hGUE : WienerOriginGUE K hK)
    (e : EdgeSpectra) :
    (kolmogorovError =O[atTop] (fun T => cubicRate (rows T))) ∧
      Tendsto kolmogorovError atTop (𝓝 0) :=
  occurrenceCDF_kolmogorov K hK μ hKMT hGUE e.toMovingEdge

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.occurrenceCDF_of_edgeSpectra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms occurrenceCDF_of_edgeSpectra

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
