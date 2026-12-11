import RiemannResearch.Analysis.PrimeOrbitCovarianceError
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Operator-norm FMZ response of the actual prime orbit

Source: user-provided spectral perturbation question. We first work in count
normalization so that the arithmetic error and the change of scale stay separate.
-/
noncomputable section
open Filter MeasureTheory Zeta23 Module.End
open scoped Topology BigOperators InnerProductSpace ComplexConjugate
namespace RiemannResearch.Analysis.PrimeOrbitCovariance
open ActualInfinitePrimeTorus ActualZeroOrdinate CompactCharacter CompactGaugeOrbitLaw
open Z07EmpiricalFMZ SquareSummableSynthesis CompactGaugeOrbit HilbertNuclear

local instance spectralResponseMeasurable : MeasurableSpace PrimeTorus := borel _
local instance spectralResponseBorel : BorelSpace PrimeTorus := ⟨rfl⟩

abbrev unitVec (i : Index) : HilbertSpace := lp.single 2 i 1
def mass (h : HilbertSpace) (i : Index) : ℝ := ‖h i‖ ^ 2
abbrev haarOp (h : HilbertSpace) := covariance h primeHaar
abbrev actual (h : HilbertSpace) (T : ℝ) := covariance h (empiricalProbability T)

@[simp] theorem unitVec_inner (i : Index) (x : HilbertSpace) :
    ⟪unitVec i, x⟫_ℂ = x i := by
  simp [unitVec, lp.inner_single_left, RCLike.inner_apply]

@[simp] theorem unitVec_norm (i : Index) : ‖unitVec i‖ = 1 := by
  rw [unitVec, lp.norm_single (by norm_num), norm_one]

theorem covariance_diagonal (h : HilbertSpace) (μ : ProbabilityMeasure PrimeTorus) (i : Index) :
    covariance h μ (unitVec i) i = (mass h i : ℂ) := by
  have he : character (entryWord i i) = 1 := by
    apply character_one_of_frequency_zero
    rw [entryWord, wordFrequency_append, wordFrequency_neg, add_neg_cancel]
  rw [unitVec, covariance_entry, he]
  simp [mass, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem covariance_symm (h : HilbertSpace) (μ : ProbabilityMeasure PrimeTorus) :
    (covariance h μ).IsSymmetric := by
  intro x y
  change ⟪covariance h μ x, y⟫_ℂ = ⟪x, covariance h μ y⟫_ℂ
  rw [← inner_conj_symm, covariance_pairing, covariance_pairing, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]

theorem haar_unit (h : HilbertSpace) (j : Index) :
    haarOp h (unitVec j) = (mass h j : ℂ) • unitVec j := by
  ext i
  change haarOp h (unitVec j) i = (mass h j : ℂ) * unitVec j i
  by_cases hij : i = j
  · subst i
    rw [haarOp, covariance_diagonal]
    simp [unitVec]
  simp [haarOp, unitVec, haar_covariance_entry, hij, lp.coeFn_single]

theorem haar_apply (h x : HilbertSpace) (j : Index) :
    haarOp h x j = (mass h j : ℂ) * x j := by
  have ha : ⟪haarOp h (unitVec j), x⟫_ℂ = ⟪unitVec j, haarOp h x⟫_ℂ :=
    covariance_symm h primeHaar _ _
  rw [← unitVec_inner, ← ha, haar_unit, inner_smul_left, unitVec_inner]
  simp


theorem compact_outer (x : HilbertSpace) :
    IsCompactOperator (rankOne x x : Operator) := by
  exact (isCompactOperator_of_locallyCompactSpace_rng
    ((ContinuousLinearMap.id ℂ ℂ).smulRight x)).comp_clm (innerSL ℂ x)

theorem compact_actual (h : HilbertSpace) {T : ℝ} (hn : 0 < Ncount 0 T) :
    IsCompactOperator (actual h T) := by
  rw [actual, covariance_eq_sample h T hn]
  exact (compactOperator (RingHom.id ℂ) HilbertSpace HilbertSpace).sum_mem
    fun c _ => compact_outer _

theorem compact_haar (h : HilbertSpace) : IsCompactOperator (haarOp h) := by
  apply isCompactOperator_of_tendsto (haar_expansion h)
  exact Eventually.of_forall fun s =>
    (compactOperator (RingHom.id ℂ) HilbertSpace HilbertSpace).sum_mem fun c _ => compact_outer _

theorem op_bound {A : Operator} (ha : A.IsSymmetric) (m : Index × Index → ℝ)
    (hm : Summable m) (hn : ∀ ij, 0 ≤ m ij) (b : ℝ) (hb : 0 ≤ b)
    (he : ∀ i j, ‖A (unitVec i) j‖ ^ 2 ≤ b ^ 2 * m (i, j)) :
    ‖A‖ ≤ b * Real.sqrt (∑' ij, m ij) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [SampledGauge.norm_sq_eq_tsum, mul_pow, mul_pow, Real.sq_sqrt (tsum_nonneg hn),
    hm.tsum_prod, ← tsum_mul_left, ← tsum_mul_right]
  refine (SampledGauge.summable_norm_sq _).tsum_le_tsum ?_ ((hm.prod.mul_left _).mul_right _)
  intro i
  have hi := (SampledGauge.summable_norm_sq (A (unitVec i))).tsum_le_tsum (he i)
    ((hm.prod_factor i).mul_left (b ^ 2))
  rw [← SampledGauge.norm_sq_eq_tsum, tsum_mul_left] at hi
  have hax : ⟪A (unitVec i), x⟫_ℂ = ⟪unitVec i, A x⟫_ℂ := ha _ _
  rw [← unitVec_inner, ← hax]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hi (sq_nonneg _))

def countOp (h : HilbertSpace) (T : ℝ) : Operator :=
  (((Ncount 0 T : ℝ) / T : ℝ) : ℂ) • (actual h T - haarOp h)

def logOp (h : HilbertSpace) (T : ℝ) : Operator :=
  (Real.log T : ℂ) • (actual h T - haarOp h)

theorem count_symm (h : HilbertSpace) (T : ℝ) : (countOp h T).IsSymmetric := by
  exact LinearMap.IsSymmetric.smul (c := (((Ncount 0 T : ℝ) / T : ℝ) : ℂ))
    (by simp) ((covariance_symm h _).sub (covariance_symm h _))

theorem count_difference (h : HilbertSpace) (hs : Summable (weightedEntryMass h)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ᶠ S : ℝ in atTop,
      ‖countOp h T - countOp h S‖ ≤
        (|K * horizontalLogRate T| + |K * horizontalLogRate S|) *
          Real.sqrt (∑' ij, weightedEntryMass h ij) := by
  obtain ⟨K,hK,hb⟩ := eventually_centeredRationalOrdinate_remainder_loglog
  refine ⟨K,hK,?_⟩
  filter_upwards [hb,eventually_count_pos] with T ht nt
  filter_upwards [hb,eventually_count_pos] with S hu ns
  rw [← (Equiv.prodComm Index Index).tsum_eq (weightedEntryMass h)]
  apply op_bound (show (countOp h T - countOp h S).IsSymmetric by
    exact (count_symm h T).sub (count_symm h S))
    (fun ij => weightedEntryMass h ij.swap)
    (hs.comp_injective (Equiv.prodComm Index Index).injective) (fun ij => sq_nonneg _) _
    (by positivity)
  intro i j
  let w := entryWord j i
  have eff : (countOp h T - countOp h S) (unitVec i) j =
      (h j * star (h i)) * (wordRemainder T w - wordRemainder S w) := by
    rw [mul_sub, ← scaledEntryError_eq h nt, ← scaledEntryError_eq h ns]
    simp [scaledEntryError, countOp, actual, haarOp, unitVec]
    rfl
  have bh := (norm_sub_le (wordRemainder T w) (wordRemainder S w)).trans
    (add_le_add ((ht _ _ (wordNumerator_one_le w) (wordDenominator_one_le w)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)))
      ((hu _ _ (wordNumerator_one_le w) (wordDenominator_one_le w)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))))
  rw [eff, norm_mul]
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left bh (norm_nonneg _)) 2).trans
  dsimp only [weightedEntryMass, w, Prod.swap, wordWeight]
  exact le_of_eq (by ring)

theorem count_limit (h : HilbertSpace) (hs : Summable (weightedEntryMass h)) :
    ∃ C : Operator, Tendsto (countOp h) atTop (𝓝 C) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
        ‖countOp h T - C‖ ≤ |K * horizontalLogRate T| *
          Real.sqrt (∑' ij, weightedEntryMass h ij) := by
  obtain ⟨K,hK,hb⟩ := count_difference h hs
  let f (t : ℝ) := |K * horizontalLogRate t|
  let M := Real.sqrt (∑' ij, weightedEntryMass h ij)
  have hf : Tendsto f atTop (𝓝 0) := by
    simpa only [f, mul_zero, abs_zero] using (horizontalLogRate_tendsto_zero.const_mul K).abs
  have hg : Tendsto (fun t => f t * M) atTop (𝓝 0) := by simpa using hf.mul_const M
  have hc : Cauchy (Filter.map (countOp h) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    have hq := hg.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
    let s := {x : Operator | ∀ᶠ t in atTop, dist x (countOp h t) < ε / 2}
    have hm : s ∈ map (countOp h) atTop := by
      change ∀ᶠ t in atTop, ∀ᶠ u in atTop, dist (countOp h t) (countOp h u) < ε / 2
      filter_upwards [hb,hq] with t ht h1
      filter_upwards [ht,hq] with u hu h2
      rw [dist_eq_norm]
      apply lt_of_le_of_lt hu
      change (f t + f u) * M < ε / 2
      rw [add_mul]
      linarith
    refine ⟨s,hm,fun x hx y hy => ?_⟩
    obtain ⟨t,hx',hy'⟩ := (Filter.Eventually.and hx hy).exists
    exact (dist_triangle_right x y (countOp h t)).trans_lt (by linarith)
  obtain ⟨C,hC⟩ := CompleteSpace.complete hc
  change Tendsto (countOp h) atTop (𝓝 C) at hC
  refine ⟨C,hC,K,hK,?_⟩
  filter_upwards [hb] with t ht
  have ht' := ((tendsto_const_nhds (x := f t)).add hf).mul_const M
  rw [add_zero] at ht'
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hC).norm ht' ht

def scale (T : ℝ) := T * Real.log T / (Ncount 0 T : ℝ)

theorem logOp_eq (h : HilbertSpace) {T : ℝ} (ht : 0 < T) (hn : 0 < Ncount 0 T) :
    logOp h T = (scale T : ℂ) • countOp h T := by
  unfold logOp countOp scale
  rw [smul_smul, ← Complex.ofReal_mul]
  congr 2
  have hn' : (Ncount 0 T : ℝ) ≠ 0 := by positivity
  field_simp

theorem exists_response (h : HilbertSpace) (hs : Summable (weightedEntryMass h)) :
    ∃ B : Operator, Tendsto (logOp h) atTop (𝓝 B) ∧
      ∃ C : Operator, B = ((2 * Real.pi : ℝ) : ℂ) • C ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop,
        ‖logOp h T - B‖ ≤ |scale T| * (|K * horizontalLogRate T| *
          Real.sqrt (∑' ij, weightedEntryMass h ij)) + |scale T - 2 * Real.pi| * ‖C‖ := by
  obtain ⟨C,hC,K,hK,hb⟩ := count_limit h hs
  refine ⟨((2 * Real.pi : ℝ) : ℂ) • C,?_,C,rfl,K,hK,?_⟩
  · apply (((Complex.continuous_ofReal.tendsto _).comp height_log_div_count).smul hC).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_count_pos] with T ht hn
    exact (logOp_eq h ht hn).symm
  filter_upwards [hb,eventually_gt_atTop (0 : ℝ), eventually_count_pos] with T hT ht hn
  rw [logOp_eq h ht hn, show (scale T : ℂ) • countOp h T - ((2 * Real.pi : ℝ) : ℂ) • C =
    (scale T : ℂ) • (countOp h T - C) + ((scale T - 2 * Real.pi : ℝ) : ℂ) • C by
      rw [Complex.ofReal_sub, sub_smul, smul_sub]; abel]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left hT (abs_nonneg _)) le_rfl

variable {h : HilbertSpace} {B : Operator}

theorem tendsto_apply {f : ℝ → Operator} (hf : Tendsto f atTop (𝓝 B)) (x : HilbertSpace) :
    Tendsto (fun t => f t x) atTop (𝓝 (B x)) :=
  ((ContinuousLinearMap.apply ℂ HilbertSpace x : Operator →L[ℂ] HilbertSpace).continuous.tendsto
    B).comp hf

theorem response_entry (hc : Tendsto (logOp h) atTop (𝓝 B)) (i j : Index) :
    B (unitVec j) i = (h i * star (h j)) * blockResponse i.1 j.1 i.2 j.2 := by
  have hl := (lp.evalCLM ℂ (fun _ : Index => ℂ) 2 i).continuous.continuousAt.tendsto.comp
    (tendsto_apply hc (unitVec j))
  rw [← scaled_entry_coefficient]
  exact tendsto_nhds_unique hl (log_scaled_covariance_entry h i j)

/-- Uniqueness against any operator assembled from the explicit block entries. -/
theorem response_eq_of_entries (hc : Tendsto (logOp h) atTop (𝓝 B)) {A : Operator}
    (ha : ∀ i j, A (unitVec j) i =
      (h i * star (h j)) * blockResponse i.1 j.1 i.2 j.2) : B = A := by
  apply ext_single
  intro j
  ext i
  exact (response_entry hc i j).trans (ha i j).symm

theorem response_symm (hc : Tendsto (logOp h) atTop (𝓝 B)) : B.IsSymmetric := by
  intro x y
  apply tendsto_nhds_unique ((tendsto_apply hc x).inner
    (𝕜 := ℂ) (tendsto_const_nhds (x := y)))
  apply (tendsto_const_nhds.inner (tendsto_apply hc y)).congr'
  filter_upwards with T
  exact (LinearMap.IsSymmetric.smul (c := (Real.log T : ℂ)) (by simp)
    ((covariance_symm h (empiricalProbability T)).sub (covariance_symm h primeHaar)) x y).symm

theorem response_compact (hc : Tendsto (logOp h) atTop (𝓝 B)) : IsCompactOperator B := by
  apply isCompactOperator_of_tendsto hc
  filter_upwards [eventually_count_pos] with T ht
  exact ((compact_actual h ht).sub (compact_haar h)).smul (Real.log T : ℂ)

end RiemannResearch.Analysis.PrimeOrbitCovariance
