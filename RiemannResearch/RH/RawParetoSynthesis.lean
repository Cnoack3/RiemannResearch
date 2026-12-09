import RiemannResearch.RH.GramHardyBounds
import RiemannResearch.RH.GramResidueRecovery
import RiemannResearch.Analysis.PartialCoefficientGramInverse
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Algebra.BigOperators.Intervals

/-!
# A bounded injective synthesis operator for the infinite raw Pareto dictionary

The coefficient index is conductor minus two. Output is represented in the
project's real, counting-coordinate model of the weighted physical Hilbert
space. First take the column limit for each finite set of fixed rows.
-/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace RiemannResearch.RH.Pareto.RawParetoSynthesis
open RawResidueBounds CoefficientStabilization RiemannResearch.GramResidueRecovery

private theorem positive_sum (f : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, f m) = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega), Finset.sum_range_succ, ih]

private theorem skip_first (f : ℕ → ℝ) (h1 : f 1 = 0) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 (n + 1), f m) = ∑ k ∈ Finset.range n, f (k + 2) := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ (n + 1) + 1 by omega), Finset.sum_range_succ, ih]

private def outputRow (x : ThresholdHilbert) (k : ℕ) : ℝ :=
  Real.sqrt (paretoWeight k) * residueSynthesis (fun j => x j) (k + 1)

private def partialRow (x : ThresholdHilbert) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, x j * rawMatrix (k + 1) (j + 2)

private theorem matrix_eq_atom (k j : ℕ) :
    rawMatrix (k + 1) (j + 2) = residueAtom j k := by
  simp only [rawMatrix, dif_pos (show 0 < j + 2 by omega),
    if_pos (show 0 < k + 1 by omega), Nat.add_sub_cancel] <;> rfl

private theorem row_series (x : ThresholdHilbert) (k : ℕ) :
    HasSum (fun j => x j * rawMatrix (k + 1) (j + 2)) (outputRow x k) := by
  have hs : Summable (fun j => ‖x j‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hilbert_coordinate_square_summable x
  have ha := raw_row_hasSum (fun j => x j)
    (summable_slope_of_square (fun j => x j) hs) (k + 1)
  have hc : HasSum (fun j => x j * rawResidue ℝ j (k + 1))
      (residueSynthesis (fun j => x j) (k + 1)) := ha.summable.hasSum
  have hfun : (fun j => x j * rawMatrix (k + 1) (j + 2)) =
      (fun j => Real.sqrt (paretoWeight k) * (x j * rawResidue ℝ j (k + 1))) := by
    funext j
    rw [matrix_eq_atom]
    change x j * normalizedResidueHilbert (j + 2) _ k = _
    rw [column_coordinate_formula]
    unfold rawResidue
    ring
  rw [hfun]
  exact HasSum.mul_left (Real.sqrt (paretoWeight k)) hc

private theorem finite_section_bounded (x : ThresholdHilbert) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), partialRow x n k ^ 2) ≤ 16 * ‖x‖ ^ 2 := by
  let a := fun d : ℕ => if 2 ≤ d then x (d - 2) else 0
  have ha1 : a 1 = 0 := by simp [a]
  have hasucc (j : ℕ) : a (j + 2) = x j := by simp [a, show 2 ≤ j + 2 by omega]
  have hinner (k : ℕ) :
      (∑ d ∈ Finset.Icc 1 (n + 1), a d * rawMatrix (k + 1) d) = partialRow x n k := by
    rw [skip_first (fun d => a d * rawMatrix (k + 1) d) (by simp [ha1])]
    simp only [hasucc, partialRow]
  have hsquare : (∑ d ∈ Finset.Icc 1 (n + 1), a d ^ 2) =
      ∑ j ∈ Finset.range n, x j ^ 2 := by
    rw [skip_first (fun d => a d ^ 2) (by simp [ha1])]
    simp only [hasucc]
  have h := finite_raw_synthesis_energy a (n + 1)
  rw [positive_sum, hsquare] at h
  simp only [hinner] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [hilbert_norm_sq]
  exact (hilbert_coordinate_square_summable x).sum_le_tsum _ (fun _ _ => sq_nonneg _)

private theorem prefix_energy_bounded (x : ThresholdHilbert) (K : ℕ) :
    (∑ k ∈ Finset.range K, outputRow x k ^ 2) ≤ 16 * ‖x‖ ^ 2 := by
  have ht : Tendsto (fun n => ∑ k ∈ Finset.range K, partialRow x n k ^ 2)
      atTop (𝓝 (∑ k ∈ Finset.range K, outputRow x k ^ 2)) := by
    apply tendsto_finsetSum
    intro k _
    exact (row_series x k).tendsto_sum_nat.pow 2
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop K] with n hn
  apply le_trans _ (finite_section_bounded x n)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (by omega)
  · intro k _ _
    exact sq_nonneg _

private theorem output_summable (x : ThresholdHilbert) :
    Summable (fun k => outputRow x k ^ 2) :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) (prefix_energy_bounded x)

private def rawLp (x : ThresholdHilbert) : ThresholdHilbert :=
  ⟨outputRow x, by
    apply (memℓp_gen_iff (show 0 < (2 : ENNReal).toReal by norm_num)).2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      using output_summable x⟩

private def rawLinear : ThresholdHilbert →ₗ[ℝ] ThresholdHilbert where
  toFun := rawLp
  map_add' x y := by
    apply Subtype.ext
    funext k
    change outputRow (x + y) k = outputRow x k + outputRow y k
    apply (row_series (x + y) k).unique
    simpa only [lp.coeFn_add, Pi.add_apply, add_mul] using
      (row_series x k).add (row_series y k)
  map_smul' t x := by
    apply Subtype.ext
    funext k
    change outputRow (t • x) k = t * outputRow x k
    apply (row_series (t • x) k).unique
    simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] using
      HasSum.mul_left t (row_series x k)

private theorem rawLinear_bound (x : ThresholdHilbert) : ‖rawLinear x‖ ≤ 4 * ‖x‖ := by
  have ht := le_of_tendsto (output_summable x).hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall (prefix_energy_bounded x))
  have he : ‖rawLinear x‖ ^ 2 = ∑' k, outputRow x k ^ 2 := hilbert_norm_sq _
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith only [he, ht])

/-- The bounded raw synthesis map on all real coefficient sequences in ℓ². -/
def rawSynthesisCLM : ThresholdHilbert →L[ℝ] ThresholdHilbert :=
  rawLinear.mkContinuous 4 rawLinear_bound

theorem rawSynthesisCLM_bound (x : ThresholdHilbert) : ‖rawSynthesisCLM x‖ ≤ 4 * ‖x‖ :=
  rawLinear_bound x

theorem rawSynthesisCLM_coordinate (x : ThresholdHilbert) (k : ℕ) :
    rawSynthesisCLM x k = Real.sqrt (paretoWeight k) *
      residueSynthesis (fun j => x j) (k + 1) := rfl

theorem rawSynthesisCLM_injective : Function.Injective rawSynthesisCLM := by
  intro x y h
  apply Subtype.ext
  apply injective_on_square_summable
  · simpa only [Real.norm_eq_abs, sq_abs] using hilbert_coordinate_square_summable x
  · simpa only [Real.norm_eq_abs, sq_abs] using hilbert_coordinate_square_summable y
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have he := congrArg (fun z : ThresholdHilbert => z k) h
    change Real.sqrt (paretoWeight k) * residueSynthesis (fun j => x j) (k + 1) =
      Real.sqrt (paretoWeight k) * residueSynthesis (fun j => y j) (k + 1) at he
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr (paretoWeight_pos k)).ne' he

private def unitCoeff (j : ℕ) : ThresholdHilbert := lp.single 2 j 1

/-- Standard coefficient vectors map to the repository's actual residue atoms. -/
theorem rawSynthesisCLM_unit (j : ℕ) :
    rawSynthesisCLM (lp.single (E := fun _ : ℕ => ℝ) 2 j 1) = residueAtom j := by
  apply Subtype.ext
  funext k
  change outputRow (unitCoeff j) k = residueAtom j k
  apply (row_series (unitCoeff j) k).unique
  have off (i : ℕ) (hi : i ≠ j) : (unitCoeff j) i = 0 :=
    lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ) hi
  have center : (unitCoeff j) j = 1 :=
    lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 j 1
  have h := hasSum_single (f := fun i => (unitCoeff j) i * rawMatrix (k + 1) (i + 2)) j
    (fun i hi => by rw [off i hi, zero_mul])
  simpa only [center, one_mul, matrix_eq_atom] using h

/-- The coordinate formula also equals the full unordered Hilbert-space sum.
This identifies the construction with the bounded extension of finite synthesis. -/
theorem rawSynthesisCLM_hasSum (x : ThresholdHilbert) :
    HasSum (fun j => x j • residueAtom j) (rawSynthesisCLM x) := by
  have h := rawSynthesisCLM.hasSum (lp.hasSum_single (by norm_num) x)
  have ha (j : ℕ) :
      rawSynthesisCLM (lp.single (E := fun _ : ℕ => ℝ) 2 j (x j)) =
        x j • residueAtom j := by
    have he : lp.single (E := fun _ : ℕ => ℝ) 2 j (x j) =
        x j • lp.single 2 j (1 : ℝ) := by
      simpa only [smul_eq_mul, mul_one] using
        lp.single_smul (E := fun _ : ℕ => ℝ) 2 j (x j) (1 : ℝ)
    rw [he, map_smul, rawSynthesisCLM_unit]
  simpa only [Function.comp_apply, ha] using h

private theorem norm_unitCoeff (j : ℕ) : ‖unitCoeff j‖ = 1 := by
  rw [unitCoeff, lp.norm_single (by norm_num), norm_one]

private theorem raw_unit_tendsto :
    Tendsto (fun j => ‖rawSynthesisCLM (unitCoeff j)‖) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε ^ 2)
  refine ⟨N, fun n hn => ?_⟩
  rw [unitCoeff, rawSynthesisCLM_unit, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : 2 / ε ^ 2 < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
  have htiny : 2 / ((n + 2 : ℕ) : ℝ) < ε ^ 2 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith only [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hlt, mul_comm (ε ^ 2) ((n+2:ℕ):ℝ)]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    ((column_norm_sq_bound (n + 2) (by omega)).trans_lt htiny)

open RiemannResearch.Analysis.CoefficientGramInverse

/-- The concrete infinite coefficient Gram operator on the complete real ℓ² space. -/
def rawGram : ThresholdHilbert →L[ℝ] ThresholdHilbert := coefficientGram rawSynthesisCLM

theorem rawGram_injective : Function.Injective rawGram :=
  coefficientGram_injective _ rawSynthesisCLM_injective

theorem rawGram_dense : Dense (rawGram.range : Set ThresholdHilbert) :=
  coefficientGram_dense _ rawSynthesisCLM_injective

theorem rawGram_not_surjective : ¬ Function.Surjective rawGram :=
  coefficientGram_not_surjective _ rawSynthesisCLM_injective _ norm_unitCoeff raw_unit_tendsto

theorem rawGram_range_not_closed : ¬ IsClosed (rawGram.range : Set ThresholdHilbert) :=
  coefficientGram_range_not_closed _ rawSynthesisCLM_injective _ norm_unitCoeff raw_unit_tendsto

theorem rawGram_inverse_unbounded :
    ¬ ∃ C : ℝ, ∀ y : rawGram.range,
      ‖inverseOnRange rawSynthesisCLM rawSynthesisCLM_injective y‖ ≤ C * ‖y‖ :=
  inverseOnRange_unbounded _ rawSynthesisCLM_injective _ norm_unitCoeff raw_unit_tendsto


/-- The inverse on its dense proper domain has the whole coefficient Hilbert
space as its image. -/
theorem rawGram_inverse_surjective :
    Function.Surjective (inverseOnRange rawSynthesisCLM rawSynthesisCLM_injective) := by
  intro x
  exact ⟨⟨rawGram x, ⟨x, rfl⟩⟩, inverseOnRange_apply_image _ _ x⟩

/-- On its natural domain, the actual unbounded-inverse sandwich is exactly
the bounded orthogonal projection onto the closed physical synthesis range. -/
theorem rawGram_sandwich_eq_projection (f : ThresholdHilbert)
    (hf : rawSynthesisCLM.adjoint f ∈ rawGram.range) :
    rawSynthesisCLM.range.topologicalClosure.starProjection f =
      rawSynthesisCLM (inverseOnRange rawSynthesisCLM rawSynthesisCLM_injective
        ⟨rawSynthesisCLM.adjoint f, hf⟩) := by
  let y := rawSynthesisCLM (inverseOnRange rawSynthesisCLM rawSynthesisCLM_injective
    ⟨rawSynthesisCLM.adjoint f, hf⟩)
  change rawSynthesisCLM.range.topologicalClosure.starProjection f = y
  have hy : y ∈ rawSynthesisCLM.range := ⟨_, rfl⟩
  have hy' := rawSynthesisCLM.range.le_topologicalClosure hy
  have hor : f - y ∈ rawSynthesisCLM.range.topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure]
    exact inverseGram_sandwich_residual rawSynthesisCLM rawSynthesisCLM_injective f hf
  have hzero := rawSynthesisCLM.range.topologicalClosure.starProjection_apply_eq_zero_iff.mpr hor
  rwa [map_sub, rawSynthesisCLM.range.topologicalClosure.starProjection_eq_self_iff.mpr hy',
    sub_eq_zero] at hzero


/-- Physical inputs for which the unbounded inverse-Gram sandwich is defined. -/
def rawSandwichDomain : Submodule ℝ ThresholdHilbert :=
  rawGram.range.comap rawSynthesisCLM.adjoint.toLinearMap

theorem rawSandwichDomain_dense : Dense (rawSandwichDomain : Set ThresholdHilbert) := by
  have hRange : rawSynthesisCLM.range ≤ rawSandwichDomain := by
    rintro _ ⟨c, rfl⟩
    change rawSynthesisCLM.adjoint (rawSynthesisCLM c) ∈ rawGram.range
    exact ⟨c, rfl⟩
  have hOrth : rawSynthesisCLM.rangeᗮ ≤ rawSandwichDomain := by
    intro f hf
    rw [rawSynthesisCLM.orthogonal_range] at hf
    change rawSynthesisCLM.adjoint f = 0 at hf
    change rawSynthesisCLM.adjoint f ∈ rawGram.range
    rw [hf]
    exact rawGram.range.zero_mem
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro x hx
  have hxOrth := Submodule.orthogonal_le hRange hx
  have hxSelf := hx x (hOrth hxOrth)
  exact (inner_self_eq_zero.mp hxSelf : x = 0)

/-- The bounded extension of the unbounded-inverse sandwich is unique. -/
theorem rawGram_sandwich_unique_extension (T : ThresholdHilbert →L[ℝ] ThresholdHilbert)
    (hT : ∀ (f : ThresholdHilbert) (hf : rawSynthesisCLM.adjoint f ∈ rawGram.range),
      T f = rawSynthesisCLM (inverseOnRange rawSynthesisCLM rawSynthesisCLM_injective
        ⟨rawSynthesisCLM.adjoint f, hf⟩)) :
    T = rawSynthesisCLM.range.topologicalClosure.starProjection := by
  have hOn : Set.EqOn T rawSynthesisCLM.range.topologicalClosure.starProjection
      (rawSandwichDomain : Set ThresholdHilbert) := by
    intro f hf
    exact (hT f hf).trans (rawGram_sandwich_eq_projection f hf).symm
  apply ContinuousLinearMap.ext
  intro f
  exact hOn.closure T.continuous rawSynthesisCLM.range.topologicalClosure.starProjection.continuous
    (rawSandwichDomain_dense f)

/-- The partial inverse of the actual normalized Pareto residue Gram. -/
abbrev rawPartialInverse : ThresholdHilbert →ₗ.[ℝ] ThresholdHilbert :=
  partialGramInverse rawSynthesisCLM rawSynthesisCLM_injective

theorem rawPartialInverse_selfadjoint : IsSelfAdjoint rawPartialInverse :=
  partialGramInverse_selfadjoint rawSynthesisCLM rawSynthesisCLM_injective

theorem rawPartialInverse_dense_domain : Dense (rawPartialInverse.domain : Set ThresholdHilbert) :=
  partialGramInverse_dense_domain rawSynthesisCLM rawSynthesisCLM_injective

theorem rawPartialInverse_strict_positive (y : rawPartialInverse.domain)
    (hy : (y : ThresholdHilbert) ≠ 0) :
    0 < inner ℝ (y : ThresholdHilbert) (rawPartialInverse y) :=
  partialGramInverse_strict_positive rawSynthesisCLM rawSynthesisCLM_injective y hy

end RiemannResearch.RH.Pareto.RawParetoSynthesis
