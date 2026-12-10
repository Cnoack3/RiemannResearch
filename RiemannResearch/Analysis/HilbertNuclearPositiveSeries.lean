import RiemannResearch.Analysis.HilbertNuclearNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Nuclear norm of a positive rank-one series

For a series of positive rank-one operators, its own decomposition realizes
the nuclear norm. For the reverse inequality we test every representation
against the ordinary trace on the span of finitely many of the given vectors.
This applies also when those vectors are dependent or zero.
-/

noncomputable section
open Filter
open scoped Topology ENNReal BigOperators

namespace RiemannResearch.Analysis.HilbertNuclear
open SquareSummableSynthesis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Trace of the compression to a finite-dimensional test space. -/
def finiteTrace (V : Submodule ℂ H) [FiniteDimensional ℂ V] :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  ∑ i : Fin (Module.finrank ℂ V),
    (innerSL ℂ (stdOrthonormalBasis ℂ V i : H)).comp
      (ContinuousLinearMap.apply ℂ H (stdOrthonormalBasis ℂ V i : H))

private theorem finiteTrace_rankOne (V : Submodule ℂ H) [FiniteDimensional ℂ V] (x y : H) :
    finiteTrace V (rankOne x y) =
      inner ℂ (V.orthogonalProjectionOnto y) (V.orthogonalProjectionOnto x) := by
  let e := stdOrthonormalBasis ℂ V
  calc
    _ = ∑ i, inner ℂ (e i : H) ((rankOne x y) (e i : H)) := by
      simp [finiteTrace, e]
    _ = ∑ i, inner ℂ y (e i : H) * inner ℂ (e i : H) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change inner ℂ (e i : H) (inner ℂ y (e i : H) • x) = _
      rw [inner_smul_right]
    _ = ∑ i, inner ℂ (V.orthogonalProjectionOnto y) (e i) *
          inner ℂ (e i) (V.orthogonalProjectionOnto x) := by
      simp only [V.inner_orthogonalProjectionOnto_eq_of_mem_right,
        V.inner_orthogonalProjectionOnto_eq_of_mem_left]
    _ = _ := e.sum_inner_mul_inner _ _

/-- Testing a nuclear representation on a finite-dimensional subspace. -/
theorem projected_inner_hasSum {ι : Type*} (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    {a b : ι → H} {D : H →L[ℂ] H} (h : HasSum (fun j => rankOne (a j) (b j)) D) :
    HasSum (fun j => (inner ℂ (V.orthogonalProjectionOnto (b j))
      (V.orthogonalProjectionOnto (a j))).re) ((finiteTrace V D).re) := by
  have hm := Complex.reCLM.hasSum ((finiteTrace V).hasSum h)
  change HasSum (fun j => (finiteTrace V (rankOne (a j) (b j))).re) _ at hm
  simpa only [finiteTrace_rankOne, Complex.reCLM_apply] using hm

private theorem finite_mass_le_cost (s : Finset ℕ) (c a b : ℕ → H) (D : H →L[ℂ] H)
    (hc : HasSum (fun j => rankOne (c j) (c j)) D)
    (hab : HasSum (fun j => rankOne (a j) (b j)) D)
    (hs : Summable (fun j => ‖a j‖ * ‖b j‖)) :
    ∑ j ∈ s, ‖c j‖ ^ 2 ≤ ∑' j, ‖a j‖ * ‖b j‖ := by
  let V := Submodule.span ℂ (c '' (s : Set ℕ))
  let _ : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image c)
  let P := V.orthogonalProjectionOnto
  have hmem (j : ℕ) (hj : j ∈ s) : c j ∈ V :=
    Submodule.subset_span ⟨j, hj, rfl⟩
  have hpos : HasSum (fun j => ‖P (c j)‖ ^ 2) (finiteTrace V D).re := by
    have he (j : ℕ) : (inner ℂ (P (c j)) (P (c j))).re = ‖P (c j)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (P (c j))).symm
    have hpc := projected_inner_hasSum V hc
    change HasSum (fun j => (inner ℂ (P (c j)) (P (c j))).re) _ at hpc
    simpa only [he] using hpc
  have hother := projected_inner_hasSum V hab
  have hbound (j : ℕ) :
      (inner ℂ (P (b j)) (P (a j))).re ≤ ‖a j‖ * ‖b j‖ := by
    calc
      _ ≤ ‖inner ℂ (P (b j)) (P (a j))‖ := Complex.re_le_norm _
      _ ≤ ‖P (b j)‖ * ‖P (a j)‖ := norm_inner_le_norm _ _
      _ ≤ ‖b j‖ * ‖a j‖ :=
        mul_le_mul (V.norm_orthogonalProjectionOnto_apply_le _)
          (V.norm_orthogonalProjectionOnto_apply_le _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  calc
    _ = ∑ j ∈ s, ‖P (c j)‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj => by
        change ‖c j‖ ^ 2 = ‖V.orthogonalProjectionOnto (c j)‖ ^ 2
        rw [V.norm_orthogonalProjectionOnto_apply (hmem j hj)]
    _ ≤ ∑' j, ‖P (c j)‖ ^ 2 := hpos.summable.sum_le_tsum s (fun j _ => sq_nonneg _)
    _ = (finiteTrace V D).re := hpos.tsum_eq
    _ ≤ ∑' j, ‖a j‖ * ‖b j‖ := hother.tsum_eq.symm.le.trans (hother.summable.tsum_le_tsum hbound hs)

/-- A square-summable positive rank-one representation realizes the infimum
over all nuclear decompositions of the same operator. -/
theorem traceNorm_eq_tsum_sq_of_hasSum [CompleteSpace H] (c : ℕ → H) {D : H →L[ℂ] H}
    (hc : Summable (fun j => ‖c j‖ ^ 2)) (hD : HasSum (fun j => rankOne (c j) (c j)) D) :
    traceNorm D = ENNReal.ofReal (∑' j, ‖c j‖ ^ 2) := by
  apply le_antisymm
  · unfold traceNorm
    simp only [pow_two] at hc ⊢
    exact iInf_le_of_le c <| iInf_le_of_le c <| iInf_le_of_le hc <| iInf_le _ hD
  · unfold traceNorm
    refine le_iInf fun a => le_iInf fun b => le_iInf fun hs => le_iInf fun hab => ?_
    apply ENNReal.ofReal_le_ofReal
    exact le_of_tendsto hc.hasSum
      (Eventually.of_forall fun s => finite_mass_le_cost s c a b D hD hab hs)

end RiemannResearch.Analysis.HilbertNuclear
