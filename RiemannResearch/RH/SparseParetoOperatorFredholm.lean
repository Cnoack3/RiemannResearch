import RiemannResearch.RH.SparseParetoMellinFredholm
import RiemannResearch.RH.ParetoOccupationFredholm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Fredholm determinant from finite-dimensional compressions

Take the net over finite subsets of the ambient Hilbert space. Each section
is the compression to their linear span, so the net tests all finite-dimensional
subspaces. For a summable positive rank-one expansion we prove convergence
to its Gram-minor series. The limit therefore depends only on the operator.
-/

noncomputable section
open Filter
open scoped Topology

namespace RiemannResearch.Analysis.HilbertNuclear
open SquareSummableSynthesis
open RiemannResearch.RH.Pareto
open RiemannResearch.Probability.FiniteSelection (summable_products)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def sectionMatrix (V : Submodule ℂ H) [FiniteDimensional ℂ V] (T : H →L[ℂ] H) :
    Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
  Matrix.of fun i j =>
    inner ℂ (stdOrthonormalBasis ℂ V i : H) (T (stdOrthonormalBasis ℂ V j : H))

def sectionDet (T : H →L[ℂ] H) (w : ℂ) (D : Finset H) : ℂ := by
  let V := Submodule.span ℂ (D : Set H)
  letI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ D.finite_toSet
  exact (1 + w • sectionMatrix V T).det

/-- The finite-section definition of det(I + w T), used when the net converges. -/
def operatorFredholm (T : H →L[ℂ] H) (w : ℂ) : ℂ :=
  limUnder atTop (sectionDet T w)

def gramTerm (v : ℕ → H) (w : ℂ) (s : Finset ℕ) : ℂ :=
  w ^ s.card * (Matrix.gram ℂ (fun i : s => v i.val)).det

private theorem continuous_section (V : Submodule ℂ H) [FiniteDimensional ℂ V] (w : ℂ) :
    Continuous (fun T : H →L[ℂ] H => (1 + w • sectionMatrix V T).det) := by
  have hm : Continuous (sectionMatrix V) := by
    apply continuous_matrix
    intro i j
    exact ((innerSL ℂ (stdOrthonormalBasis ℂ V i : H)).comp
      (ContinuousLinearMap.apply ℂ H (stdOrthonormalBasis ℂ V j : H))).continuous
  apply Continuous.matrix_det
  exact continuous_const.add (hm.const_smul w)

private theorem section_finite_sum (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (v : ℕ → H) (w : ℂ) (J : Finset ℕ) :
    (1 + w • sectionMatrix V (∑ k ∈ J, rankOne (v k) (v k))).det =
      ∑ s ∈ J.powerset, gramTerm (fun k => V.orthogonalProjectionOnto (v k)) w s := by
  let e := stdOrthonormalBasis ℂ V
  let a := (J.orderEmbOfFin rfl).toEmbedding
  let X := Matrix.of fun i k => inner ℂ (e i : H) (v (a k))
  let Y := Matrix.of fun k i => inner ℂ (v (a k)) (e i : H)
  let P := V.orthogonalProjectionOnto
  have hX : sectionMatrix V (∑ k ∈ J, rankOne (v k) (v k)) = X * Y := by
    ext i j
    let f := (innerSL ℂ (e i : H)).comp (ContinuousLinearMap.apply ℂ H (e j : H))
    change f (∑ k ∈ J, rankOne (v k) (v k)) = _
    rw [map_sum, Matrix.mul_apply]
    conv_lhs => rw [← J.map_orderEmbOfFin_univ rfl, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k _
    change inner ℂ (e i : H) (inner ℂ (v (a k)) (e j : H) • v (a k)) =
      inner ℂ (e i : H) (v (a k)) * inner ℂ (v (a k)) (e j : H)
    rw [inner_smul_right, mul_comm]
  have hY : Y * X = Matrix.of fun i j => inner ℂ (P (v (a i))) (P (v (a j))) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, ← e.sum_inner_mul_inner]
    simp only [P, V.inner_orthogonalProjectionOnto_eq_of_mem_right,
      V.inner_orthogonalProjectionOnto_eq_of_mem_left, X, Y, Matrix.of_apply]
  calc
    _ = (1 + w • (Y * X)).det := by
      simpa only [hX, Matrix.smul_mul, Matrix.mul_smul] using Matrix.det_one_add_mul_comm (w • X) Y
    _ = _ := by
      rw [hY]
      exact OccupationLaw.det_labelled_minors (fun i j => inner ℂ (P (v i)) (P (v j)))
        a J (J.map_orderEmbOfFin_univ rfl) w

private theorem projected_bound (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (v : ℕ → H) (w : ℂ) (s : Finset ℕ) :
    ‖gramTerm (fun k => V.orthogonalProjectionOnto (v k)) w s‖ ≤
      ∏ i ∈ s, ‖w‖ * ‖v i‖ ^ 2 := by
  have hd := SparseMellin.gram_det_bound (fun i : s => V.orthogonalProjectionOnto (v i.val))
  rw [gramTerm, norm_mul, norm_pow, Finset.prod_mul_distrib, Finset.prod_const]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hd.trans
  conv_rhs => rw [← Finset.prod_coe_sort]
  apply Finset.prod_le_prod
  · intro i _
    exact sq_nonneg _
  · intro i _
    exact pow_le_pow_left₀ (norm_nonneg _) (V.norm_orthogonalProjectionOnto_apply_le (v i.val)) 2

private theorem section_series (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (v : ℕ → H) {T : H →L[ℂ] H} (hv : Summable (fun k => ‖v k‖ ^ 2))
    (hT : HasSum (fun k => rankOne (v k) (v k)) T) (w : ℂ) :
    (1 + w • sectionMatrix V T).det =
      ∑' s, gramTerm (fun k => V.orthogonalProjectionOnto (v k)) w s := by
  have hd := summable_products _ (fun i => mul_nonneg (norm_nonneg w) (sq_nonneg ‖v i‖))
    (hv.mul_left ‖w‖)
  have hs := hd.of_norm_bounded (projected_bound V v w)
  have hp : Tendsto (fun J : Finset ℕ => J.powerset) atTop atTop := by
    apply tendsto_atTop.2
    intro S
    filter_upwards [eventually_ge_atTop (S.biUnion id)] with J hJ
    intro s hs
    exact Finset.mem_powerset.mpr fun i hi => hJ (Finset.mem_biUnion.mpr ⟨s,hs,hi⟩)
  have hsum : Tendsto (fun J : Finset ℕ => ∑ k ∈ J, rankOne (v k) (v k)) atTop (𝓝 T) := hT
  have hl := ((continuous_section V w).tendsto T).comp hsum
  apply tendsto_nhds_unique hl
  have hlim : Tendsto (fun S : Finset (Finset ℕ) => ∑ s ∈ S,
      gramTerm (fun k => V.orthogonalProjectionOnto (v k)) w s) atTop
      (𝓝 (∑' s, gramTerm (fun k => V.orthogonalProjectionOnto (v k)) w s)) := hs.hasSum
  exact (hlim.comp hp).congr fun J => (section_finite_sum V v w J).symm

/-- Convergence along all finite spans, without choosing any basis of H. -/
theorem sectionDet_tendsto (v : ℕ → H) {T : H →L[ℂ] H}
    (hv : Summable (fun k => ‖v k‖ ^ 2))
    (hT : HasSum (fun k => rankOne (v k) (v k)) T) (w : ℂ) :
    Tendsto (sectionDet T w) atTop (𝓝 (∑' s, gramTerm v w s)) := by
  classical
  let V := fun D : Finset H => Submodule.span ℂ (D : Set H)
  let hV (D : Finset H) : FiniteDimensional ℂ (V D) :=
    FiniteDimensional.span_of_finite ℂ D.finite_toSet
  let f := fun D : Finset H => gramTerm (fun k => (V D).orthogonalProjectionOnto (v k)) w
  have hd := summable_products _ (fun i => mul_nonneg (norm_nonneg w) (sq_nonneg ‖v i‖))
    (hv.mul_left ‖w‖)
  have he (D : Finset H) : sectionDet T w D = ∑' s, f D s :=
    section_series (V D) v hv hT w
  rw [funext he]
  refine tendsto_tsum_of_dominated_convergence (f := f) hd ?_ ?_
  · intro s
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (s.image v)] with D hD
    have hmem (i : s) : v i.val ∈ V D :=
      Submodule.subset_span (hD (Finset.mem_image_of_mem v i.property))
    have hgram : Matrix.gram ℂ (fun i : s => (V D).orthogonalProjectionOnto (v i.val)) =
        Matrix.gram ℂ (fun i : s => v i.val) := by
      ext i j
      rw [Matrix.gram_apply, Matrix.gram_apply]
      have hi := (V D).orthogonalProjectionOnto_mem_subspace_eq_self ⟨v i.val,hmem i⟩
      change (V D).orthogonalProjectionOnto (v i.val) = _ at hi
      rw [hi, (V D).inner_orthogonalProjectionOnto_eq_of_mem_left]
    simp only [f, gramTerm, hgram]
  · exact Eventually.of_forall fun D => projected_bound (V D) v w

theorem operatorFredholm_eq_gram (v : ℕ → H) {T : H →L[ℂ] H}
    (hv : Summable (fun k => ‖v k‖ ^ 2))
    (hT : HasSum (fun k => rankOne (v k) (v k)) T) (w : ℂ) :
    operatorFredholm T w = ∑' s, gramTerm v w s := by
  classical
  exact (sectionDet_tendsto v hv hT w).limUnder_eq

end RiemannResearch.Analysis.HilbertNuclear

namespace RiemannResearch.RH.Pareto.SparseMellin
open RiemannResearch.Analysis.HilbertNuclear

theorem operatorFredholm_eq_localFredholm {B : Set ℝ} {R : ℕ}
    (hb : B ⊆ box R) (w : ℂ) :
    operatorFredholm (compression B) w = localFredholm B w :=
  operatorFredholm_eq_gram (column B) (by simpa only [column_sq] using mass_summable hb)
    (compression_hasSum hb) w

end RiemannResearch.RH.Pareto.SparseMellin
