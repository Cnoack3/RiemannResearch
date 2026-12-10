import RiemannResearch.Analysis.HilbertNuclearComparison
import RiemannResearch.Analysis.HilbertNuclearWeakLimit
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic

/-! # Finite spatial compression of a signed difference
Column costs refer to one fixed test space. All ranks of the two Gram families are free. -/

noncomputable section
open Filter
open scoped ENNReal BigOperators
namespace RiemannResearch.Analysis.HilbertNuclear
open SquareSummableSynthesis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def testVec (V : Submodule ℂ H) [FiniteDimensional ℂ V] (i : Fin (Module.finrank ℂ V)) : H :=
  stdOrthonormalBasis ℂ V i

theorem testVec_orthonormal (V : Submodule ℂ H) [FiniteDimensional ℂ V] :
    Orthonormal ℂ (testVec V) :=
  (stdOrthonormalBasis ℂ V).orthonormal.comp_linearIsometry V.subtypeₗᵢ

private theorem project_expand (V : Submodule ℂ H) [FiniteDimensional ℂ V] (x : H) :
    V.starProjection x = ∑ i, inner ℂ (testVec V i) x • testVec V i := by
  let b := stdOrthonormalBasis ℂ V
  have h := congrArg ((↑) : V → H) (b.sum_repr (V.orthogonalProjectionOnto x))
  simpa [b, testVec, OrthonormalBasis.repr_apply_apply,
    V.inner_orthogonalProjectionOnto_eq_of_mem_left] using h.symm

private theorem right_cost (V : Submodule ℂ H) [FiniteDimensional ℂ V] (D : H →L[ℂ] H) :
    traceNorm (D * V.starProjection) ≤
      ENNReal.ofReal (∑ i, ‖D (testVec V i)‖) := by
  let b := testVec V
  have h : D * V.starProjection = ∑ i, rankOne (D (b i)) (b i) := by
    ext x
    change D (V.starProjection x) = _
    rw [project_expand]
    simp [b, rankOne, map_sum, map_smul, sum_apply]
  rw [h]
  apply traceNorm_le_rep (fun i => D (b i)) b _ (hasSum_fintype _)
  simpa [b, (testVec_orthonormal V).norm_eq_one] using
    hasSum_fintype (fun i => ‖D (testVec V i)‖)

private theorem left_cross_cost (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (D : H →L[ℂ] H) (hs : ∀ x y, inner ℂ x (D y) = inner ℂ (D x) y) :
    traceNorm (V.starProjection * D * Vᗮ.starProjection) ≤
      ENNReal.ofReal (∑ i, ‖D (testVec V i)‖) := by
  let b := testVec V
  have h : V.starProjection * D * Vᗮ.starProjection =
      ∑ i, rankOne (b i) (Vᗮ.starProjection (D (b i))) := by
    ext x
    change V.starProjection (D (Vᗮ.starProjection x)) = _
    rw [project_expand]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ (b i) (D (Vᗮ.starProjection x)) • b i =
      inner ℂ (Vᗮ.starProjection (D (b i))) x • b i
    rw [hs, Vᗮ.inner_starProjection_left_eq_right]
  rw [h]
  refine (traceNorm_le_rep b (fun i => Vᗮ.starProjection (D (b i)))
    (hasSum_fintype _) (hasSum_fintype _)).trans (ENNReal.ofReal_le_ofReal ?_)
  apply Finset.sum_le_sum
  intro i _
  rw [show ‖b i‖ = 1 from (testVec_orthonormal V).norm_eq_one i, one_mul]
  exact Vᗮ.norm_starProjection_apply_le _

/-- The discarded positive block has exactly its missing mass. -/
theorem orthogonal_block_mass {ι : Type*} [Countable ι]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (u : ι → H)
    {T : H →L[ℂ] H} {s : ℝ} (hu : HasSum (fun i => ‖u i‖ ^ 2) s)
    (ht : HasSum (fun i => rankOne (u i) (u i)) T) :
    HasSum (fun i => ‖Vᗮ.starProjection (u i)‖ ^ 2) (s - (finiteTrace V T).re) ∧
    traceNorm (Vᗮ.starProjection * T * Vᗮ.starProjection) =
      ENNReal.ofReal (s - (finiteTrace V T).re) := by
  have head := (projected_inner_hasSum V ht)
  have re (i : ι) : (inner ℂ (V.orthogonalProjectionOnto (u i))
      (V.orthogonalProjectionOnto (u i))).re = ‖V.starProjection (u i)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (V.orthogonalProjectionOnto (u i))).symm
  simp only [re] at head
  have eqsq (i : ι) : ‖u i‖ ^ 2 - ‖V.starProjection (u i)‖ ^ 2 =
      ‖Vᗮ.starProjection (u i)‖ ^ 2 := by
    linarith only [Submodule.norm_sq_eq_add_norm_sq_starProjection (u i) V]
  have tail := hu.sub head
  simp only [eqsq] at tail
  refine ⟨tail, traceNorm_eq_mass _ tail ?_⟩
  have eq (a : H) : Vᗮ.starProjection * rankOne a a * Vᗮ.starProjection =
      rankOne (Vᗮ.starProjection a) (Vᗮ.starProjection a) := by
    ext x
    change Vᗮ.starProjection (inner ℂ a (Vᗮ.starProjection x) • a) =
      inner ℂ (Vᗮ.starProjection a) x • Vᗮ.starProjection a
    rw [map_smul, Vᗮ.inner_starProjection_left_eq_right]
  simpa only [eq] using (ht.mul_left Vᗮ.starProjection).mul_right Vᗮ.starProjection

private theorem trace_head_le (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (D : H →L[ℂ] H) : |(finiteTrace V D).re| ≤ ∑ i, ‖D (testVec V i)‖ := by
  have e : finiteTrace V D = ∑ i, inner ℂ (testVec V i) (D (testVec V i)) := by
    simp [finiteTrace, testVec]
  rw [e]
  exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    simpa [(testVec_orthonormal V).norm_eq_one] using
      norm_inner_le_norm (𝕜 := ℂ) (testVec V i) (D (testVec V i))))

/-- The signed three-block estimate. A Hilbert--Schmidt test of the difference
gives the square root of the target degree. -/
theorem signed_compression_le {ι κ : Type*} [Countable ι] [Countable κ]
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (a : ι → H) (b : κ → H)
    {A B : H →L[ℂ] H} {sA sB d c t : ℝ}
    (ha : HasSum (fun i => ‖a i‖ ^ 2) sA) (hA : HasSum (fun i => rankOne (a i) (a i)) A)
    (hb : HasSum (fun i => ‖b i‖ ^ 2) sB) (hB : HasSum (fun i => rankOne (b i) (b i)) B)
    (hs : ∀ x y, inner ℂ x ((A - B) y) = inner ℂ ((A - B) x) y)
    (hd : |sA - sB| ≤ d) (hc : ∑ i, ‖(A - B) (testVec V i)‖ ≤ c)
    (ht : sB - (finiteTrace V B).re ≤ t) :
    traceNorm (A - B) ≤ ENNReal.ofReal (d + 3 * c + 2 * t) := by
  let D := A - B
  let P := V.starProjection
  let Q := Vᗮ.starProjection
  have qeq : (1 : H →L[ℂ] H) - P = Q :=
    ContinuousLinearMap.ext fun x => (Submodule.starProjection_orthogonal_val (K := V) x).symm
  have eq : D = D * P + P * D * Q + (Q * A * Q - Q * B * Q) := by
    rw [← qeq]
    dsimp only [D]
    noncomm_ring
  obtain ⟨hmA, hqA⟩ := orthogonal_block_mass V a ha hA
  obtain ⟨hmB, hqB⟩ := orthogonal_block_mass V b hb hB
  have tpA : 0 ≤ sA - (finiteTrace V A).re :=
    hmA.tsum_eq ▸ tsum_nonneg (fun i => sq_nonneg _)
  have tpB : 0 ≤ sB - (finiteTrace V B).re :=
    hmB.tsum_eq ▸ tsum_nonneg (fun i => sq_nonneg _)
  have cc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hc
  have hhd := (abs_le.mp ((trace_head_le V (A - B)).trans hc)).1
  rw [map_sub, Complex.sub_re] at hhd
  have hsum : (sA - (finiteTrace V A).re) + (sB - (finiteTrace V B).re) ≤ d + c + 2 * t := by
    linarith [(abs_le.mp hd).2]
  have hq : traceNorm (Q * A * Q - Q * B * Q) ≤
      ENNReal.ofReal ((sA - (finiteTrace V A).re) + (sB - (finiteTrace V B).re)) := by
    rw [sub_eq_add_neg]
    refine (traceNorm_add_le _ _).trans ?_
    rw [traceNorm_neg, hqA, hqB, ENNReal.ofReal_add tpA tpB]
  have h1 := (right_cost V D).trans (ENNReal.ofReal_le_ofReal hc)
  have h2 := (left_cross_cost V D hs).trans (ENNReal.ofReal_le_ofReal hc)
  change traceNorm D ≤ _
  rw [eq]
  refine (traceNorm_add_le _ _).trans ((add_le_add ((traceNorm_add_le _ _).trans
    (add_le_add h1 h2)) hq).trans ?_)
  rw [← ENNReal.ofReal_add cc cc, ← ENNReal.ofReal_add (add_nonneg cc cc) (add_nonneg tpA tpB)]
  exact ENNReal.ofReal_le_ofReal (by linarith)


/-- The proposed retained and discarded estimates on the same test projection.
No spectral data of either full operator enter these inequalities. -/
theorem compressed_difference_and_tail (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (A B : H →L[ℂ] H) (sA sB d c : ℝ) (hd : |sA - sB| ≤ d)
    (hc : ∑ i, ‖(A - B) (testVec V i)‖ ≤ c) :
    traceNorm (V.starProjection * (A - B) * V.starProjection) ≤ ENNReal.ofReal c ∧
    sA - (finiteTrace V A).re ≤ sB - (finiteTrace V B).re + d + c := by
  constructor
  · refine (right_cost V (V.starProjection * (A - B))).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (Finset.sum_le_sum fun i _ => V.norm_starProjection_apply_le ((A - B) (testVec V i))).trans hc
  · have h := (abs_le.mp ((trace_head_le V (A - B)).trans hc)).1
    rw [map_sub, Complex.sub_re] at h
    linarith [(abs_le.mp hd).2]

end RiemannResearch.Analysis.HilbertNuclear
