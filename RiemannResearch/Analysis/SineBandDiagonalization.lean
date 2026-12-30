import RiemannResearch.Analysis.SineBandSampling
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Choose
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # A Hilbert basis chosen within the real eigenspaces
Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open Module Module.End
open scoped InnerProductSpace
namespace RiemannResearch.Analysis.SineSampling
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem eigenfamily (T : E →L[ℝ] E) (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ E) (a : ι → ℝ), ∀ i, T (b i) = a i • b i := by
  classical
  let V (r : ℝ) := eigenspace T.toLinearMap r
  have hV (r : ℝ) : IsClosed (V r : Set E) := by
    have he : (V r : Set E) = {x : E | T x = r • x} := by
      ext x
      exact mem_eigenspace_iff
    rw [he]
    exact isClosed_eq T.continuous (continuous_const.smul continuous_id)
  have c (r : ℝ) : CompleteSpace (V r) := (hV r).completeSpace_coe
  choose w b hb using (fun r : ℝ => exists_hilbertBasis ℝ (V r))
  let ι := Σ r : ℝ, w r
  let v (i : ι) : E := b i.1 i.2
  have hv : Orthonormal ℝ v := by
    refine ⟨fun i => (b i.1).orthonormal.1 i.2, ?_⟩
    rintro ⟨r,i⟩ ⟨t,j⟩ hij
    by_cases h : r = t
    · subst t
      exact (b r).orthonormal.2 (show i ≠ j from fun e => hij (by rw [e]))
    · exact hs.orthogonalFamily_eigenspaces h (b r i) (b t j)
  have ht : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have hxi (i : ι) : ⟪v i,x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self i))
    let L := (innerSL ℝ x).ker
    have hn : (⨆ r, V r) ≤ L := by
      refine iSup_le fun r y hy => ?_
      let A := (innerSL ℝ x).comp (V r).subtypeL
      have hsub : Submodule.span ℝ (Set.range (b r)) ≤ A.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change ⟪x, v ⟨r,i⟩⟫_ℝ = 0
        rw [real_inner_comm, hxi]
      have ht' := Submodule.topologicalClosure_minimal _ hsub A.isClosed_ker
      rw [(b r).dense_span] at ht'
      exact ht' (show (⟨y,hy⟩ : V r) ∈ ⊤ from Submodule.mem_top)
    have hx' : x ∈ (⨆ r, V r)ᗮ := by
      refine (Submodule.mem_orthogonal _ _).mpr fun y hy => ?_
      rw [real_inner_comm]
      exact hn hy
    rw [show (⨆ r, V r)ᗮ = ⊥ from
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hx'
    exact hx'
  refine ⟨ι, HilbertBasis.mkOfOrthogonalEqBot hv ht, fun i => i.1, ?_⟩
  intro i
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact mem_eigenspace_iff.mp (b i.1 i.2).property

end RiemannResearch.Analysis.SineSampling

end

/-! # A compact operator obtained by integrating rank-one maps on the real band -/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped InnerProductSpace
namespace RiemannResearch.Analysis.SineSampling

abbrev compactBand := compactOperator (RingHom.id ℝ) band band

instance completeCompactBand : CompleteSpace compactBand :=
  (show IsClosed (compactBand : Set (band →L[ℝ] band)) from
    isClosed_setOfPred_isCompactOperator).completeSpace_coe

def atomOp (x : ℝ) : compactBand :=
  ⟨rankOne ℝ (κ x) (κ x), by
    change IsCompactOperator (rankOne ℝ (κ x) (κ x))
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (κ x))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℝ (κ x))⟩

theorem atomOp_cont : Continuous atomOp := by
  apply Continuous.subtype_mk
  exact ((rankOne ℝ).continuous.comp kernel_cont).clm_apply kernel_cont

theorem atomOp_norm (x : ℝ) : ‖atomOp x‖ = 1 := by
  change ‖rankOne ℝ (κ x) (κ x)‖ = 1
  rw [norm_rankOne, norm_kernel, one_mul]

def compression (g : ℝ → ℝ) : compactBand := ∫ x, g x • atomOp x

theorem form {g : ℝ → ℝ} (hi : Integrable g) (u v : band) :
    ⟪u, (compression g).val v⟫_ℝ = ∫ x, g x * ⟪κ x,u⟫_ℝ * ⟪κ x,v⟫_ℝ := by
  have hint : Integrable (fun x => g x • atomOp x) := by
    refine hi.norm.mono' (hi.aestronglyMeasurable.smul
      atomOp_cont.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul, atomOp_norm, mul_one]
  let L : compactBand →L[ℝ] ℝ := (innerSL ℝ u).comp
    ((ContinuousLinearMap.apply ℝ band v).comp compactBand.subtypeL)
  refine (L.integral_comp_comm hint).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change ⟪u, g x • (⟪κ x,v⟫_ℝ • κ x)⟫_ℝ = _
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (κ x) u]
  ring

theorem symmetric {g : ℝ → ℝ} (hi : Integrable g) :
    (compression g).val.IsSymmetric := by
  intro u v
  change ⟪(compression g).val u,v⟫_ℝ = ⟪u,(compression g).val v⟫_ℝ
  rw [real_inner_comm, form hi, form hi]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

end RiemannResearch.Analysis.SineSampling

end

noncomputable section
open scoped InnerProductSpace
namespace RiemannResearch.Analysis.SineSampling

theorem enumerate {ι : Type} (b : HilbertBasis ι ℝ band) : Nonempty (ℕ ≃ ι) := by
  classical
  have hi : Infinite ι := by
    by_contra h
    have hfi : Finite ι := not_infinite_iff_finite.mp h
    let := Fintype.ofFinite ι
    have hf : Module.Finite ℝ band := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    have hfin : Finite ℤ := (shift_orthonormal 0).linearIndependent.finite
    exact (not_infinite_iff_finite.mpr hfin) inferInstance
  let W (n : ℤ) := Function.support (fun i => ‖⟪b i, shift 0 n⟫_ℝ‖ ^ 2)
  have hw (n : ℤ) : (W n).Countable :=
    (b.orthonormal.inner_products_summable (shift 0 n)).countable_support
  have hc : Countable ι := by
    apply Set.countable_univ_iff.mp
    apply (Set.countable_iUnion hw).mono
    intro i _
    by_contra h
    have ho (n : ℤ) : ⟪shift 0 n,b i⟫_ℝ = 0 := by
      have hn : i ∉ W n := fun hi => h (Set.mem_iUnion.mpr ⟨n,hi⟩)
      simp [W, Function.mem_support] at hn
      rw [real_inner_comm]
      exact hn
    have hz := sample_sum (b i) 0
    change HasSum (fun n : ℤ => ⟪shift 0 n, b i⟫_ℝ ^ 2) (‖b i‖ ^ 2) at hz
    have ht := hz.tsum_eq
    simp [ho, b.orthonormal.1 i] at ht
  exact nonempty_equiv_of_countable

end RiemannResearch.Analysis.SineSampling

end

/-! # Diagonalizing a real integrable weight on the Fourier band -/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace RiemannResearch.Analysis.SineSampling

theorem diagonalize (g : ℝ → ℝ) (hi : Integrable g) :
    ∃ v : ℕ → ℝ → ℝ, (∀ i, Continuous (v i)) ∧
      (∀ i, (∫ x, v i x ^ 2) = 1) ∧
      (∀ x y, HasSum (fun i => v i x * v i y) (Real.sinc (π * (x-y)))) ∧
      (∀ i j, i ≠ j → (∫ x, g x * v i x * v j x) = 0) := by
  obtain ⟨ι, b, a, ha⟩ := eigenfamily (compression g).val
    (compression g).property (symmetric hi)
  obtain ⟨e⟩ := enumerate b
  refine ⟨fun i x => ⟪κ x, b (e i)⟫_ℝ, fun i => kernel_cont.inner continuous_const,
    fun i => ?_, fun x y => ?_, fun i j hne => ?_⟩
  · rw [mass, b.orthonormal.1, one_pow]
  · have h := (b.hasSum_inner_mul_inner (κ x) (κ y))
    rw [gram] at h
    have h' := (e.hasSum_iff).mpr h
    simpa only [Function.comp_def, real_inner_comm (κ y)] using h'
  · rw [← form hi, ha, real_inner_smul_right, b.orthonormal.2 (e.injective.ne hne), mul_zero]

end RiemannResearch.Analysis.SineSampling

end
