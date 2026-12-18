import RiemannResearch.RH.ParetoLegalFullKernel
import RiemannResearch.RH.ParetoLegalCriticalPalmOrder
import RiemannResearch.RH.ParetoResiduePalmSineLimit
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-! # Simultaneous deletion of evaluation vectors

Source: user discussion of multiple anchors. For the determinantal
interpretation see Shirai and Takahashi, J. Funct. Anal. 205 (2003),
Theorem 6.5. The statements here are kernel and finite determinant
identities. No conditioning on a null event is required.
-/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def sample (K : ℝ → ℝ → ℂ) (z : ι → ℝ) (w : κ → ℝ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => K (z i) (w j)

def multiPalm (K : ℝ → ℝ → ℂ) (z : ι → ℝ) (x y : ℝ) : ℂ :=
  K x y - ∑ i, (∑ j, K x (z j) * (sample K z z)⁻¹ j i) * K (z i) y

theorem multiPalm_matrix (K : ℝ → ℝ → ℂ) (z : ι → ℝ) (w u : κ → ℝ) :
    sample (multiPalm K z) w u =
      sample K w u - sample K w z * (sample K z z)⁻¹ * sample K z u := by
  ext i j
  simp only [multiPalm, sample, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply]

theorem multiPalm_det [Fintype κ] [DecidableEq κ] (K : ℝ → ℝ → ℂ) (z : ι → ℝ)
    (w u : κ → ℝ) (h : (sample K z z).det ≠ 0) :
    (sample (multiPalm K z) w u).det =
      (sample K (Sum.elim z w) (Sum.elim z u)).det / (sample K z z).det := by
  let _ : Invertible (sample K z z) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h)
  have he : sample K (Sum.elim z w) (Sum.elim z u) =
      Matrix.fromBlocks (sample K z z) (sample K z u) (sample K w z) (sample K w u) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [multiPalm_matrix, he, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  exact (eq_div_iff h).mpr (mul_comm _ _)

theorem multiPalm_vanish (K : ℝ → ℝ → ℂ) (z : ι → ℝ) (h : (sample K z z).det ≠ 0)
    (i : ι) (y : ℝ) : multiPalm K z (z i) y = 0 := by
  have hinv := Matrix.mul_nonsing_inv (sample K z z) (isUnit_iff_ne_zero.mpr h)
  change K (z i) y - ∑ j, (sample K z z * (sample K z z)⁻¹) i j * K (z j) y = 0
  rw [hinv]
  simp [Matrix.one_apply]

/-- Orthogonal complement of all the specified observations. -/
def deletedSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℝ → E) (z : ι → ℝ) : Submodule ℂ E :=
  (Submodule.span ℂ (Set.range (v ∘ z)))ᗮ

theorem multiPalm_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (v : ℝ → E) (z : ι → ℝ)
    {K : ℝ → ℝ → ℂ} (hv : ∀ x y, ⟪v x, v y⟫_ℂ = K x y)
    (h : (sample K z z).det ≠ 0) (x y : ℝ) :
    ⟪(deletedSpace v z).starProjection (v x), (deletedSpace v z).starProjection (v y)⟫_ℂ =
      multiPalm K z x y := by
  let U := Submodule.span ℂ (Set.range (v ∘ z))
  let G := sample K z z
  let b : ι → ℂ := fun i => K (z i) y
  let a := (G⁻¹).mulVec b
  let w := ∑ i, a i • v (z i)
  have hw : w ∈ U := by
    exact Submodule.sum_mem U fun i _ => U.smul_mem _
      (Submodule.subset_span (Set.mem_range_self (f := v ∘ z) i))
  have hsolve : G.mulVec a = b := by
    dsimp only [a]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mulVec]
  have hr : v y - w ∈ Uᗮ := by
    suffices U ≤ (ℂ ∙ (v y - w))ᗮ by
      exact (Submodule.mem_orthogonal U _).mpr fun u hu =>
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (this hu)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [Function.comp_apply, inner_sub_right, hv, sub_eq_zero]
    simp only [w, inner_sum, inner_smul_right, hv, mul_comm (a _)]
    exact (congrFun hsolve i).symm
  have hy : Uᗮ.starProjection (v y) = v y - w := by
    have h₁ := Submodule.starProjection_eq_self_iff.mpr hr
    rw [map_sub, Submodule.starProjection_orthogonal_val (K := U) w,
      Submodule.starProjection_eq_self_iff.mpr hw, sub_self, sub_zero] at h₁
    exact h₁
  change ⟪Uᗮ.starProjection (v x), Uᗮ.starProjection (v y)⟫_ℂ = _
  rw [Uᗮ.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Uᗮ.starProjection_apply_mem _), hy,
    inner_sub_right, hv]
  simp only [multiPalm, w, inner_sum, inner_smul_right, hv, a, Matrix.mulVec, dotProduct,
    Finset.sum_mul, G, b]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sample_det_limit [Fintype κ] [DecidableEq κ] {A : ℕ → ℝ → ℝ → ℂ}
    {K : ℝ → ℝ → ℂ} (ha : ∀ x y, Tendsto (fun j => A j x y) atTop (𝓝 (K x y)))
    (w u : κ → ℝ) :
    Tendsto (fun j => (sample (A j) w u).det) atTop (𝓝 (sample K w u).det) := by
  have he : Tendsto (fun j i k => A j (w i) (u k)) atTop (𝓝 (sample K w u)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ha (w i) (u k)
  exact (continuous_id.matrix_det.tendsto _).comp he

theorem multiPalm_det_limit [Fintype κ] [DecidableEq κ] {A : ℕ → ℝ → ℝ → ℂ}
    {K : ℝ → ℝ → ℂ} (ha : ∀ x y, Tendsto (fun j => A j x y) atTop (𝓝 (K x y)))
    (z : ι → ℝ) (h : (sample K z z).det ≠ 0) (w u : κ → ℝ) :
    Tendsto (fun j => (sample (multiPalm (A j) z) w u).det) atTop
      (𝓝 (sample (multiPalm K z) w u).det) := by
  rw [multiPalm_det K z w u h]
  have hz := sample_det_limit ha z z
  apply ((sample_det_limit ha (Sum.elim z w) (Sum.elim z u)).div hz h).congr'
  filter_upwards [hz.eventually_ne h] with j hj
  exact (multiPalm_det _ _ _ _ hj).symm

theorem multiPalm_limit {A : ℕ → ℝ → ℝ → ℂ} {K : ℝ → ℝ → ℂ}
    (ha : ∀ x y, Tendsto (fun j => A j x y) atTop (𝓝 (K x y)))
    (z : ι → ℝ) (h : (sample K z z).det ≠ 0) (x y : ℝ) :
    Tendsto (fun j => multiPalm (A j) z x y) atTop (𝓝 (multiPalm K z x y)) := by
  simpa only [Matrix.det_fin_one, sample, Matrix.of_apply] using
    multiPalm_det_limit ha z h (fun _ : Fin 1 => x) (fun _ => y)

open SpectralObstruction

def sineEntry (x y : ℝ) : ℂ := Real.sinc (Real.pi * (x-y))

def centeredVector (N : ℕ) (c x : ℝ) : ClassFiber N :=
  Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) • chartClassVector N c x

def centeredGram (N : ℕ) (c x y : ℝ) : ℂ :=
  ⟪centeredVector N c x, centeredVector N c y⟫_ℂ

theorem centeredGram_limit (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (c x y : ℝ) :
    Tendsto (fun j => centeredGram (N j) c x y) atTop (𝓝 (sineEntry x y)) := by
  simp only [centeredGram, centeredVector, inner_smul_left, inner_smul_right,
    chartClassVector_inner]
  have hh : 2 * Real.pi * (x-y) / 2 = Real.pi * (x-y) := by ring
  have h := ((unfoldedResidueKernel_tendsto N hN c x y).const_mul
    (Complex.exp (-((Real.pi * y : ℝ) : ℂ) * Complex.I))).const_mul
      (starRingEnd ℂ (Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I)))
  have he : starRingEnd ℂ (Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I)) *
      (Complex.exp (-((Real.pi * y : ℝ) : ℂ) * Complex.I) *
        logPhaseKernel (2 * Real.pi * (x-y))) = sineEntry x y := by
    rw [logPhaseKernel, hh, ← mul_assoc, ← mul_assoc,
      ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    have hz : starRingEnd ℂ (-((Real.pi * x : ℝ) : ℂ) * Complex.I) +
        -((Real.pi * y : ℝ) : ℂ) * Complex.I +
        -(↑(2 * Real.pi * (x-y) : ℝ) / 2) * Complex.I = 0 := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hz, Complex.exp_zero, one_mul]
    rfl
  rw [he] at h
  exact h.congr' (Eventually.of_forall fun j => mul_left_comm _ _ _)

theorem centeredGram_multiPalm_limit (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (c : ℝ) (z : ι → ℝ) (h : (sample sineEntry z z).det ≠ 0) (x y : ℝ) :
    Tendsto (fun j => multiPalm (centeredGram (N j) c) z x y) atTop
      (𝓝 (multiPalm sineEntry z x y)) :=
  multiPalm_limit (centeredGram_limit N hN c) z h x y

/-- Actual critical zeros in the chart force simultaneous orthogonality. -/
def zeroChart (N : ℕ) (c : ℝ) (z : ι → ℝ) : Prop :=
  ∀ i, riemannZeta (criticalPoint (c + 2 * Real.pi * z i / Real.log ((N : ℝ)+1))) = 0

omit [Fintype ι] [DecidableEq ι] in
theorem legal_le_deleted {N : ℕ} {c : ℝ} {z : ι → ℝ} (hz : zeroChart N c z) :
    complexLegalClassSpace N ≤ deletedSpace (centeredVector N c) z := by
  intro v hv
  suffices Submodule.span ℂ (Set.range (centeredVector N c ∘ z)) ≤ (ℂ ∙ v)ᗮ by
    exact (Submodule.mem_orthogonal _ _).mpr fun u hu =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (this hu)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  let t := c + 2 * Real.pi * z i / Real.log ((N : ℝ)+1)
  have h : ⟪chartClassVector N t 0, v⟫_ℂ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (complexLegalClassSpace_le_palm (hz i) hv)
  have he : chartClassVector N c (z i) = chartClassVector N t 0 := by
    simp [chartClassVector, t]
  rw [Function.comp_apply, centeredVector, inner_smul_left, he, h, mul_zero]

def centeredLegal (N : ℕ) (c x y : ℝ) : ℂ :=
  ⟪(complexLegalClassSpace N).starProjection (centeredVector N c x),
    (complexLegalClassSpace N).starProjection (centeredVector N c y)⟫_ℂ

theorem legal_multi_error {N : ℕ} {c : ℝ} {z : ι → ℝ} (hz : zeroChart N c z)
    (h : (sample (centeredGram N c) z z).det ≠ 0) (x y : ℝ) :
    let P := deletedSpace (centeredVector N c) z
    let r := fun u => P.starProjection (centeredVector N c u) -
      (complexLegalClassSpace N).starProjection (centeredVector N c u)
    multiPalm (centeredGram N c) z x y - centeredLegal N c x y = ⟪r x, r y⟫_ℂ := by
  dsimp only
  rw [← multiPalm_projection (K := centeredGram N c) (centeredVector N c) z (fun _ _ => rfl) h x y]
  exact nested_gram_error _ _ (legal_le_deleted hz) _ _

end RiemannResearch.RH.Pareto.ResidueMellin
