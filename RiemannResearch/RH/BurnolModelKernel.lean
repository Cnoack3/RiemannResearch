import RiemannResearch.RH.BurnolNymanHardyRange
import RiemannResearch.Analysis.InnerMultiplierProjection
import RiemannResearch.Analysis.UnitBandProjection
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The complementary Nyman kernel and the unit-delay sine kernel

Burnol's isometric Blaschke multiplier determines the projection onto the
Nyman image. Pairing the complementary evaluation vectors gives the full
two-variable model-space kernel. Its value at the real anchor is the entire
capacity defect. In the same formula the exponential inner function gives a
different projection, whose boundary correlations are the sine determinants.

Burnol, https://arxiv.org/abs/math/9910055, Lemma 2.4, supplies the Nyman
projection strategy. For the model-space kernel see A. Baranov, Ann. Inst.
Fourier 55 (2005), https://doi.org/10.5802/aif.2165. The unit-band Fourier
normalization and the correlation determinants follow the cited sources in
`Analysis.UnitBandProjection`. No random-matrix limit for zeta zeros is used.
-/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate ComplexOrder Topology
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange.Model

open RiemannResearch.RH.Pareto.PrimePowerSchur
open RiemannResearch.Analysis

/-- The Hardy model-space formula in the Laplace half-plane, away from
the vanishing denominator. Boundary diagonal values require continuation. -/
def modelKernel (θ : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (1 - θ z * conj (θ w)) / (z + conj w)

/-- Burnol's normalized product in Laplace coordinates. -/
def actualSymbol (z : ℂ) : ℂ := blaschke (z + 1 / 2)

/-- Evaluation vector for the orthogonal complement of the Nyman image. -/
def residualVector (z : RightParameter) : HalfLine :=
  evaluationVector z - nymanImage.starProjection (evaluationVector z)

private theorem projected_transform (T : Multiplier)
    (hT : T.op.toLinearMap.range = nymanImage) (z w : RightParameter) :
    laplaceTransform (nymanImage.starProjection (evaluationVector w)) z.val =
      T.symbol z.val * conj (T.symbol w.val) * (z.val + conj w.val)⁻¹ := by
  let : CompleteSpace T.op.toLinearMap.range :=
    T.op.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have he := InnerMultiplierProjection.projection_eq_of_reproducing T.op
    (evaluationVector w) (conj (T.symbol w.val)) (by
      intro x
      rw [inner_smul_left, RCLike.conj_conj, inner_evaluationVector,
        inner_evaluationVector, T.eval])
  have hp : nymanImage.starProjection (evaluationVector w) =
      T.op (conj (T.symbol w.val) • evaluationVector w) := by simpa only [hT] using he
  rw [hp, T.eval, laplaceTransform_eq_eval, map_smul, smul_eq_mul,
      ← laplaceTransform_eq_eval, laplace_evaluationVector]
  ring

/-- Exact two-point kernel of the complementary Hardy projection. -/
theorem residual_inner (z w : RightParameter) :
    inner ℂ (residualVector z) (residualVector w) = modelKernel actualSymbol z.val w.val := by
  obtain ⟨T, hT, hs⟩ := blaschke_isometric_multiplier
  have ho : inner ℂ (nymanImage.starProjection (evaluationVector z)) (residualVector w) = 0 :=
    (nymanImage.mem_orthogonal _).mp
      (Submodule.sub_starProjection_mem_orthogonal (evaluationVector w)) _
      (nymanImage.starProjection_apply_mem _)
  change inner ℂ (evaluationVector z - _) (residualVector w) = _
  rw [inner_sub_left, ho, sub_zero]
  unfold residualVector
  rw [inner_sub_right, inner_evaluationVector, inner_evaluationVector,
    laplace_evaluationVector, projected_transform T hT, hs z, hs w]
  simp only [modelKernel, actualSymbol, div_eq_mul_inv]
  ring

section
local instance : PartialOrder ℂ := RCLike.toPartialOrder

set_option backward.isDefEq.respectTransparency false in
/-- Every finite matrix of interior kernel values is positive semidefinite. -/
theorem kernel_posSemidef {ι : Type*} [Finite ι] (z : ι → RightParameter) :
    (Matrix.of (fun i j => modelKernel actualSymbol (z i).val (z j).val)).PosSemidef := by
  have he : Matrix.of (fun i j => modelKernel actualSymbol (z i).val (z j).val) =
      Matrix.gram ℂ (fun i => residualVector (z i)) := by
    ext i j
    exact (residual_inner (z i) (z j)).symm
  rw [he]
  exact Matrix.posSemidef_gram ℂ _
end

/-- At each actual right zero the complementary row is the full Cauchy row. -/
theorem residual_inner_at_rightZero (r : RightZero) (w : RightParameter) :
    inner ℂ (residualVector (zeroParameter r)) (residualVector w) =
      ((zeroParameter r).val + conj w.val)⁻¹ := by
  have hz : blaschke (r : ℂ) = 0 := by
    by_contra h
    have ho := (blaschke_analytic r.property.2).analyticOrderAt_eq_zero.mpr h
    rw [blaschke_order_rightZero] at ho
    have hm : Zeta23.zeroMult r = 0 := by exact_mod_cast ho
    exact (rightZero_mult_pos r).ne' hm
  have hs : actualSymbol (zeroParameter r).val = 0 := by
    simpa [actualSymbol, zeroParameter] using hz
  rw [residual_inner]
  simp [modelKernel, hs, one_div]

/-- The anchor in Laplace coordinates is 1/2, corresponding to Mellin s=1. -/
theorem anchor_defect :
    modelKernel actualSymbol (1/2) (1/2) =
      (1 : ℂ) - ((⨆ k, normalizedLegalTailMeanCapacity k) : ℝ) := by
  have hc : (1/2 : ℂ) + 1/2 = 1 := by norm_num
  have hb : conj (1/2 : ℂ) = 1/2 := by simp only [map_div₀, map_one, map_ofNat]
  simp only [modelKernel, actualSymbol, hc, hb, blaschke_one,
    Complex.conj_ofReal, div_one, capacity_eq_product, ← product_sq, pow_two, Complex.ofReal_mul]

theorem actualSymbol_one_of_RH (h : RiemannHypothesis) (z : ℂ) : actualSymbol z = 1 := by
  have : IsEmpty RightZero := ⟨fun r =>
    (riemannHypothesis_iff_right_half_strip_zero_free.mp h)
      r r.property.2 r.property.1.2.2 r.property.1.1⟩
  simp [actualSymbol, blaschke]

/-- Vanishing of this kernel is equivalent to RH. The reverse direction
already follows from the single anchor. -/
theorem kernel_zero_iff_RH :
    (∀ z w : RightParameter, modelKernel actualSymbol z.val w.val = 0) ↔ RiemannHypothesis := by
  constructor
  · intro h
    let c : RightParameter := ⟨1/2, by norm_num⟩
    have hc : modelKernel actualSymbol (1/2) (1/2) = 0 := h c c
    rw [anchor_defect, capacity_eq_product] at hc
    apply productSq_eq_one_iff_rh.mp
    exact_mod_cast (sub_eq_zero.mp hc).symm
  · intro h z w
    simp [modelKernel, actualSymbol_one_of_RH h]

/-- Under RH even the one-point unit-intensity normalization is impossible
for rescaled interior diagonals of this complementary kernel. -/
theorem no_unit_diagonal_limit_of_RH (h : RiemannHypothesis)
    (z : ℕ → RightParameter) (a : ℕ → ℂ) :
    ¬ Tendsto (fun n => a n * modelKernel actualSymbol (z n).val (z n).val) atTop (𝓝 1) := by
  intro hlim
  have ht : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 1) := by
    simpa only [kernel_zero_iff_RH.mpr h, mul_zero] using hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The complementary kernel of a unit time delay, written as an integral
so it remains defined on the whole boundary diagonal. -/
def delayGram (z w : ℂ) : ℂ := ∫ t in (0:ℝ)..1, Complex.exp (-(z + conj w) * (t : ℂ))

theorem delayGram_eq_model (z w : ℂ) (h : z + conj w ≠ 0) :
    delayGram z w = modelKernel (fun v => Complex.exp (-v)) z w := by
  have he : Complex.exp (-(z + conj w)) = Complex.exp (-z) * conj (Complex.exp (-w)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add, map_neg]
    congr 1
    ring
  rw [delayGram, integral_exp_mul_complex (neg_ne_zero.mpr h), modelKernel]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    he, div_neg]
  ring

/-- Coordinates with unit mean spacing and Fourier factor 2π. -/
def boundaryPoint (x : ℝ) : ℂ := ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I

theorem delay_boundary (x y : ℝ) :
    delayGram (boundaryPoint x) (boundaryPoint y) = UnitBand.kernel (1/2) (x-y) := by
  have he (t : ℝ) : -(boundaryPoint x + conj (boundaryPoint y)) * (t : ℂ) =
      ((-2 * Real.pi * t * (x-y) : ℝ) : ℂ) * Complex.I := by
    simp only [boundaryPoint, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  unfold delayGram UnitBand.kernel
  rw [show (1/2 : ℝ) - 1/2 = 0 by ring, show (1/2 : ℝ) + 1/2 = 1 by ring]
  simp_rw [he]

/-- Every finite boundary determinant for the unit delay is the unit-intensity
sine correlation determinant, including tuples with repeated points. -/
theorem delay_boundary_det {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    Matrix.det (fun i j => delayGram (boundaryPoint (x i)) (boundaryPoint (x j))) =
      Matrix.det (fun i j => (Real.sinc (Real.pi * (x i - x j)) : ℂ)) := by
  simp_rw [delay_boundary]
  exact UnitBand.kernel_det (1/2) x

end RiemannResearch.RH.Burnol.Volterra.NymanRange.Model

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.residual_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.residual_inner

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.kernel_posSemidef'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.kernel_posSemidef

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.anchor_defect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.anchor_defect

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.kernel_zero_iff_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.kernel_zero_iff_RH

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.no_unit_diagonal_limit_of_RH'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.no_unit_diagonal_limit_of_RH

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.delayGram_eq_model'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.delayGram_eq_model

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.delay_boundary_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.delay_boundary_det

/--
info: 'RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.residual_inner_at_rightZero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Burnol.Volterra.NymanRange.Model.residual_inner_at_rightZero
