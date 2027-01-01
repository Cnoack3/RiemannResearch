import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import RiemannResearch.Analysis.OrdinateSpectralKernel
import RiemannResearch.Analysis.SummableOrdinateKernel
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution
import RiemannResearch.Analysis.ZeroSamplingQuadratic

/-!
# Hermitian Gram matrices of summable spectral measures

Pass the finite identity in ZeroSamplingQuadratic.form_samplingGram to the
limit in ℂ. This supplies the exact positive expansion and matrix predicate
used by the two-prime Dirichlet trace. Repeated frequencies are allowed.
-/

noncomputable section
open Filter
open scoped Topology ComplexOrder
namespace RiemannResearch.Analysis.OrdinateSpectralKernel
open ZeroSamplingQuadratic ZeroOrdinate

variable {ι κ : Type*}

/-- An exact sum of nonnegative squared amplitudes. Its limit is the entire
complex quadratic form, including the assertion that the imaginary part is zero. -/
theorem infinite_form_hasSum (b u : κ → ℝ) (hb : Summable b) (hn : ∀ k, 0 ≤ b k)
    (s : Finset ι) (time : ι → ℝ) (a : ι → ℂ) :
    HasSum (fun k => ((b k * Complex.normSq (∑ i ∈ s, a i * phase (time i) (u k)) : ℝ) : ℂ))
      (form s (fun i j => infiniteKernel b u (time i - time j)) a) := by
  have ht (t : ℝ) : Tendsto (fun F : Finset κ => kernel F b u t) atTop
      (𝓝 (infiniteKernel b u t)) :=
    (kernelTerm_summable b u hb hn t).hasSum
  have hf : Tendsto (fun F : Finset κ =>
      form s (fun i j => kernel F b u (time i - time j)) a)
      atTop (𝓝 (form s (fun i j => infiniteKernel b u (time i - time j)) a)) := by
    unfold form
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact tendsto_const_nhds.mul (ht (time i - time j))
  refine hf.congr' (Eventually.of_forall fun F => ?_)
  have eq := form_samplingGram s F b (fun k i => phase (time i) (u k)) a
  unfold samplingGram at eq
  simpa only [kernel, phase_sub, mul_assoc, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_mul] using eq

/-- Positivity in Mathlib's Hermitian matrix sense. -/
theorem infinite_matrix_posSemidef [Finite ι] (b u : κ → ℝ) (hb : Summable b)
    (hn : ∀ k, 0 ≤ b k) (time : ι → ℝ) :
    Matrix.PosSemidef (Matrix.of fun i j => infiniteKernel b u (time i - time j)) := by
  let _ := Fintype.ofFinite ι
  have ht (t : ℝ) : Tendsto (fun F : Finset κ => kernel F b u t) atTop
      (𝓝 (infiniteKernel b u t)) :=
    (kernelTerm_summable b u hb hn t).hasSum
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star (infiniteKernel b u (time j - time i)) = infiniteKernel b u (time i - time j)
    refine tendsto_nhds_unique (ht (time j - time i)).star ?_
    refine (ht (time i - time j)).congr' (Eventually.of_forall fun F => ?_)
    change kernel F b u (time i - time j) = star (kernel F b u (time j - time i))
    rw [← kernel_neg, neg_sub]
  intro x
  have h := infinite_form_hasSum b u hb hn Finset.univ time (star x)
  have hi := Complex.continuous_im.continuousAt.tendsto.comp h
  have hre := infiniteKernel_positive_definite b u hb hn Finset.univ time (star x)
  have him : (form Finset.univ (fun i j => infiniteKernel b u (time i - time j))
      (star x)).im = 0 := by
    refine tendsto_nhds_unique hi ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun F => ?_)
    simp only [Function.comp_apply, Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]
  have hpos := Complex.nonneg_iff.mpr ⟨hre, him.symm⟩
  simpa only [form, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
    star_star, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using hpos

run_cmd do
  for decl in [``infinite_form_hasSum, ``infinite_matrix_posSemidef] do
    for ax in (← Lean.collectAxioms decl) do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected transitive axiom {ax} for {decl}"

end RiemannResearch.Analysis.OrdinateSpectralKernel
