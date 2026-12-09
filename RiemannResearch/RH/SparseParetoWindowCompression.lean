import RiemannResearch.RH.SparseParetoMellin
import RiemannResearch.Analysis.HilbertNuclearPositiveSeries
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The integral kernel and exact tail norm of the sparse Pareto Mellin compression

Source: the user-provided sparse Pareto projection note, §§2–3, for the
operator and kernel identities. We identify the actual evaluation rows with
vectors in angular-frequency L² before integrating against the window input.
The nuclear norm of the discarded compression equals its omitted local mass.
-/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace RiemannResearch.RH.Pareto.SparseMellin
open MellinFrequency

private theorem measurableSet_good : MeasurableSet {t | Good t} := by
  let g (k : ℕ) (t : ℝ) := ENNReal.ofReal (‖feature k t‖ ^ 2)
  have hg (k : ℕ) : Measurable (g k) :=
    (ENNReal.continuous_ofReal.comp ((modeFeature_continuous (index k)).norm.pow 2)).measurable
  have he : {t | Good t} = {t | (∑' k, g k t) < ⊤} := by
    ext t
    change Good t ↔ (∑' k, g k t) < ⊤
    constructor
    · intro h
      have hs : Summable (fun k => ‖feature k t‖ ^ 2) := h
      exact lt_top_iff_ne_top.mpr hs.tsum_ofReal_ne_top
    · intro h
      simpa only [g, ENNReal.toReal_ofReal (sq_nonneg _), Good] using ENNReal.summable_toReal h.ne
  rw [he]
  exact measurableSet_lt (Measurable.tsum hg) measurable_const

private theorem measurable_row_coord (k : ℕ) : Measurable (fun t => row t k) := by
  classical
  have h : (fun t => row t k) = {t | Good t}.indicator (feature k) := by
    funext t
    by_cases ht : Good t
    · simp [Set.indicator, ht, row_coord ht]
    · simp [Set.indicator, row, ht]
  rw [h]
  exact (modeFeature_continuous (index k)).measurable.indicator measurableSet_good

/-- The representative formed from the common conull set of square-summable
rows is jointly Borel measurable on the frequency plane. -/
theorem measurable_sparseKernel : Measurable (fun z : ℝ × ℝ => sparseKernel z.1 z.2) := by
  have he : (fun z : ℝ × ℝ => sparseKernel z.1 z.2) =
      fun z => ∑' k, inner ℂ (row z.2 k) (row z.1 k) := by
    funext z
    exact (lp.hasSum_inner (𝕜 := ℂ) (row z.2) (row z.1)).tsum_eq.symm
  rw [he]
  refine Measurable.tsum fun k => ?_
  have hc : Continuous (fun q : ℂ × ℂ => inner ℂ q.1 q.2) :=
    continuous_fst.inner continuous_snd
  exact hc.measurable.comp (((measurable_row_coord k).comp measurable_snd).prodMk
    ((measurable_row_coord k).comp measurable_fst))

private theorem eval_hasSum (a : CoeffSpace) (t : ℝ) :
    HasSum (fun k => a k * row t k) (inner ℂ (star (row t)) a) := by
  have he : (fun k => inner ℂ ((star (row t)) k) (a k)) = fun k => a k * row t k := by
    funext k
    change a k * star (star (row t k)) = _
    rw [star_star]
  rw [← he]
  exact lp.hasSum_inner (𝕜 := ℂ) (star (row t)) a

/-- The ℓ² synthesis vector has the row-evaluation representative almost everywhere. -/
theorem synthesis_ae_row (a : CoeffSpace) :
    ⇑(synthesis a) =ᵐ[frequencyMeasure] fun t => inner ℂ (star (row t)) a := by
  let p (N : ℕ) : Space := ∑ k ∈ Finset.range N, a k • vector k
  have hs : HasSum (fun k => a k • vector k) (synthesis a) := by
    change HasSum _ (vector_orthonormal.orthogonalFamily.linearIsometry a)
    simpa only [LinearIsometry.toSpanSingleton_apply] using
      vector_orthonormal.orthogonalFamily.hasSum_linearIsometry a
  have hp : Tendsto p atTop (𝓝 (synthesis a)) := hs.tendsto_sum_nat
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  have hsum (N : ℕ) : ⇑(p N) =ᵐ[frequencyMeasure]
      fun t => ∑ k ∈ Finset.range N, (a k • vector k : Space) t :=
    Lp.coeFn_fun_finsetSum (Finset.range N) (fun k => a k • vector k)
  have hterm (k : ℕ) : ⇑(a k • vector k : Space) =ᵐ[frequencyMeasure]
      fun t => a k * feature k t := by
    filter_upwards [Lp.coeFn_smul (a k) (vector k), vector_ae k] with t hsm hv
    exact hsm.trans (congrArg (a k * ·) hv)
  filter_upwards [hlim, ae_all_iff.2 hsum, ae_all_iff.2 hterm, good_ae] with t ht hsumt htermt hgood
  have he : (fun j => p (φ j) t) = fun j => ∑ k ∈ Finset.range (φ j), a k * row t k := by
    funext j
    calc
      _ = ∑ k ∈ Finset.range (φ j), (a k • vector k : Space) t := hsumt _
      _ = _ := Finset.sum_congr rfl (fun k _ => (htermt k).trans (by rw [row_coord hgood]))
  rw [he] at ht
  exact tendsto_nhds_unique ht ((eval_hasSum a t).tendsto_sum_nat.comp hφ.tendsto_atTop)

private theorem restricted_synthesis_ae (B : Set ℝ) (a : CoeffSpace) :
    ⇑(restriction B (synthesis a)) =ᵐ[frequencyMeasure.restrict B]
      fun t => inner ℂ (star (row t)) a :=
  (LpToLpRestrictCLM_coeFn ℂ B (synthesis a)).trans (ae_restrict_of_ae (synthesis_ae_row a))

private theorem row_pair (t u : ℝ) :
    inner ℂ (star (row u)) (star (row t)) = sparseKernel u t := by
  have hs := eval_hasSum (star (row t)) u
  have he : (fun k => (star (row t)) k * row u k) =
      fun k => inner ℂ (row t k) (row u k) := by
    funext k
    change star (row t k) * row u k = row u k * star (row t k)
    exact mul_comm _ _
  rw [he] at hs
  exact hs.unique (lp.hasSum_inner (𝕜 := ℂ) (row t) (row u))

private theorem section_inner_ae (B : Set ℝ) (f : WindowSpace B) (t : ℝ) :
    (fun u => inner ℂ ((restriction B (synthesis (star (row t)))) u) (f u))
      =ᵐ[frequencyMeasure.restrict B] fun u => sparseKernel t u * f u := by
  filter_upwards [restricted_synthesis_ae B (star (row t))] with u hu
  have hsection : (restriction B (synthesis (star (row t)))) u = sparseKernel u t :=
    hu.trans (row_pair t u)
  change inner ℂ ((restriction B (synthesis (star (row t)))) u) (f u) = _
  rw [hsection]
  change f u * star (sparseKernel u t) = sparseKernel t u * f u
  rw [sparseKernel_hermitian, mul_comm]

/-- Each kernel row times a window L² input is absolutely integrable. -/
theorem sparseKernel_mul_integrable (B : Set ℝ) (f : WindowSpace B) (t : ℝ) :
    Integrable (fun u => sparseKernel t u * f u) (frequencyMeasure.restrict B) :=
  (L2.integrable_inner (restriction B (synthesis (star (row t)))) f).congr (section_inner_ae B f t)

private theorem integral_sparseKernel (B : Set ℝ) (f : WindowSpace B) (t : ℝ) :
    (∫ u, sparseKernel t u * f u ∂(frequencyMeasure.restrict B)) =
      inner ℂ (star (row t)) (synthesis.adjoint ((restriction B).adjoint f)) := by
  calc
    _ = inner ℂ (restriction B (synthesis (star (row t)))) f :=
      (integral_congr_ae (section_inner_ae B f t).symm).trans (L2.inner_def _ _).symm
    _ = _ := by rw [synthesis.adjoint_inner_right, (restriction B).adjoint_inner_right]

/-- The row integral represents the actual window compression on its L² space. -/
theorem compression_apply_eq_kernel_integral (B : Set ℝ) (f : WindowSpace B) :
    ⇑(compression B f) =ᵐ[frequencyMeasure.restrict B]
      fun t => ∫ u, sparseKernel t u * f u ∂(frequencyMeasure.restrict B) := by
  let a := synthesis.adjoint ((restriction B).adjoint f)
  change ⇑(restriction B (synthesis a)) =ᵐ[frequencyMeasure.restrict B] _
  filter_upwards [restricted_synthesis_ae B a] with t ht
  exact ht.trans (integral_sparseKernel B f t).symm

open RiemannResearch.Analysis.HilbertNuclear

/-- On a bounded window the nuclear norm counts exactly the discarded
column mass, for every choice of truncation rank. -/
theorem compression_tail_traceNorm_eq_mass {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) (N : ℕ) :
    traceNorm (compression B - head B N) = ENNReal.ofReal (∑' n, mass B (n + N)) := by
  have hc : Summable (fun n => ‖column B (n + N)‖ ^ 2) := by
    simpa only [column_sq] using (summable_nat_add_iff N).2 (mass_summable hB)
  simpa only [column_sq] using
    traceNorm_eq_tsum_sq_of_hasSum (fun n => column B (n + N)) hc (compression_tail_hasSum hB N)

/-- The omitted mass is also the integral of the omitted squared features. -/
theorem compression_tail_traceNorm_eq_integral {B : Set ℝ} {R : ℕ}
    (hB : B ⊆ box R) (N : ℕ) :
    traceNorm (compression B - head B N) =
      ENNReal.ofReal (∫ t in B, ∑' n, ‖feature (n + N) t‖ ^ 2 ∂frequencyMeasure) := by
  rw [compression_tail_traceNorm_eq_mass hB]
  apply congrArg ENNReal.ofReal
  have hnorm : Summable (fun n => ∫ t in B, ‖‖feature (n + N) t‖ ^ 2‖ ∂frequencyMeasure) := by
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (summable_nat_add_iff N).2 (mass_summable hB)
  exact integral_tsum_of_summable_integral_norm
    (fun n => (feature_sq_integrable (n + N)).integrableOn) hnorm

/-- At rank zero the complete window mass is the integral of the kernel diagonal. -/
theorem compression_traceNorm_eq_diagonal_integral {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) :
    traceNorm (compression B) =
      ENNReal.ofReal (∫ t in B, (sparseKernel t t).re ∂frequencyMeasure) := by
  rw [diagonal_integral_eq_mass hB]
  simpa [head] using compression_tail_traceNorm_eq_mass hB 0

end RiemannResearch.RH.Pareto.SparseMellin
