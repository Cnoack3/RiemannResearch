import RiemannResearch.RH.MellinOccupationCompression
import RiemannResearch.RH.MellinPrefixHarmonicOccupations
import RiemannResearch.RH.ParetoCoreCoordinates
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The actual kernel of a positive Mellin occupation compression

Source: the user's weighted replacement of the sparse Mellin kernel. The
bounded synthesis map is evaluated through its actual continuous features.
Under pointwise square summability this gives a kernel at every real pair,
and its integral represents the actual L² compression. The legal weighted
kernel still vanishes at critical zeros. This statement does not assert
square summability of envelope-free cores at those exceptional heights.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace RiemannResearch.RH.Pareto.MellinOccupations
open MellinFrequency MellinSpectralMass PositiveOccupations
open RiemannResearch.Analysis

abbrev CoeffSpace := SquareSummableSynthesis.Coeff ℕ

def feature (θ : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (Real.sqrt (θ j) : ℂ) * modeFeature j t

theorem feature_continuous (θ : ℕ → ℝ) (j : ℕ) : Continuous (feature θ j) :=
  continuous_const.mul (modeFeature_continuous j)

theorem feature_norm_sq (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (j : ℕ) (t : ℝ) :
    ‖feature θ j t‖ ^ 2 = θ j * ‖modeFeature j t‖ ^ 2 := by
  rw [feature, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hθ0 j)]

theorem feature_sq_integrable (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (j : ℕ) :
    Integrable (fun t => ‖feature θ j t‖ ^ 2) frequencyMeasure := by
  have hi : Integrable (fun t => ‖modeFeature j t‖ ^ 2) frequencyMeasure :=
    (memLp_two_iff_integrable_sq_norm
      (modeFeature_continuous j).measurable.aestronglyMeasurable).1 (modeFeature_memLp j)
  simpa only [feature_norm_sq θ hθ0] using hi.const_mul (θ j)

theorem feature_sq_integral (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (B : Set ℝ) (j : ℕ) :
    (∫ t in B, ‖feature θ j t‖ ^ 2 ∂frequencyMeasure) =
      θ j * localMellinModeMass B j := by
  simp only [feature_norm_sq θ hθ0, integral_const_mul, localMellinModeMass]

def PointwiseSummable (θ : ℕ → ℝ) : Prop :=
  ∀ t, Summable (fun j => ‖feature θ j t‖ ^ 2)

theorem harmonic_pointwiseSummable : PointwiseSummable harmonicOccupation := by
  intro t
  simpa only [feature_norm_sq _ (fun j => (harmonicOccupation_pos j).le)] using
    harmonic_diagonal_summable t

theorem budget_pointwiseSummable : PointwiseSummable budgetOccupation := by
  intro t
  simpa only [feature_norm_sq _ (fun j => (budgetOccupation_pos j).le)] using
    budget_diagonal_summable t

theorem prefixBudget_pointwiseSummable (N : ℕ) :
    PointwiseSummable (prefixBudgetOccupation N) := by
  intro t
  simpa only [feature_norm_sq _ (fun j => (prefixBudgetOccupation_pos N j).le)] using
    prefixBudget_diagonal_summable N t

theorem prefixHarmonic_pointwiseSummable (N : ℕ) :
    PointwiseSummable (prefixHarmonicOccupation N) := by
  intro t
  have hs : Summable (fun j =>
      prefixHarmonicOccupation N j * ‖modeFeature j t‖ ^ 2) := by
    apply (summable_nat_add_iff N).mp
    have he : (fun j =>
        prefixHarmonicOccupation N (j + N) * ‖modeFeature (j + N) t‖ ^ 2) =
        (fun j => harmonicOccupation (j + N) * ‖modeFeature (j + N) t‖ ^ 2) := by
      funext j
      rw [prefixHarmonicOccupation_tail N (j + N) (by omega)]
    rw [he]
    exact (summable_nat_add_iff N).mpr (harmonic_diagonal_summable t)
  simpa only [feature_norm_sq _ (fun j => (prefixHarmonicOccupation_pos N j).le)] using hs

def row (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ) (t : ℝ) : CoeffSpace :=
  ⟨fun j => feature θ j t, (memℓp_gen_iff (by norm_num)).2 (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hpoint t)⟩

@[simp] theorem row_coord (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ) (t : ℝ) (j : ℕ) :
    row θ hpoint t j = feature θ j t := rfl

def occupationKernel (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ) (t u : ℝ) : ℂ :=
  inner ℂ (row θ hpoint u) (row θ hpoint t)

theorem occupationKernel_hasSum (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ) (t u : ℝ) :
    HasSum (fun j => feature θ j t * star (feature θ j u)) (occupationKernel θ hpoint t u) := by
  unfold occupationKernel
  change HasSum (fun j => inner ℂ (row θ hpoint u j) (row θ hpoint t j))
    (inner ℂ (row θ hpoint u) (row θ hpoint t))
  exact lp.hasSum_inner (𝕜 := ℂ) (row θ hpoint u) (row θ hpoint t)

/-- The everywhere square-summable feature representative is jointly Borel
measurable on the frequency plane. -/
theorem measurable_occupationKernel (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ) :
    Measurable (fun z : ℝ × ℝ => occupationKernel θ hpoint z.1 z.2) := by
  have he : (fun z : ℝ × ℝ => occupationKernel θ hpoint z.1 z.2) =
      fun z => ∑' j, feature θ j z.1 * star (feature θ j z.2) := by
    funext z
    exact (occupationKernel_hasSum θ hpoint z.1 z.2).tsum_eq.symm
  rw [he]
  refine Measurable.tsum fun j => ?_
  exact (((feature_continuous θ j).comp continuous_fst).mul
    ((feature_continuous θ j).comp continuous_snd).star).measurable

theorem occupationKernel_hermitian (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ) (t u : ℝ) :
    star (occupationKernel θ hpoint t u) = occupationKernel θ hpoint u t := inner_conj_symm _ _

theorem occupationKernel_diagonal (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ) (t : ℝ) :
    (occupationKernel θ hpoint t t).re = ∑' j, ‖feature θ j t‖ ^ 2 := by
  change (inner ℂ (row θ hpoint t) (row θ hpoint t)).re = _
  calc
    _ = ‖row θ hpoint t‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (row θ hpoint t)).symm
    _ = ∑' j, ‖row θ hpoint t j‖ ^ 2 := SquareSummableSynthesis.norm_sq _
    _ = _ := rfl

/-- Local mode-mass summability identifies the actual kernel diagonal
integral with the exact occupation-weighted trace series. -/
theorem occupationKernel_diagonal_integral (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hpoint : PointwiseSummable θ) (B : Set ℝ)
    (hlocal : Summable (fun j => θ j * localMellinModeMass B j)) :
    (∫ t in B, (occupationKernel θ hpoint t t).re ∂frequencyMeasure) =
      ∑' j, θ j * localMellinModeMass B j := by
  have hnorm : Summable
      (fun j => ∫ t in B, ‖‖feature θ j t‖ ^ 2‖ ∂frequencyMeasure) := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _), feature_sq_integral θ hθ0] using hlocal
  simp_rw [occupationKernel_diagonal]
  calc
    _ = ∑' j, ∫ t in B, ‖feature θ j t‖ ^ 2 ∂frequencyMeasure :=
      (integral_tsum_of_summable_integral_norm
        (fun j => (feature_sq_integrable θ hθ0 j).integrableOn) hnorm).symm
    _ = _ := tsum_congr (feature_sq_integral θ hθ0 B)

theorem compression_traceNorm_eq_diagonal_integral (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (hpoint : PointwiseSummable θ) (B : Set ℝ)
    (hlocal : Summable (fun j => θ j * localMellinModeMass B j)) :
    HilbertNuclear.traceNorm (compression θ hθ0 hθ1 B) =
      ENNReal.ofReal (∫ t in B, (occupationKernel θ hpoint t t).re ∂frequencyMeasure) := by
  rw [compression_traceNorm θ hθ0 hθ1 B hlocal,
    occupationKernel_diagonal_integral θ hθ0 hpoint B hlocal]

theorem weighted_vector_ae (θ : ℕ → ℝ) (j : ℕ) :
    ⇑(PositiveOccupation.column vector θ j : Space) =ᵐ[frequencyMeasure] feature θ j := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt (θ j) : ℂ) (vector j), vector_ae j] with t hs hv
  exact hs.trans (congrArg ((Real.sqrt (θ j) : ℂ) * ·) hv)

private theorem eval_hasSum (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ)
    (a : CoeffSpace) (t : ℝ) :
    HasSum (fun j => a j * feature θ j t) (inner ℂ (star (row θ hpoint t)) a) := by
  have he : (fun j => inner ℂ ((star (row θ hpoint t)) j) (a j)) =
      fun j => a j * feature θ j t := by
    funext j
    change a j * star (star (feature θ j t)) = _
    rw [star_star]
  rw [← he]
  exact lp.hasSum_inner (𝕜 := ℂ) (star (row θ hpoint t)) a

/-- The same bounded synthesis used by the global operator has the
pointwise feature-series representative almost everywhere. -/
theorem synthesis_ae_row (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (hpoint : PointwiseSummable θ) (a : CoeffSpace) :
    ⇑(PositiveOccupation.synthesis vector vector_orthonormal θ hθ0 hθ1 a)
      =ᵐ[frequencyMeasure] fun t => inner ℂ (star (row θ hpoint t)) a := by
  let p (N : ℕ) : Space := ∑ j ∈ Finset.range N, a j • PositiveOccupation.column vector θ j
  have hp : Tendsto p atTop
      (𝓝 (PositiveOccupation.synthesis vector vector_orthonormal θ hθ0 hθ1 a)) :=
    (PositiveOccupation.synthesis_hasSum vector vector_orthonormal θ hθ0 hθ1 a).tendsto_sum_nat
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  have hsum (N : ℕ) : ⇑(p N) =ᵐ[frequencyMeasure]
      fun t => ∑ j ∈ Finset.range N,
        (a j • PositiveOccupation.column vector θ j : Space) t :=
    Lp.coeFn_fun_finsetSum (Finset.range N) (fun j => a j • PositiveOccupation.column vector θ j)
  have hterm (j : ℕ) : ⇑(a j • PositiveOccupation.column vector θ j : Space)
      =ᵐ[frequencyMeasure] fun t => a j * feature θ j t := by
    filter_upwards [Lp.coeFn_smul (a j) (PositiveOccupation.column vector θ j),
      weighted_vector_ae θ j] with t hs hv
    exact hs.trans (congrArg (a j * ·) hv)
  filter_upwards [hlim, ae_all_iff.2 hsum, ae_all_iff.2 hterm] with t ht hsumt htermt
  have he : (fun j => p (φ j) t) =
      fun j => ∑ k ∈ Finset.range (φ j), a k * feature θ k t := by
    funext j
    exact (hsumt _).trans (Finset.sum_congr rfl (fun k _ => htermt k))
  rw [he] at ht
  exact tendsto_nhds_unique ht ((eval_hasSum θ hpoint a t).tendsto_sum_nat.comp hφ.tendsto_atTop)

private theorem restricted_synthesis_ae (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (hpoint : PointwiseSummable θ) (B : Set ℝ) (a : CoeffSpace) :
    ⇑(restriction B (PositiveOccupation.synthesis vector vector_orthonormal θ hθ0 hθ1 a))
      =ᵐ[frequencyMeasure.restrict B] fun t => inner ℂ (star (row θ hpoint t)) a :=
  (LpToLpRestrictCLM_coeFn ℂ B _).trans
    (ae_restrict_of_ae (synthesis_ae_row θ hθ0 hθ1 hpoint a))

private theorem row_pair (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ) (t u : ℝ) :
    inner ℂ (star (row θ hpoint u)) (star (row θ hpoint t)) =
      occupationKernel θ hpoint u t := by
  have hs := eval_hasSum θ hpoint (star (row θ hpoint t)) u
  have he : (fun j => (star (row θ hpoint t)) j * feature θ j u) =
      fun j => inner ℂ (row θ hpoint t j) (row θ hpoint u j) := by
    funext j
    change star (feature θ j t) * feature θ j u = feature θ j u * star (feature θ j t)
    exact mul_comm _ _
  rw [he] at hs
  exact hs.unique (lp.hasSum_inner (𝕜 := ℂ) (row θ hpoint t) (row θ hpoint u))

private theorem section_inner_ae (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (hpoint : PointwiseSummable θ)
    (B : Set ℝ) (f : WindowSpace B) (t : ℝ) :
    (fun u => inner ℂ ((restriction B (PositiveOccupation.synthesis vector vector_orthonormal
      θ hθ0 hθ1 (star (row θ hpoint t)))) u) (f u)) =ᵐ[frequencyMeasure.restrict B]
        fun u => occupationKernel θ hpoint t u * f u := by
  filter_upwards [restricted_synthesis_ae θ hθ0 hθ1 hpoint B (star (row θ hpoint t))] with u hu
  rw [hu, row_pair]
  change f u * star (occupationKernel θ hpoint u t) = _
  rw [occupationKernel_hermitian, mul_comm]

theorem occupationKernel_mul_integrable (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (hpoint : PointwiseSummable θ)
    (B : Set ℝ) (f : WindowSpace B) (t : ℝ) :
    Integrable (fun u => occupationKernel θ hpoint t u * f u) (frequencyMeasure.restrict B) :=
  (L2.integrable_inner (restriction B (PositiveOccupation.synthesis vector vector_orthonormal
    θ hθ0 hθ1 (star (row θ hpoint t)))) f).congr (section_inner_ae θ hθ0 hθ1 hpoint B f t)

private theorem integral_occupationKernel (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (hpoint : PointwiseSummable θ)
    (B : Set ℝ) (f : WindowSpace B) (t : ℝ) :
    (∫ u, occupationKernel θ hpoint t u * f u ∂(frequencyMeasure.restrict B)) =
      inner ℂ (star (row θ hpoint t))
        (PositiveOccupation.analysis vector vector_orthonormal θ hθ0 hθ1
          ((restriction B).adjoint f)) := by
  calc
    _ = inner ℂ (restriction B (PositiveOccupation.synthesis vector vector_orthonormal
        θ hθ0 hθ1 (star (row θ hpoint t)))) f :=
      (integral_congr_ae (section_inner_ae θ hθ0 hθ1 hpoint B f t).symm).trans
        (L2.inner_def _ _).symm
    _ = _ := by
      rw [← (restriction B).adjoint_inner_right, PositiveOccupation.synthesis,
        ContinuousLinearMap.adjoint_inner_left]

/-- The integral kernel represents the actual weighted window operator. -/
theorem compression_apply_eq_kernel_integral (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (hpoint : PointwiseSummable θ) (B : Set ℝ) (f : WindowSpace B) :
    ⇑(compression θ hθ0 hθ1 B f) =ᵐ[frequencyMeasure.restrict B]
      fun t => ∫ u, occupationKernel θ hpoint t u * f u ∂(frequencyMeasure.restrict B) := by
  let a := PositiveOccupation.analysis vector vector_orthonormal θ hθ0 hθ1
    ((restriction B).adjoint f)
  change ⇑(restriction B
    (PositiveOccupation.synthesis vector vector_orthonormal θ hθ0 hθ1 a)) =ᵐ[_] _
  filter_upwards [restricted_synthesis_ae θ hθ0 hθ1 hpoint B a] with t ht
  exact ht.trans (integral_occupationKernel θ hθ0 hθ1 hpoint B f t).symm

theorem occupationKernel_at_critical_zero (θ : ℕ → ℝ) (hpoint : PointwiseSummable θ)
    {t : ℝ} (hz : riemannZeta (criticalPoint t) = 0) (u : ℝ) :
    occupationKernel θ hpoint t u = 0 := by
  have hf (j : ℕ) : feature θ j t = 0 := by
    simp [feature, CorePrimeRecovery.canonicalModeSymbol_factor, zetaEnvelope, hz]
  have hr : row θ hpoint t = 0 := by
    apply lp.ext
    funext j
    exact hf j
  simp [occupationKernel, hr]

end RiemannResearch.RH.Pareto.MellinOccupations
