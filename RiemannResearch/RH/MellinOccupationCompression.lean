import RiemannResearch.Analysis.PositiveOccupationOperator
import RiemannResearch.RH.MellinPrefixBudget
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Actual all-mode Mellin occupation operators and window compressions

Source: the user's positive-occupation replacement for the sparse Pareto
projection. The global operator is constructed on angular-frequency L²
from the actual conductor-ordered Mellin modes. It needs only occupations
in [0,1]. Harmonic and budget local mass estimates give actual nuclear
window operators with exact discarded-tail norms. The probability law on
infinite configurations is a separate construction.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace RiemannResearch.RH.Pareto.MellinOccupations
open MellinFrequency MellinSpectralMass PositiveOccupations
open RiemannResearch.Analysis
open HilbertNuclear

abbrev Space := Lp ℂ 2 frequencyMeasure
abbrev WindowSpace (B : Set ℝ) := Lp ℂ 2 (frequencyMeasure.restrict B)

def vector (j : ℕ) : Space := (modeFeature_memLp j).toLp (modeFeature j)

theorem vector_ae (j : ℕ) : (vector j : ℝ → ℂ) =ᵐ[frequencyMeasure] modeFeature j :=
  (modeFeature_memLp j).coeFn_toLp

theorem vector_orthonormal : Orthonormal ℂ vector := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def, ← frequencyMeasure_gram i j]
  apply integral_congr_ae
  filter_upwards [vector_ae i, vector_ae j] with t hi hj
  rw [hi, hj]
  simp [RCLike.inner_apply, mul_comm]

def operator (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    Space →L[ℂ] Space := PositiveOccupation.operator vector vector_orthonormal θ hθ0 hθ1

theorem operator_positive (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    (operator θ hθ0 hθ1).IsPositive :=
  PositiveOccupation.operator_positive vector vector_orthonormal θ hθ0 hθ1

theorem operator_norm_le_one (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) :
    ‖operator θ hθ0 hθ1‖ ≤ 1 :=
  PositiveOccupation.operator_norm_le_one vector vector_orthonormal θ hθ0 hθ1

theorem operator_mode (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (j : ℕ) :
    operator θ hθ0 hθ1 (vector j) = (θ j : ℂ) • vector j :=
  PositiveOccupation.operator_eigenvector vector vector_orthonormal θ hθ0 hθ1 j

theorem operator_kernel_iff (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (f : Space) :
    operator θ (fun j => (hθ j).le) hθ1 f = 0 ↔ ∀ j, inner ℂ (vector j) f = 0 :=
  PositiveOccupation.operator_eq_zero_iff_modes vector vector_orthonormal θ hθ hθ1 f

theorem operator_range_closure (θ : ℕ → ℝ) (hθ : ∀ j, 0 < θ j)
    (hθ1 : ∀ j, θ j ≤ 1) :
    (LinearMap.range (operator θ (fun j => (hθ j).le) hθ1).toLinearMap).topologicalClosure =
      (Submodule.span ℂ (Set.range vector)).topologicalClosure :=
  PositiveOccupation.operator_range_closure vector vector_orthonormal θ hθ hθ1

def restriction (B : Set ℝ) : Space →L[ℂ] WindowSpace B :=
  LpToLpRestrictCLM ℝ ℂ ℂ frequencyMeasure 2 B

theorem restriction_norm_le_one (B : Set ℝ) : ‖restriction B‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖((Lp.memLp f).restrict B).toLp f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_Lp_toLp_restrict_le B f

def weightedColumn (θ : ℕ → ℝ) (B : Set ℝ) (j : ℕ) : WindowSpace B :=
  restriction B (PositiveOccupation.column vector θ j)

theorem restricted_vector_ae (B : Set ℝ) (j : ℕ) :
    (restriction B (vector j) : ℝ → ℂ) =ᵐ[frequencyMeasure.restrict B] modeFeature j :=
  (LpToLpRestrictCLM_coeFn ℂ B (vector j)).trans (ae_restrict_of_ae (vector_ae j))

theorem restricted_vector_sq (B : Set ℝ) (j : ℕ) :
    ‖restriction B (vector j)‖ ^ 2 = localMellinModeMass B j := by
  have h := L2.inner_def (𝕜 := ℂ) (restriction B (vector j)) (restriction B (vector j))
  simp only [inner_self_eq_norm_sq_to_K] at h
  calc
    _ = ∫ t, ‖restriction B (vector j) t‖ ^ 2 ∂(frequencyMeasure.restrict B) := by
      exact_mod_cast h
    _ = _ := integral_congr_ae ((restricted_vector_ae B j).mono fun t ht =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)

theorem weightedColumn_sq (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (B : Set ℝ) (j : ℕ) :
    ‖weightedColumn θ B j‖ ^ 2 = θ j * localMellinModeMass B j := by
  rw [weightedColumn, PositiveOccupation.column, map_smul, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hθ0 j), restricted_vector_sq]

def compression (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1)
    (B : Set ℝ) : WindowSpace B →L[ℂ] WindowSpace B :=
  PositiveOccupation.compression vector vector_orthonormal θ hθ0 hθ1 (restriction B)

def head (θ : ℕ → ℝ) (B : Set ℝ) (N : ℕ) : WindowSpace B →L[ℂ] WindowSpace B :=
  PositiveOccupation.head vector θ (restriction B) N

theorem compression_positive (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (B : Set ℝ) : (compression θ hθ0 hθ1 B).IsPositive := by
  let S := (restriction B).comp
    (PositiveOccupation.synthesis vector vector_orthonormal θ hθ0 hθ1)
  have he : compression θ hθ0 hθ1 B = S.comp S.adjoint := by
    simp only [compression, PositiveOccupation.compression, PositiveOccupation.operator,
      PositiveOccupation.synthesis, S, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  rw [he]
  exact S.isPositive_self_comp_adjoint

theorem compression_norm_le_one (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (B : Set ℝ) : ‖compression θ hθ0 hθ1 B‖ ≤ 1 := by
  have hR := restriction_norm_le_one B
  have hA := operator_norm_le_one θ hθ0 hθ1
  have hRa : ‖(restriction B).adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hR
  calc
    ‖compression θ hθ0 hθ1 B‖ ≤ ‖restriction B‖ *
        (‖operator θ hθ0 hθ1‖ * ‖(restriction B).adjoint‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * 1) := mul_le_mul hR
      (mul_le_mul hA hRa (norm_nonneg _) zero_le_one)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = 1 := by norm_num

theorem compression_hasSum (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (B : Set ℝ)
    (hlocal : Summable (fun j => θ j * localMellinModeMass B j)) :
    HasSum (fun j => SquareSummableSynthesis.rankOne
      (weightedColumn θ B j) (weightedColumn θ B j))
      (compression θ hθ0 hθ1 B) := by
  have hc : Summable (fun j => ‖weightedColumn θ B j‖ ^ 2) := by
    simpa only [weightedColumn_sq θ hθ0] using hlocal
  exact PositiveOccupation.compression_hasSum vector vector_orthonormal θ hθ0 hθ1
    (restriction B) hc

theorem compression_traceNorm (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (B : Set ℝ)
    (hlocal : Summable (fun j => θ j * localMellinModeMass B j)) :
    traceNorm (compression θ hθ0 hθ1 B) =
      ENNReal.ofReal (∑' j, θ j * localMellinModeMass B j) := by
  have hc : Summable (fun j => ‖weightedColumn θ B j‖ ^ 2) := by
    simpa only [weightedColumn_sq θ hθ0] using hlocal
  simpa only [weightedColumn_sq θ hθ0] using
    traceNorm_eq_tsum_sq_of_hasSum (weightedColumn θ B) hc
      (compression_hasSum θ hθ0 hθ1 B hlocal)

theorem compression_tail_traceNorm (θ : ℕ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθ1 : ∀ j, θ j ≤ 1) (B : Set ℝ)
    (hlocal : Summable (fun j => θ j * localMellinModeMass B j)) (N : ℕ) :
    traceNorm (compression θ hθ0 hθ1 B - head θ B N) =
      ENNReal.ofReal (∑' j, θ (j + N) * localMellinModeMass B (j + N)) := by
  have hc : Summable (fun j => ‖weightedColumn θ B j‖ ^ 2) := by
    simpa only [weightedColumn_sq θ hθ0] using hlocal
  have h := PositiveOccupation.compression_tail_traceNorm vector vector_orthonormal
    θ hθ0 hθ1 (restriction B) hc N
  change traceNorm (compression θ hθ0 hθ1 B - head θ B N) =
    ENNReal.ofReal (∑' j, ‖weightedColumn θ B (j + N)‖ ^ 2) at h
  simpa only [weightedColumn_sq θ hθ0] using h

def harmonicCompression (B : Set ℝ) : WindowSpace B →L[ℂ] WindowSpace B :=
  compression harmonicOccupation (fun j => (harmonicOccupation_pos j).le)
    harmonicOccupation_le_one B

theorem harmonicCompression_traceNorm (B : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] :
    traceNorm (harmonicCompression B) = ENNReal.ofReal (harmonicLocalMass B) :=
  compression_traceNorm harmonicOccupation (fun j => (harmonicOccupation_pos j).le)
    harmonicOccupation_le_one B (harmonic_local_mass_summable B)

theorem harmonicCompression_nuclear (B : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] : traceNorm (harmonicCompression B) < ⊤ := by
  rw [harmonicCompression_traceNorm]
  exact ENNReal.ofReal_lt_top

theorem harmonicCompression_traceNorm_le (B : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] :
    traceNorm (harmonicCompression B) ≤
      ENNReal.ofReal ((4 * Real.log 2 + 260) * frequencyMeasure.real B) := by
  rw [harmonicCompression_traceNorm]
  exact ENNReal.ofReal_le_ofReal (harmonicLocalMass_le B)

theorem harmonicCompression_traceNorm_tendsto_zero (B : ℕ → Set ℝ)
    (hfinite : ∀ n, IsFiniteMeasure (frequencyMeasure.restrict (B n)))
    (hsize : Tendsto (fun n => frequencyMeasure.real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => traceNorm (harmonicCompression (B n))) atTop (𝓝 0) := by
  have he (n : ℕ) : traceNorm (harmonicCompression (B n)) =
      ENNReal.ofReal (harmonicLocalMass (B n)) := by
    let _ := hfinite n
    exact harmonicCompression_traceNorm (B n)
  simp_rw [he]
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp (harmonicLocalMass_tendsto_zero B hfinite hsize)

def budgetCompression (B : Set ℝ) : WindowSpace B →L[ℂ] WindowSpace B :=
  compression budgetOccupation (fun j => (budgetOccupation_pos j).le) budgetOccupation_le_one B

theorem budgetCompression_tail_bound (B : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] (N : ℕ) :
    traceNorm (budgetCompression B - head budgetOccupation B N) ≤
      ENNReal.ofReal (2 * frequencyMeasure.real B * (1 / 2 : ℝ) ^ N) := by
  rw [budgetCompression, compression_tail_traceNorm _ _ _ _ (budget_local_mass_summable B)]
  exact ENNReal.ofReal_le_ofReal (budgetLocalMass_tail_le B N)

def prefixBudgetCompression (N : ℕ) (B : Set ℝ) : WindowSpace B →L[ℂ] WindowSpace B :=
  compression (prefixBudgetOccupation N) (fun j => (prefixBudgetOccupation_pos N j).le)
    (prefixBudgetOccupation_le_one N) B

theorem prefixBudgetCompression_traceNorm (N : ℕ) (B : Set ℝ)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] :
    traceNorm (prefixBudgetCompression N B) = ENNReal.ofReal (prefixBudgetLocalMass N B) :=
  compression_traceNorm (prefixBudgetOccupation N) (fun j => (prefixBudgetOccupation_pos N j).le)
    (prefixBudgetOccupation_le_one N) B (prefixBudget_local_mass_summable N B)

theorem prefixBudgetCompression_traceNorm_tendsto_zero (N : ℕ → ℕ) (B : ℕ → Set ℝ)
    (hfinite : ∀ n, IsFiniteMeasure (frequencyMeasure.restrict (B n)))
    (hbudget : Tendsto (fun n => frequencyMeasure.real (B n) *
      (4 * Real.log ((N n : ℝ) + 1) + 258)) atTop (𝓝 0)) :
    Tendsto (fun n => traceNorm (prefixBudgetCompression (N n) (B n))) atTop (𝓝 0) := by
  have he (n : ℕ) : traceNorm (prefixBudgetCompression (N n) (B n)) =
      ENNReal.ofReal (prefixBudgetLocalMass (N n) (B n)) := by
    let _ := hfinite n
    exact prefixBudgetCompression_traceNorm (N n) (B n)
  simp_rw [he]
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp
      (prefixBudgetLocalMass_tendsto_zero N B hfinite hbudget)

end RiemannResearch.RH.Pareto.MellinOccupations
