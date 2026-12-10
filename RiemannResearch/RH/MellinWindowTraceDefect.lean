import RiemannResearch.Analysis.PositiveOccupationTrace
import RiemannResearch.RH.MellinOccupationCompression
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Traces, squared leakage and occupation noise in Mellin windows

The domain of each Hilbert basis below is the actual restricted angular
frequency space. Summability is proved before any squared-energy sum is
used. Taking the outer window equal to the inner window computes the trace
of the compression defect. An independently chosen outer window gives the
operator identity used for nested count covariances.
-/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.MellinOccupations
open MellinFrequency MellinSpectralMass PositiveOccupations
open RiemannResearch.Analysis

def windowIntensity (θ : ℕ → ℝ) (B : Set ℝ) : ℝ :=
  ∑' j, θ j * localMellinModeMass B j

def windowNoise (θ : ℕ → ℝ) (B : Set ℝ) : ℝ :=
  ∑' j, θ j * (1 - θ j) * localMellinModeMass B j

/-- Cross-window restriction of the actual ambient operator. -/
def crossWindow (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1)
    (B D : Set ℝ) : WindowSpace B →L[ℂ] WindowSpace D :=
  (restriction D).comp ((operator θ h0 h1).comp (restriction B).adjoint)

def crossEnergy {ι : Type*} (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1)
    (B D : Set ℝ) (b : HilbertBasis ι ℂ (WindowSpace B)) : ℝ :=
  ∑' i, ‖crossWindow θ h0 h1 B D (b i)‖ ^ 2

private theorem lp_norm_sq_integral {μ : Measure ℝ} (x : Lp ℂ 2 μ) :
    ‖x‖ ^ 2 = ∫ t, ‖x t‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) x x
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

private theorem restricted_norm_sq_integral (D : Set ℝ) (x : Space) :
    ‖restriction D x‖ ^ 2 = ∫ t in D, ‖x t‖ ^ 2 ∂frequencyMeasure := by
  rw [lp_norm_sq_integral]
  exact integral_congr_ae ((LpToLpRestrictCLM_coeFn ℂ D x).mono
    fun t ht => congrArg (fun z : ℂ => ‖z‖ ^ 2) ht)

private theorem restriction_norm_partition {D : Set ℝ} (hD : MeasurableSet D) (x : Space) :
    ‖restriction D x‖ ^ 2 + ‖restriction Dᶜ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [restricted_norm_sq_integral, restricted_norm_sq_integral, lp_norm_sq_integral]
  exact integral_add_compl hD
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).1 (Lp.memLp x))

theorem windowSquare_summable (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1)
    (B : Set ℝ) (hloc : Summable (fun j => θ j * localMellinModeMass B j)) :
    Summable (fun j => θ j ^ 2 * localMellinModeMass B j) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (localMellinModeMass_nonneg B j))
    (fun j => mul_le_mul_of_nonneg_right (PositiveOccupation.squareWeight_le θ h0 h1 j)
      (localMellinModeMass_nonneg B j)) hloc

theorem windowNoise_hasSum (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j) (h1 : ∀ j, θ j ≤ 1)
    (B : Set ℝ) (hloc : Summable (fun j => θ j * localMellinModeMass B j)) :
    HasSum (fun j => θ j * (1 - θ j) * localMellinModeMass B j)
      (windowIntensity θ B - windowIntensity (fun j => θ j ^ 2) B) := by
  rw [show (fun j => θ j * (1 - θ j) * localMellinModeMass B j) =
      fun j => θ j * localMellinModeMass B j - θ j ^ 2 * localMellinModeMass B j by
    funext j; ring]
  exact hloc.hasSum.sub (windowSquare_summable θ h0 h1 B hloc).hasSum

theorem crossEnergy_summable {ι : Type*} (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j)
    (h1 : ∀ j, θ j ≤ 1) (B D : Set ℝ) (b : HilbertBasis ι ℂ (WindowSpace B))
    (hloc : Summable (fun j => θ j * localMellinModeMass B j)) :
    Summable (fun i => ‖crossWindow θ h0 h1 B D (b i)‖ ^ 2) := by
  have hr : Summable (fun j => θ j * ‖restriction B (vector j)‖ ^ 2) := by
    simpa only [restricted_vector_sq] using hloc
  have hs := (PositiveOccupation.restricted_image_hasSum vector vector_orthonormal
    θ h0 h1 (restriction B) b hr).summable
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hs
  intro i
  let y := operator θ h0 h1 ((restriction B).adjoint (b i))
  change ‖restriction D y‖ ^ 2 ≤ ‖y‖ ^ 2
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ((restriction D).le_opNorm y).trans
    ((mul_le_mul_of_nonneg_right (restriction_norm_le_one D) (norm_nonneg y)).trans_eq (one_mul _))

/-- Exact trace balance for two actual windows. For nested windows the left
side is the determinantal covariance statistic. -/
theorem crossWindow_trace_balance {ι : Type*} (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j)
    (h1 : ∀ j, θ j ≤ 1) (B D : Set ℝ) (hD : MeasurableSet D)
    (b : HilbertBasis ι ℂ (WindowSpace B))
    (hloc : Summable (fun j => θ j * localMellinModeMass B j)) :
    windowIntensity θ B - crossEnergy θ h0 h1 B D b =
      windowNoise θ B + crossEnergy θ h0 h1 B Dᶜ b := by
  have hr : Summable (fun j => θ j * ‖restriction B (vector j)‖ ^ 2) := by
    simpa only [restricted_vector_sq] using hloc
  have hf := PositiveOccupation.restricted_image_hasSum vector vector_orthonormal
    θ h0 h1 (restriction B) b hr
  have hs := (crossEnergy_summable θ h0 h1 B D b hloc).hasSum.add
    (crossEnergy_summable θ h0 h1 B Dᶜ b hloc).hasSum
  have hpair : crossEnergy θ h0 h1 B D b + crossEnergy θ h0 h1 B Dᶜ b =
      windowIntensity (fun j => θ j ^ 2) B := by
    unfold windowIntensity
    simp only [restricted_vector_sq] at hf
    apply hs.unique
    convert hf using 1
    funext i
    exact restriction_norm_partition hD _
  have hn : windowNoise θ B = windowIntensity θ B - windowIntensity (fun j => θ j ^ 2) B :=
    (windowNoise_hasSum θ h0 h1 B hloc).tsum_eq
  linarith

/-- The basis trace of C minus C squared. The last term is the squared
Hilbert–Schmidt norm from the window to its complement. -/
theorem compression_defect_trace {ι : Type*} (θ : ℕ → ℝ) (h0 : ∀ j, 0 ≤ θ j)
    (h1 : ∀ j, θ j ≤ 1) (B : Set ℝ) (hB : MeasurableSet B)
    (b : HilbertBasis ι ℂ (WindowSpace B))
    (hloc : Summable (fun j => θ j * localMellinModeMass B j)) :
    let C := compression θ h0 h1 B
    HasSum (fun i => (inner ℂ (b i) ((C - C.comp C) (b i))).re)
      (windowNoise θ B + crossEnergy θ h0 h1 B Bᶜ b) := by
  let C := compression θ h0 h1 B
  have hr : Summable (fun j => θ j * ‖restriction B (vector j)‖ ^ 2) := by
    simpa only [restricted_vector_sq] using hloc
  have htrace : HasSum (fun i => (inner ℂ (b i) (C (b i))).re) (windowIntensity θ B) := by
    simpa only [C, compression, windowIntensity, restricted_vector_sq] using
      PositiveOccupation.compression_basis_hasSum vector vector_orthonormal θ h0 h1
        (restriction B) b hr
  change HasSum (fun i => (inner ℂ (b i) ((C - C.comp C) (b i))).re) _
  rw [← crossWindow_trace_balance θ h0 h1 B B hB b hloc]
  have hs := htrace.sub (crossEnergy_summable θ h0 h1 B B b hloc).hasSum
  have heq (i : ι) : (inner ℂ (b i) ((C - C.comp C) (b i))).re =
      (inner ℂ (b i) (C (b i))).re - ‖crossWindow θ h0 h1 B B (b i)‖ ^ 2 := by
    change (inner ℂ (b i) (C (b i) - C (C (b i)))).re =
      (inner ℂ (b i) (C (b i))).re - ‖C (b i)‖ ^ 2
    have he : inner ℂ (C (b i)) (C (b i)) = inner ℂ (b i) (C (C (b i))) :=
      (compression_positive θ h0 h1 B).isSymmetric _ _
    rw [inner_sub_right, Complex.sub_re, ← he, norm_sq_eq_re_inner (𝕜 := ℂ) (C (b i))]
    rfl
  simp_rw [heq]
  exact hs

theorem harmonicCompression_defect_trace {ι : Type*} (B : Set ℝ) (hB : MeasurableSet B)
    [IsFiniteMeasure (frequencyMeasure.restrict B)] (b : HilbertBasis ι ℂ (WindowSpace B)) :
    let C := harmonicCompression B
    HasSum (fun i => (inner ℂ (b i) ((C - C.comp C) (b i))).re)
      (windowNoise harmonicOccupation B +
        crossEnergy harmonicOccupation (fun j => (harmonicOccupation_pos j).le)
          harmonicOccupation_le_one B Bᶜ b) :=
  compression_defect_trace _ _ _ B hB b (harmonic_local_mass_summable B)

end RiemannResearch.RH.Pareto.MellinOccupations
