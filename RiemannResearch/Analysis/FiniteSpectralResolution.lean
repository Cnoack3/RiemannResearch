import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Finite spectral projections in diagonal coordinates

The parameter sets select complete eigenspaces. This finite model is used to
audit sparse selections in the RH program; it does not identify a proposed
arithmetic generator with the zeros of zeta.

Source: the spectral-projection research agenda, Section 3. These are the
finite-dimensional spectral-theorem identities in a fixed orthonormal
eigenbasis. A change to arithmetic coordinates requires the corresponding
isometry and diagonalization theorem.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.FiniteSpectralResolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real diagonal generator in its orthonormal eigenbasis. -/
def generator (lam : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (lam i : ℂ))

/-- The spectral projection associated with a set of eigenvalues. -/
def spectralProjection (lam : ι → ℝ) (B : Set ℝ) : Matrix ι ι ℂ := by
  classical
  exact Matrix.diagonal (fun i => if lam i ∈ B then 1 else 0)

theorem diagonal_mulVec_eq (d v : ι → ℂ) :
    (Matrix.diagonal d).mulVec v = fun i => d i * v i := by
  classical
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal]

theorem spectralProjection_mul_inter (lam : ι → ℝ) (B C : Set ℝ) :
    spectralProjection lam B * spectralProjection lam C =
      spectralProjection lam (B ∩ C) := by
  classical
  simp only [spectralProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hB : lam i ∈ B <;> by_cases hC : lam i ∈ C <;> simp [hB, hC]

theorem spectralProjection_idempotent (lam : ι → ℝ) (B : Set ℝ) :
    spectralProjection lam B * spectralProjection lam B = spectralProjection lam B := by
  simpa using spectralProjection_mul_inter lam B B

omit [Fintype ι] in
theorem spectralProjection_selfadjoint (lam : ι → ℝ) (B : Set ℝ) :
    (spectralProjection lam B).IsHermitian := by
  classical
  ext i j
  simp only [spectralProjection, Matrix.conjTranspose_apply, Matrix.diagonal, Matrix.of_apply]
  split_ifs <;> simp_all

omit [Fintype ι] in
@[simp] theorem spectralProjection_univ (lam : ι → ℝ) :
    spectralProjection lam Set.univ = 1 := by
  classical
  ext i j
  simp [spectralProjection, Matrix.diagonal, Matrix.one_apply]

omit [Fintype ι] in
@[simp] theorem spectralProjection_empty (lam : ι → ℝ) :
    spectralProjection lam ∅ = 0 := by
  classical
  ext i j
  simp [spectralProjection, Matrix.diagonal]

omit [Fintype ι] in
theorem spectralProjection_compl (lam : ι → ℝ) (B : Set ℝ) :
    spectralProjection lam Bᶜ = 1 - spectralProjection lam B := by
  classical
  ext i j
  simp only [spectralProjection, Matrix.diagonal, Matrix.of_apply, Matrix.sub_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : lam i ∈ B <;> simp [hi]
  · simp [hij]

theorem generator_commutes_spectralProjection (lam : ι → ℝ) (B : Set ℝ) :
    generator lam * spectralProjection lam B = spectralProjection lam B * generator lam := by
  classical
  simp only [generator, spectralProjection, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem spectralProjection_trace (lam : ι → ℝ) (B : Set ℝ) :
    (spectralProjection lam B).trace =
      (Nat.card {i : ι // lam i ∈ B} : ℂ) := by
  classical
  simp [spectralProjection, Matrix.trace_diagonal, Finset.sum_boole,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The zero spectral projection is characterized by the kernel of the
generator: a vector lies in the kernel precisely when the projection fixes it. -/
theorem zero_spectralProjection_fixes_iff (lam : ι → ℝ) (v : ι → ℂ) :
    (generator lam).mulVec v = 0 ↔
      (spectralProjection lam {0}).mulVec v = v := by
  classical
  simp only [generator, spectralProjection, diagonal_mulVec_eq, funext_iff, Pi.zero_apply]
  constructor
  · intro h i
    by_cases hi : lam i = 0
    · simp [hi]
    · have hv : v i = 0 := (mul_eq_zero.mp (h i)).resolve_left (by simpa using hi)
      simp [hi, hv]
  · intro h i
    by_cases hi : lam i = 0
    · simp [hi]
    · have hv : v i = 0 := by simpa [hi] using (h i).symm
      simp [hv]

end RiemannResearch.Analysis.FiniteSpectralResolution

namespace RiemannResearch.Analysis.SpectralSelection

variable {ι : Type*}

/-- A coordinate selection is a spectral set precisely when it includes
whole blocks of equal eigenvalues. No finite-dimensional hypothesis is needed
for this set-theoretic characterization. -/
theorem exists_spectral_set_iff_complete_blocks (lam : ι → ℝ) (S : Set ι) :
    (∃ B : Set ℝ, S = lam ⁻¹' B) ↔
      ∀ i j, lam i = lam j → (i ∈ S ↔ j ∈ S) := by
  constructor
  · rintro ⟨B, rfl⟩ i j hij
    simp only [Set.mem_preimage, hij]
  · intro h
    refine ⟨lam '' S, ?_⟩
    ext i
    constructor
    · intro hi
      exact ⟨i, hi, rfl⟩
    · rintro ⟨j, hj, hji⟩
      exact (h j i hji).mp hj

/-- A proper coordinate subspace of a repeated eigenspace is invariant but
cannot be selected by any set of spectral values. -/
theorem constant_eigenvalue_partial_selection_not_spectral :
    ¬ ∃ B : Set ℝ, ({0} : Set (Fin 2)) = (fun _ : Fin 2 => (1 : ℝ)) ⁻¹' B := by
  intro h
  have hb := (exists_spectral_set_iff_complete_blocks
    (fun _ : Fin 2 => (1 : ℝ)) ({0} : Set (Fin 2))).mp h 0 1 rfl
  norm_num at hb

end RiemannResearch.Analysis.SpectralSelection
