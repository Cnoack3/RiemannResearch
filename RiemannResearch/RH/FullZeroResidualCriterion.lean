import Mathlib.Analysis.InnerProductSpace.Adjoint
import RiemannResearch.Analysis.GramResidualBound
import RiemannResearch.Analysis.PartialSymmetricResidual
import RiemannResearch.Analysis.SymmetricResidualBound
import RiemannResearch.RH.RiemannHypothesisStrip
import RiemannResearch.RH.WeilExplicitFormula.Defs
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Tactic.Linarith

/-!
# Full-zero residual criteria for the Riemann hypothesis

The existing parameter `Zeta23.gammaOf rho = (rho - 1/2) / I` retains
horizontal displacement. No new parameter alias is introduced.
The conclusions below are conditional implications: the all-zero residual
estimates are explicit hypotheses. They do not follow from an orthogonal
projection, a real-ordinate model, or a sine-kernel limit alone.

This module consumes the exact residual identities from
`Analysis.SymmetricResidualBound`, `Analysis.PartialSymmetricResidual`, and
`Analysis.GramResidualBound` and the project's proved equivalence between
Mathlib's RH and the open-strip version.
-/

noncomputable section

open Filter
open scoped Topology

namespace RiemannResearch.RH.FullZeroResidual

open RiemannResearch.Analysis.SpectralResidual

/-- Reality of the existing full zero parameter detects horizontal
displacement. The component calculation is kept local to avoid importing
the heavier zero-summability development merely for its component lemmas. -/
theorem gammaOf_im_eq_zero_iff (ρ : ℂ) :
    (Zeta23.gammaOf ρ).im = 0 ↔ ρ.re = 1 / 2 := by
  have him : (Zeta23.gammaOf ρ).im = 1 / 2 - ρ.re := by
    simp [Zeta23.gammaOf, Complex.div_I]
  rw [him]
  constructor <;> intro h <;> linarith

/-- Every actual nontrivial zero has a real full parameter exactly under RH.
The existing project definition includes the actual zeta equation and the
open critical strip. -/
theorem all_gammaOf_real_iff_rh :
    (∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ →
      (Zeta23.gammaOf ρ).im = 0) ↔ RiemannHypothesis := by
  constructor
  · intro h
    apply RiemannResearch.RH.riemannHypothesis_iff_strip_zeros_on_line.mpr
    intro ρ hz h0 h1
    exact (gammaOf_im_eq_zero_iff ρ).mp (h ρ ⟨hz, h0, h1⟩)
  · intro hRH ρ hρ
    apply (gammaOf_im_eq_zero_iff ρ).mpr
    exact Zeta23.RH_implies_on_line hRH hρ

/-- A vanishing normalized residual for every actual full zero parameter
forces RH. The spaces and symmetric models may vary with the index. -/
theorem full_zero_residual_implies_rh
    {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)]
    [∀ n, InnerProductSpace ℂ (F n)]
    (A : ∀ n, F n →ₗ[ℂ] F n) (hA : ∀ n, (A n).IsSymmetric)
    (hdetect : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ →
      ∃ v : ∀ n, F n, (∀ n, v n ≠ 0) ∧
        Tendsto (fun n =>
          ‖A n (v n) - Zeta23.gammaOf ρ • v n‖ / ‖v n‖)
          atTop (𝓝 0)) : RiemannHypothesis := by
  apply all_gammaOf_real_iff_rh.mp
  intro ρ hρ
  obtain ⟨v, hv, hlim⟩ := hdetect ρ hρ
  exact im_eq_zero_of_symmetric_residual_tendsto A hA v
    (Zeta23.gammaOf ρ) hv hlim

/-- A partial-operator version of the all-zero reduction. Each detecting
vector belongs to the corresponding operator domain, and every residual
and normalization is measured in the ambient space. -/
theorem full_zero_partial_residual_implies_rh
    {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)]
    [∀ n, InnerProductSpace ℂ (F n)]
    (A : ∀ n, F n →ₗ.[ℂ] F n)
    (hA : ∀ n, (A n).IsFormalAdjoint (A n))
    (hdetect : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ →
      ∃ v : ∀ n, (A n).domain, (∀ n, (v n : F n) ≠ 0) ∧
        Tendsto (fun n =>
          ‖A n (v n) - Zeta23.gammaOf ρ • (v n : F n)‖ /
            ‖(v n : F n)‖) atTop (𝓝 0)) : RiemannHypothesis := by
  apply all_gammaOf_real_iff_rh.mp
  intro ρ hρ
  obtain ⟨v, hv, hlim⟩ := hdetect ρ hρ
  exact im_eq_zero_of_partial_symmetric_residual_tendsto A hA v
    (Zeta23.gammaOf ρ) hv hlim

/-- The same all-zero reduction using exact Gram energies. This permits
semidefinite Gram maps, but each detecting vector has positive Gram energy. -/
theorem full_zero_gram_residual_implies_rh
    {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)]
    [∀ n, InnerProductSpace ℂ (F n)]
    (H G : ∀ n, F n →ₗ[ℂ] F n)
    (hH : ∀ n, (H n).IsSymmetric) (hG : ∀ n, (G n).IsSymmetric)
    (hdetect : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ →
      ∃ c : ∀ n, F n,
        (∀ n, 0 < (inner ℂ (c n) (G n (c n))).re) ∧
        Tendsto (fun n =>
          ‖c n‖ * ‖H n (c n) - Zeta23.gammaOf ρ • G n (c n)‖ /
            (inner ℂ (c n) (G n (c n))).re) atTop (𝓝 0)) :
    RiemannHypothesis := by
  apply all_gammaOf_real_iff_rh.mp
  intro ρ hρ
  obtain ⟨c, henergy, hlim⟩ := hdetect ρ hρ
  exact im_eq_zero_of_gram_residual_ratio_tendsto H G hH hG c
    (Zeta23.gammaOf ρ) henergy hlim

/-- Finite Hermitian matrices may vary in dimension. The Euclidean-space
realization gives the correct vector norm for each rank. -/
theorem full_zero_matrix_residual_implies_rh {d : ℕ → ℕ}
    (A : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℂ)
    (hA : ∀ n, (A n).IsHermitian)
    (hdetect : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ →
      ∃ v : ∀ n, EuclideanSpace ℂ (Fin (d n)), (∀ n, v n ≠ 0) ∧
        Tendsto (fun n => ‖(A n).toEuclideanLin (v n) - Zeta23.gammaOf ρ • v n‖ / ‖v n‖)
          atTop (𝓝 0)) :
    RiemannHypothesis :=
  full_zero_residual_implies_rh (fun n => (A n).toEuclideanLin)
    (fun n => Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA n)) hdetect

end RiemannResearch.RH.FullZeroResidual
