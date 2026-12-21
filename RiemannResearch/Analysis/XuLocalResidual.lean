import RiemannResearch.Analysis.XuWindowFourier
import RiemannResearch.Analysis.XuWindowIdentity
import RiemannResearch.Analysis.XuWindowError
import RiemannResearch.Analysis.XuDistinctCharge
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic

/-!
# An explicit multiplicity witness and the second moment

Source for the scalar local inequality and derivative test:
Yuanda Xu, arXiv:2611.34546v1, Lemma 3.1 and §7.1.
The generalized explicit formula uses the bounded-variation window of
Knausgård et al. See XuWindowSources.md. All zero sums include multiplicity.
The scale here is log T, as in the window formula.
-/

noncomputable section
open MeasureTheory Zeta23
open scoped ComplexOrder Real
namespace RiemannResearch.Analysis.Xu
open LocalFormula ActualZeroOrdinate ActualZeroCollisionCertificate

def single (g : Window) : Fin 1 → Window := fun _ => g

/-- The favorable real part includes all other zeros. The imaginary
part agrees with the prime-power polynomial. -/
def localWitness (g : Window) (ψ T : ℝ) (ρ : ℂ) : ℂ :=
  ⟨1 - (Mfull (single g) ψ T ρ 0 0).re / 2, (Jwin (single g) ψ T 0 0 ρ).im⟩

def primeWitness (g : Window) (ψ T : ℝ) (ρ : ℂ) : ℂ :=
  ((1 - (Gmat (single g) ψ 0 0).re / 2 : ℝ) : ℂ) + Jwin (single g) ψ T 0 0 ρ

theorem local_at_zero {g : Window} (hg : (∫ z, g.g z) = 1) {ψ T : ℝ}
    (hp : 0 < ψ) (hT : 1 < T) (ρ : zetaZeroConfig.carrier) :
    (localWitness g ψ T ρ).re ≤ 1 - (zeroMult ρ : ℝ) / 2 := by
  have hm := (matrix_ineq_i_aux (single g) hp hT ρ).2.diag_nonneg (i := (0 : Fin 1))
  have hw : cvec (single g) 0 = 1 := hg
  have hc : ccStar (single g) 0 0 = 1 := by
    simp [ccStar, Matrix.vecMulVec, hw]
  have hh := (Complex.nonneg_iff.mp hm).1
  rw [Matrix.sub_apply, Matrix.smul_apply, hc, smul_eq_mul, mul_one,
    Complex.sub_re, Complex.natCast_re] at hh
  change 1 - (Mfull (single g) ψ T ρ 0 0).re / 2 ≤ _
  linarith only [hh]

/-- Exact signed discrepancy from the prime expression, prior to any estimate. -/
theorem local_difference (g : Window) (ψ T : ℝ) (ρ : ℂ) :
    let G := Gmat (single g) ψ 0 0
    let J := Jwin (single g) ψ T 0 0 ρ
    let A := Mfull (single g) ψ T ρ 0 0
    2 * ((primeWitness g ψ T ρ).re - (localWitness g ψ T ρ).re) =
      (A - ((lambdaGamma T ρ.im : ℂ) * G - J - star J)).re +
        (lambdaGamma T ρ.im - 1) * G.re := by
  simp [primeWitness, localWitness, Complex.star_def]
  <;> ring

theorem prime_local_bound (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : Window, (∫ z, g.g z) = 1 →
    ∀ {ψ T : ℝ}, 0 < ψ → 1 < T → ∀ ρ : zetaZeroConfig.carrier, 2 ≤ |(ρ : ℂ).im| →
      2 * ((primeWitness g ψ T ρ).re - 1) + (zeroMult ρ : ℝ) ≤
      (Real.pi * g.bvNorm) ^ 2 * errProf K ψ T (ρ : ℂ).im +
        (lambdaGamma T (ρ : ℂ).im - 1) * (Gmat (single g) ψ 0 0).re := by
  obtain ⟨K, hk, he⟩ := Mfull_err hRH
  refine ⟨K, hk, ?_⟩
  intro g hg ψ T hp hT ρ hρ
  have hu := (Complex.re_le_norm _).trans (he (single g) 0 0 hp hT ρ hρ)
  have hd := local_difference g ψ T (ρ : ℂ)
  dsimp only at hd
  have hl := local_at_zero hg hp hT ρ
  rw [sq]
  change _ ≤ (Real.pi * g.bvNorm) * (Real.pi * g.bvNorm) * errProf K ψ T (ρ : ℂ).im at hu
  linarith only [hu, hd, hl]

def residual (g : Window) (ψ t T : ℝ) (M : ℂ → ℂ) (ρ : ℂ) : ℂ :=
  1 - (t : ℂ) * localWitness g ψ T ρ - deriv riemannZeta ρ * M ρ

theorem residual_at_multiple {g : Window} (hg : (∫ z, g.g z) = 1) {ψ t T : ℝ}
    (hp : 0 < ψ) (ht : 1 ≤ t) (hT : 1 < T) (M : ℂ → ℂ)
    {ρ : ℂ} (hρ : IsNontrivialZero ρ) (hm : 2 ≤ zeroMult ρ) :
    1 + t * ((zeroMult ρ : ℝ) - 2) / 2 ≤ (residual g ψ t T M ρ).re := by
  have ha := local_at_zero hg hp hT (⟨ρ, hρ⟩ : zetaZeroConfig.carrier)
  change (localWitness g ψ T ρ).re ≤ 1 - (zeroMult ρ : ℝ) / 2 at ha
  rw [residual, deriv_vanish hρ hm, zero_mul, sub_zero]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [mul_le_mul_of_nonneg_left ha (zero_le_one.trans ht)]

theorem collision_local_of_RH (hRH : RiemannHypothesis) {g : Window}
    (hg : (∫ z, g.g z) = 1) {ψ t T : ℝ} (hp : 0 < ψ) (ht : 1 ≤ t)
    (hT : 1 < T) (M : ℂ → ℂ) :
    price t * ((actualCollision T : ℝ) - Ncount 0 T) ≤
      energy T (residual g ψ t T M) +
      2 * (price t - 1) * ((Ncount 0 T : ℝ) - N0star 0 T) :=
  collision_le_energy hRH T ht _ fun _ hρ =>
    residual_at_multiple hg hp ht hT M (mem_cutoff.mp hρ).1

/--
info: 'RiemannResearch.Analysis.Xu.prime_local_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prime_local_bound

/--
info: 'RiemannResearch.Analysis.Xu.collision_local_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collision_local_of_RH

end RiemannResearch.Analysis.Xu
