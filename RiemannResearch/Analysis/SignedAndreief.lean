import RiemannResearch.Analysis.PrimeGramAndreief
import RiemannResearch.Analysis.VandermondeParity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! # Signed Andréief integrals and saturation

Source for the product integral: Andréief's identity as developed in
PrimeGramAndreief. The column multiplier is the observation weight.
On exactly as many sites as rows, its normalized determinant loses all
dependence on the choice of nonsingular features.
-/

noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix
namespace RiemannResearch.Analysis.VandermondeParity
open RiemannResearch.Analysis.PrimeGramCurvature

variable {n : ℕ} {Ω : Type*}

/-- Feature evaluation with sites in columns. -/
def evaluation (f : Fin n → Ω → ℂ) (x : Fin n → Ω) :=
  Matrix.of fun i j => f i (x j)

variable [MeasurableSpace Ω]

def weightedGram (μ : Measure Ω) (f : Fin n → Ω → ℂ) (w : Ω → ℂ) :=
  Matrix.of fun i j => ∫ t, (f i t * w t) * starRingEnd ℂ (f j t) ∂μ

theorem signed_andreief (μ : Measure Ω) [SigmaFinite μ] (f : Fin n → Ω → ℂ)
    (w : Ω → ℂ)
    (h : ∀ i j, Integrable (fun t => (f i t * w t) * starRingEnd ℂ (f j t)) μ) :
    (∫ x : Fin n → Ω, (∏ j, w (x j)) * (↑(‖(evaluation f x).det‖ ^ 2) : ℂ)
      ∂Measure.pi (fun _ => μ)) = (n.factorial : ℂ) * (weightedGram μ f w).det := by
  refine Eq.trans ?_ (andreief_integral μ (fun i t => f i t * w t)
    (fun j t => starRingEnd ℂ (f j t)) h)
  apply integral_congr_ae
  filter_upwards with x
  have hc : (Matrix.of fun i j => starRingEnd ℂ (f i (x j))) = ((evaluation f x)ᴴ)ᵀ := by
    ext i j
    rfl
  have hw : (Matrix.of fun i j => f i (x j) * w (x j)) =
      evaluation f x * diagonal (fun j => w (x j)) := by
    ext i j
    rw [mul_diagonal]
    rfl
  rw [hc, hw, det_transpose, det_conjTranspose, det_mul, det_diagonal,
    Complex.sq_norm, ← Complex.mul_conj]
  change _ = _ * starRingEnd ℂ _
  ring

/-- The determinant identity also holds when the feature matrix is singular. -/
theorem square_identity (B : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    (B * diagonal w * Bᴴ).det = (∏ j, w j) * (B * Bᴴ).det := by
  rw [det_mul, det_mul, det_diagonal, det_mul]
  ring

/-- At full rank the normalized signed observation is basis-independent. -/
theorem saturated (B : Matrix (Fin n) (Fin n) ℂ) (hb : B.det ≠ 0) (w : Fin n → ℂ) :
    (B * diagonal w * Bᴴ).det / (B * Bᴴ).det = ∏ j, w j := by
  rw [square_identity, mul_div_cancel_right₀]
  rw [det_mul, det_conjTranspose]
  exact mul_ne_zero hb (star_ne_zero.mpr hb)

theorem signed_ratio {m : ℕ} {A : Fin (m * 2) → ℝ} {X : Fin n → ℝ}
    (ha : StrictMono A) (hx : StrictMono X) (hne : ∀ j i, X j ≠ A i)
    (B : Matrix (Fin n) (Fin n) ℂ) (hb : B.det ≠ 0) :
    (B * diagonal (fun j => (weight A (X j) : ℂ)) * Bᴴ).det / (B * Bᴴ).det =
      (Real.sign (vandermonde (Fin.append A X)).det : ℂ) := by
  rw [saturated B hb, orientation ha hx hne, Complex.ofReal_prod]

end RiemannResearch.Analysis.VandermondeParity
