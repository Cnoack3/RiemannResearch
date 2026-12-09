import RiemannResearch.Analysis.PrimeGramHilbert
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-! # Andréief's identity and the anchored simplex coefficient

The product measure proof expands both alternating determinants. The
symmetrized cube integral of the squared anchored Vandermonde has the
shift-three Hilbert moment determinant in every finite dimension.
-/
noncomputable section
open MeasureTheory Matrix Finset Set
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature

private def realSign {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ := ((Equiv.Perm.sign σ : ℤ):ℝ)
private theorem sign_smul_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : ℝ) :
    Equiv.Perm.sign σ • r = realSign σ*r := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [realSign,h]
private theorem sign_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) : realSign σ * realSign σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [realSign,h]

theorem andreief_real {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f g : Fin n → X → ℝ) (h : ∀ i j, Integrable (fun t ↦ f i t*g j t) μ) :
    (∫ x : Fin n → X, (Matrix.of fun i j ↦ f i (x j)).det *
      (Matrix.of fun i j ↦ g i (x j)).det ∂Measure.pi (fun _ ↦ μ)) =
      (n.factorial:ℝ)*(Matrix.of fun i j ↦ ∫ t,f i t*g j t ∂μ).det := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ t,f i t*g j t ∂μ
  let term := fun (σ τ : Equiv.Perm (Fin n)) (x : Fin n → X) ↦
    realSign τ*realSign σ*(∏ i, f (σ i) (x i)*g (τ i) (x i))
  have hex (x : Fin n → X) :
      (Matrix.of fun i j ↦ f i (x j)).det*(Matrix.of fun i j ↦ g i (x j)).det =
        ∑ τ, ∑ σ, term σ τ x := by
    rw [Matrix.det_apply,Matrix.det_apply]
    simp only [Finset.sum_mul,Finset.mul_sum,Matrix.of_apply,sign_smul_eq]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [term]
    rw [Finset.prod_mul_distrib]
    ring
  have hI (σ τ : Equiv.Perm (Fin n)) : Integrable (term σ τ) (Measure.pi (fun _ ↦ μ)) :=
    (Integrable.fintype_prod (fun i ↦ h (σ i) (τ i))).const_mul _
  have hval (σ τ : Equiv.Perm (Fin n)) :
      (∫ x,term σ τ x ∂Measure.pi (fun _ ↦ μ)) = realSign τ*realSign σ*∏ i,M (σ i) (τ i) := by
    unfold term
    rw [integral_const_mul,integral_fintype_prod_eq_prod (fun i t ↦ f (σ i) t*g (τ i) t)]
    rfl
  have hinner (τ : Equiv.Perm (Fin n)) :
      (∑ σ, realSign τ*realSign σ*∏ i,M (σ i) (τ i)) = M.det := by
    have he : (∑ σ,realSign σ*∏ i,M (σ i) (τ i)) = (M.submatrix id τ).det := by
      simp [Matrix.det_apply,sign_smul_eq]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum,he,Matrix.det_permute',← mul_assoc, ← show realSign τ = ((Equiv.Perm.sign τ:ℤ):ℝ) from rfl,sign_sq,one_mul]
  simp_rw [hex]
  rw [integral_finsetSum Finset.univ (fun τ _ ↦ integrable_finsetSum _ (fun σ _ ↦ hI σ τ))]
  simp_rw [integral_finsetSum Finset.univ (fun σ _ ↦ hI σ _),hval,hinner]
  simp [M,Fintype.card_perm]

def cubeVolume (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ ↦ volume.restrict (Ioc (0:ℝ) 1))

theorem anchored_vandermonde_cube (n : ℕ) :
    (∫ x : Fin n → ℝ, ((∏ j,x j)*(Matrix.vandermonde x).det)^2 ∂cubeVolume n) =
      n.factorial*(hilbertMoment 3 n).det := by
  classical
  let f := fun (i : Fin n) (x : ℝ) ↦ x^(i.val+1)
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  have hm (i j : Fin n) : Integrable (fun t ↦ f i t*f j t) μ :=
    ((show Continuous (fun t : ℝ ↦ f i t*f j t) by dsimp [f];fun_prop).intervalIntegrable 0 1).1
  have hval (i j : Fin n) : (∫ t,f i t*f j t ∂μ)=hilbertMoment 3 n i j := by
    dsimp only [μ,f]
    simp_rw [← pow_add]
    rw [← intervalIntegral.integral_of_le zero_le_one,integral_pow]
    simp [hilbertMoment]
    <;> ring
  have he (x : Fin n → ℝ) : (Matrix.of fun i j ↦ f i (x j)).det = (∏ j,x j)*(Matrix.vandermonde x).det := by
    have hmat : (Matrix.of fun i j ↦ f i (x j)) = (Matrix.vandermonde x)ᵀ * Matrix.diagonal x := by
      ext i j
      simp [f,Matrix.mul_diagonal,Matrix.vandermonde_apply,pow_succ]
    rw [hmat,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,mul_comm]
  have H := andreief_real μ f f hm
  simp_rw [he,hval] at H
  rw [show (Matrix.of fun i j ↦ hilbertMoment 3 n i j) = hilbertMoment 3 n by ext; rfl] at H
  simpa [cubeVolume,μ,pow_two] using H

theorem symmetrized_simplex_coefficient (n : ℕ) :
    (∫ x : Fin n → ℝ, ((∏ j,x j)*(Matrix.vandermonde x).det)^2 ∂cubeVolume n)/(n.factorial:ℝ) =
      (hilbertMoment 3 n).det := by
  rw [anchored_vandermonde_cube]
  field_simp

end RiemannResearch.Analysis.PrimeGramCurvature
