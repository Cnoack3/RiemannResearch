import RiemannResearch.RH.ParetoLegalCriticalPalmOrder
import RiemannResearch.Probability.ContinuousProjectionCompression
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Common coefficient representatives of the legal and reduced-Palm windows.
The window Gram is built from the actual chart features. Square-root congruence
places both matrices on the same ambient space for Loewner comparison. -/
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder
namespace RiemannResearch.RH.Pareto.ResidueMellin
open MellinFrequency (criticalPoint)
open ProbabilityTheory.ContinuousProjectionDPP (windowCompression)

def actualClassWindowGram (N : ℕ) (c : ℝ) (I : Set ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  windowCompression volume (fun r x => star (chartClassVector N c x r)) I

def classWindowRootColumn (N : ℕ) (c : ℝ) (I : Set ℝ) (i : Fin N) : ClassFiber N :=
  WithLp.toLp 2 (fun r => CFC.sqrt (actualClassWindowGram N c I) r i)

def classWindowRepresentative (N : ℕ) (c : ℝ) (I : Set ℝ) (S : Submodule ℂ (ClassFiber N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.gram ℂ (fun i => S.starProjection (classWindowRootColumn N c I i))

theorem classWindowRepresentative_pos (N : ℕ) (c : ℝ) (I : Set ℝ) (S : Submodule ℂ (ClassFiber N)) :
    (classWindowRepresentative N c I S).PosSemidef :=
  Matrix.posSemidef_gram ℂ (fun i => S.starProjection (classWindowRootColumn N c I i))

theorem actualLegalWindow_le_reducedPalm (N : ℕ) (c : ℝ)
    (hz : riemannZeta (criticalPoint c) = 0) (I : Set ℝ) :
    (classWindowRepresentative N c I (palmClassSpace N c) -
      classWindowRepresentative N c I (complexLegalClassSpace N)).PosSemidef :=
  legalPalm_projectedGram_order N c hz (classWindowRootColumn N c I)

theorem gram_classWindowRootColumn (N : ℕ) (c : ℝ) (I : Set ℝ)
    (hB : (actualClassWindowGram N c I).PosSemidef) :
    Matrix.gram ℂ (classWindowRootColumn N c I) = actualClassWindowGram N c I := by
  let B := actualClassWindowGram N c I
  let H := CFC.sqrt B
  have hH : Hᴴ = H := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have hs : H^2 = B := CFC.sq_sqrt B hB.nonneg
  calc
    Matrix.gram ℂ (classWindowRootColumn N c I) = Hᴴ * H := by
      ext i j
      rw [Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro r _
      change H r j * star (H r i) = star (H r i) * H r j
      exact mul_comm _ _
    _ = H^2 := by rw [hH, pow_two]
    _ = _ := hs

theorem one_sub_classWindowRepresentative_pos (N : ℕ) (c : ℝ) (I : Set ℝ)
    (S : Submodule ℂ (ClassFiber N)) (hB : (actualClassWindowGram N c I).PosSemidef)
    (hI : (1 - actualClassWindowGram N c I).PosSemidef) :
    (1 - classWindowRepresentative N c I S).PosSemidef := by
  have h := gram_sub_gram_classProjection S (classWindowRootColumn N c I)
  rw [gram_classWindowRootColumn N c I hB] at h
  change (actualClassWindowGram N c I - classWindowRepresentative N c I S).PosSemidef at h
  convert hI.add h using 1 <;> abel

/-- For columns U forming a frame in the actual subspace, Sylvester's identity
transfers the window determinant between its two coefficient representations. -/
theorem windowRootFrame_det {n k : ℕ} (H B : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin k) ℂ) (hH : H * H = B) (z : ℂ) :
    (1 + z • ((H*U) * (Uᴴ*H))).det = (1 + z • (Uᴴ*B*U)).det := by
  have he : (Uᴴ*H)*(H*U) = Uᴴ*B*U := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H H U, hH, Matrix.mul_assoc]
  simpa only [Matrix.smul_mul, Matrix.mul_smul, he] using
    Matrix.det_one_add_mul_comm (z • (H*U)) (Uᴴ*H)

end RiemannResearch.RH.Pareto.ResidueMellin
