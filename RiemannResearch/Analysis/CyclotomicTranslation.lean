import RiemannResearch.Analysis.CyclotomicCharacters
import RiemannResearch.Analysis.CyclotomicFourier
import RiemannResearch.Analysis.CyclotomicIrreducible
import RiemannResearch.Analysis.CyclotomicMultiplicity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The local Euler polynomial as a translation determinant

On the units of the prime-to-p part of the level, multiplication by p
acts by translation on complex L². Its eigenvectors are the normalized
irreducible characters, and the Ramanujan count is the eigenspace dimension.
-/

noncomputable section
namespace RiemannResearch.Analysis.AllConductorPrimorial

variable {m : ℕ} [NeZero m]

/-- Pullback by multiplication by a unit. -/
def unitTranslation (x : (ZMod m)ˣ) : Module.End ℂ (EuclideanSpace ℂ (ZMod m)ˣ) where
  toFun F := WithLp.toLp 2 fun u => F (x * u)
  map_add' _ _ := by ext u : 1; rfl
  map_smul' _ _ := by ext u : 1; rfl

theorem translation_character (x : (ZMod m)ˣ) (χ : DirichletCharacter ℂ m) :
    unitTranslation x (characterBasis m χ) =
      (dirichletRep χ).character x • characterBasis m χ := by
  rw [dirichletRep_character]
  ext u : 1
  change characterBasis m χ (x * u) = χ x.val * characterBasis m χ u
  rw [characterBasis_apply, characterBasis_apply, Units.val_mul, map_mul, mul_left_comm]

/-- All f-th roots have the same multiplicity, including f = 1. -/
theorem translation_multiplicity (x : (ZMod m)ˣ) (w : ℂ)
    (hw : w ^ orderOf (x : ZMod m) = 1) :
    Module.finrank ℂ (Module.End.eigenspace (unitTranslation x) w) =
      m.totient / orderOf (x : ZMod m) := by
  classical
  have h (χ : DirichletCharacter ℂ m) :
      unitTranslation x ((characterBasis m).toBasis χ) =
        χ x.val • (characterBasis m).toBasis χ := by
    simpa only [dirichletRep_character, OrthonormalBasis.coe_toBasis] using
      translation_character x χ
  exact (eigenspace_finrank_of_basis (characterBasis m).toBasis (unitTranslation x)
    (fun χ => χ x.val) h w).trans (evaluation_card x.val x.isUnit w hw)

/-- The local polynomial in the character basis, before grouping eigenvalues. -/
theorem translation_det (x : (ZMod m)ˣ) (z : ℂ) :
    LinearMap.det (1 - z • unitTranslation x) =
      ∏ χ : DirichletCharacter ℂ m, (1 - χ x.val * z) := by
  classical
  let b := (characterBasis m).toBasis
  let T := (1 - z • unitTranslation x)
  have hb (χ : DirichletCharacter ℂ m) :
      T (b χ) = (1 - χ x.val * z) • b χ := by
    change characterBasis m χ - z • unitTranslation x (characterBasis m χ) =
      (1 - χ x.val * z) • characterBasis m χ
    rw [translation_character, dirichletRep_character, smul_smul, mul_comm z,
      sub_smul, one_smul]
  have he : LinearMap.toMatrix b b T =
      Matrix.diagonal (fun χ : DirichletCharacter ℂ m => 1 - χ x.val * z) := by
    ext i j : 1
    rw [LinearMap.toMatrix_apply, hb, map_smul]
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply, hij, Ne.symm hij]
  change LinearMap.det T = _
  rw [← LinearMap.det_toMatrix b, he, Matrix.det_diagonal]

/-- The exponent in the local factor is precisely the dimension of
the translation-fixed subspace. -/
theorem translation_det_fixed (x : (ZMod m)ˣ) (z : ℂ) :
    LinearMap.det (1 - z • unitTranslation x) =
      (1 - z ^ orderOf (x : ZMod m)) ^
        Module.finrank ℂ (Module.End.eigenspace (unitTranslation x) 1) := by
  rw [translation_det, unit_local x.val x.isUnit,
    translation_multiplicity x 1 (one_pow _)]

/-- Removing the p-part first gives the same L² determinant even for
ramified primes. At m = 1 this is the determinant on a single line. -/
theorem primitive_local_det (n : ℕ) [NeZero n] {p a : ℕ} [hp : Fact p.Prime]
    (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (z : ℂ) :
    (∏ χ : DirichletCharacter ℂ n, (1 - χ.primitiveCharacter p * z)) =
      LinearMap.det (1 - z • unitTranslation
        (ZMod.unitOfCoprime p (hp.out.coprime_iff_not_dvd.mpr hm))) := by
  rw [translation_det_fixed, translation_multiplicity _ 1 (one_pow _)]
  exact primitive_local n hn hm z

end RiemannResearch.Analysis.AllConductorPrimorial
