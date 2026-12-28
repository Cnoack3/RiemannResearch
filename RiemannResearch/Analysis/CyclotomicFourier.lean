import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Fourier basis of the finite group of units

Use counting measure on the unit group. Normalizing its one-dimensional
characters gives the orthonormal basis for the regular representation.
The trivial group at level one is included.
-/

noncomputable section
namespace RiemannResearch.Analysis.AllConductorPrimorial

variable (m : ℕ) [NeZero m]

private def characterRow (χ : DirichletCharacter ℂ m) :
    EuclideanSpace ℂ (ZMod m)ˣ :=
  WithLp.toLp 2 fun u : (ZMod m)ˣ ↦ χ u

private theorem row_sum_zero {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) :
    ∑ u : (ZMod m)ˣ, χ u = 0 := by
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hχ
  refine eq_zero_of_mul_eq_self_left ha ?_
  simpa only [Finset.mul_sum, ← map_mul, ← Units.val_mul] using
    (Group.mulLeft_bijective a).sum_comp (fun u : (ZMod m)ˣ ↦ χ u)

open Classical in
private theorem characterRow_inner (χ ψ : DirichletCharacter ℂ m) :
    inner ℂ (characterRow m χ) (characterRow m ψ) =
      if χ = ψ then (m.totient : ℂ) else 0 := by
  calc
    _ = ∑ u : (ZMod m)ˣ, (χ⁻¹ * ψ) u := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [RCLike.inner_apply', MulChar.mul_apply]
      change star (χ u) * ψ u = _
      rw [MulChar.star_apply']
    _ = _ := by
      by_cases h : χ = ψ
      · subst ψ
        simp [MulChar.one_apply_coe, ZMod.card_units_eq_totient]
      · rw [if_neg h]
        exact row_sum_zero m (mt inv_mul_eq_one.mp h)

private def normalizedRow (χ : DirichletCharacter ℂ m) :
    EuclideanSpace ℂ (ZMod m)ˣ :=
  (Real.sqrt m.totient : ℂ)⁻¹ • characterRow m χ

private theorem normalizedRow_orthonormal : Orthonormal ℂ (normalizedRow m) := by
  classical
  rw [orthonormal_iff_ite]
  intro χ ψ
  unfold normalizedRow
  rw [inner_smul_left, inner_smul_right, characterRow_inner, map_inv₀, Complex.conj_ofReal]
  by_cases h : χ = ψ
  · have hp := Nat.totient_pos.mpr (NeZero.pos m)
    have hn : (m.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    rw [if_pos h, if_pos h, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, inv_mul_cancel₀ hn]
  · simp [h]

/-- The normalized irreducible characters of the unit group form an
orthonormal basis of its complex L² space with counting measure. -/
def characterBasis :
    OrthonormalBasis (DirichletCharacter ℂ m) ℂ (EuclideanSpace ℂ (ZMod m)ˣ) :=
  OrthonormalBasis.mk (normalizedRow_orthonormal m)
    ((normalizedRow_orthonormal m).linearIndependent.span_eq_top_of_card_eq_finrank' (by
      rw [finrank_euclideanSpace, ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m)).ge

@[simp]
theorem characterBasis_apply (χ : DirichletCharacter ℂ m) (u : (ZMod m)ˣ) :
    characterBasis m χ u = (Real.sqrt m.totient : ℂ)⁻¹ * χ u := by
  rw [characterBasis, OrthonormalBasis.coe_mk]
  rfl

end RiemannResearch.Analysis.AllConductorPrimorial
