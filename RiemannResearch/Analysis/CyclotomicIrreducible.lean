import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Irreducible representations of the units modulo m

The scalar representations have Dirichlet characters as traces. Summing the
representation orthogonality pairing over all Dirichlet characters shows that
each irreducible occurs, and equality of characters on units gives uniqueness.
-/

noncomputable section
namespace RiemannResearch.Analysis.AllConductorPrimorial
variable {m : ℕ}

/-- Multiplication by a Dirichlet character on a complex line. -/
def dirichletRep (χ : DirichletCharacter ℂ m) : Representation ℂ (ZMod m)ˣ ℂ where
  toFun g := χ g.val • (1 : Module.End ℂ ℂ)
  map_one' := by simp
  map_mul' g h := by
    ext
    simp [mul_comm]

/-- Every subrepresentation of the line is either zero or the line. -/
instance dirichletRep_irreducible (χ : DirichletCharacter ℂ m) :
    (dirichletRep χ).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦
    (bot_ne_top : (⊥ : Submodule ℂ ℂ) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top W := by
    have : IsSimpleOrder (Submodule ℂ ℂ) := (isSimpleModule_iff ℂ ℂ).mp inferInstance
    rcases IsSimpleOrder.eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- The representation character agrees with the Dirichlet character on units. -/
@[simp] theorem dirichletRep_character (χ : DirichletCharacter ℂ m) (g : (ZMod m)ˣ) :
    (dirichletRep χ).character g = χ g.val := by
  change LinearMap.trace ℂ ℂ (χ g.val • (1 : Module.End ℂ ℂ)) = _
  rw [map_smul, LinearMap.trace_one]
  simp

/-- Every finite-dimensional irreducible complex representation of the unit
group is equivalent to exactly one of the scalar representations. -/
theorem dirichletRep_classification [NeZero m] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (ZMod m)ˣ V)
    [ρ.IsIrreducible] :
    ∃! χ : DirichletCharacter ℂ m, Nonempty (ρ.Equiv (dirichletRep χ)) := by
  classical
  let : Invertible (Nat.card (ZMod m)ˣ : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hex : ∃ χ : DirichletCharacter ℂ m, Nonempty (ρ.Equiv (dirichletRep χ)) := by
    by_contra h
    have hz (χ : DirichletCharacter ℂ m) :
        ∑ g : (ZMod m)ˣ, χ g.val * ρ.character g⁻¹ = 0 := by
      have he := Representation.char_orthonormal (dirichletRep χ) ρ
      rw [if_neg (fun e ↦ h ⟨χ, e⟩)] at he
      simp only [dirichletRep_character] at he
      exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (Invertible.ne_zero _))
    have hs := Finset.sum_eq_zero (s := Finset.univ) fun χ _ ↦ hz χ
    rw [Finset.sum_comm] at hs
    simp_rw [← Finset.sum_mul] at hs
    rw [Finset.sum_eq_single_of_mem (1 : (ZMod m)ˣ) (Finset.mem_univ _)] at hs
    · have hd := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
      simp [hd] at hs
    · intro g _ hg
      rw [DirichletCharacter.sum_characters_eq_zero ℂ (a := g.val) (fun e ↦ hg (Units.ext e)), zero_mul]
  obtain ⟨χ, hχ⟩ := hex
  refine ⟨χ, hχ, ?_⟩
  intro ψ hψ
  apply MulChar.ext
  intro g
  have eq := (Representation.char_iso hψ.some).symm.trans (Representation.char_iso hχ.some)
  simpa only [dirichletRep_character] using congrFun eq g

end RiemannResearch.Analysis.AllConductorPrimorial
