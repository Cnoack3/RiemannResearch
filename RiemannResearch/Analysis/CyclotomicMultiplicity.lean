import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Multiplicities from an eigenbasis

The character translation operator is diagonal in the character basis.
A diagonal value contributes once for each basis element carrying it.
-/

noncomputable section

namespace RiemannResearch.Analysis.AllConductorPrimorial

open Classical in
/-- The dimension of an eigenspace counts precisely the corresponding basis vectors. -/
theorem eigenspace_finrank_of_basis {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (T : Module.End ℂ V) (d : ι → ℂ)
    (h : ∀ i, T (b i) = d i • b i) (w : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace T w) =
      (Finset.univ.filter fun i => d i = w).card := by
  let S := Finset.univ.filter fun i => d i = w
  have hs : Module.End.eigenspace T w = Submodule.span ℂ (b '' (S : Set ι)) := by
    apply le_antisymm
    · intro v hv
      apply b.mem_span_image.mpr
      intro i hi
      have hd : (b.coord i).comp T = d i • b.coord i := by
        apply b.ext
        intro j
        rw [LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply]
        by_cases hji : j = i
        · rw [hji]
        · simp [Module.Basis.coord_apply, Module.Basis.repr_self_apply, hji]
      have he := DFunLike.congr_fun hd v
      rw [LinearMap.comp_apply, Module.End.mem_eigenspace_iff.mp hv, map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at he
      have hc : b.coord i v ≠ 0 := Finsupp.mem_support_iff.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_right_cancel₀ hc he.symm⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (by rw [h, (Finset.mem_filter.mp hi).2])
  have hr : Set.range (b ∘ (Subtype.val : S → ι)) = b '' (S : Set ι) := by
    ext v
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [hs, ← hr, finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_coe]

end RiemannResearch.Analysis.AllConductorPrimorial
