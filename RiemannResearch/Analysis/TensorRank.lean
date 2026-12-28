import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

/-!
# Binary copy tensors on a finite set of labels

Source: Square Cube Mass, §11 and Twin Wire Interaction, §1. A row carries
the basis vector of its output label. Selecting one representative of each
output gives an identity submatrix. The calculation concerns the matrix
rank only and assumes no formula for a geometric functional.
-/

namespace RiemannResearch.Analysis.StationaryTensor

variable {ι κ : Type*} [DecidableEq κ]

/-- Each input label is copied to one output basis label over the binary field. -/
def copyMatrix (f : ι → κ) : Matrix ι κ (ZMod 2) :=
  Matrix.of fun i k => if f i = k then 1 else 0

@[simp] theorem copyMatrix_apply (f : ι → κ) (i : ι) (k : κ) :
    copyMatrix f i k = if f i = k then 1 else 0 := rfl

/-- The ordinary matrix rank counts distinct outputs, including a possible
dummy output shared by several inputs. This also covers empty domains. -/
theorem copy_rank [Fintype ι] [Fintype κ] (f : ι → κ) :
    (copyMatrix f).rank = (Finset.univ.image f).card := by
  let S : Finset κ := Finset.univ.image f
  let g : ι → ↥S := fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  let v : ↥S → κ := Subtype.val
  have hc : Fintype.card ↥S = S.card := Fintype.card_coe S
  apply le_antisymm
  · have hfac : copyMatrix f = (copyMatrix v).submatrix g (id : κ → κ) := rfl
    rw [hfac]
    exact ((copyMatrix v).rank_submatrix_le g (id : κ → κ)).trans
      ((copyMatrix v).rank_le_card_height.trans_eq hc)
  · have hs (k : ↥S) : ∃ i : ι, f i = v k := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp k.property
      exact ⟨i, hi⟩
    let r : ↥S → ι := fun k => Classical.choose (hs k)
    have hr (k : ↥S) : f (r k) = v k := Classical.choose_spec (hs k)
    have hminor : (copyMatrix f).submatrix r v = (1 : Matrix ↥S ↥S (ZMod 2)) := by
      ext i j
      rw [Matrix.submatrix_apply, copyMatrix_apply, hr, Matrix.one_apply]
      have hv : v i = v j ↔ i = j := ⟨Subtype.ext, fun h => congrArg v h⟩
      simp only [hv]
    have h := (copyMatrix f).rank_submatrix_le r v
    rw [hminor, Matrix.rank_one, hc] at h
    exact h

end RiemannResearch.Analysis.StationaryTensor
