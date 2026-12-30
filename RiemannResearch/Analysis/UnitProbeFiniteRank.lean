import RiemannResearch.Analysis.UnitProbeFredholmMinors
import RiemannResearch.Analysis.UnitProbeDeficit
import RiemannResearch.Analysis.DysonFourPointCluster
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting the ordered labels in a finite-rank determinant

Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.UnitProbe

def labels (F : Finset ℕ) (k : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ => F)

private theorem label_range {F : Finset ℕ} {k : ℕ} {f : Fin k → ℕ}
    (hf : f ∈ labels F k) (hi : Function.Injective f) :
    univ.image f ∈ F.powersetCard k := by
  refine mem_powersetCard.mpr ⟨image_subset_iff.mpr (fun i _ =>
    (Fintype.mem_piFinset.mp hf) i), ?_⟩
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]

open Classical in
private theorem label_card {F t : Finset ℕ} {k : ℕ} (ht : t ∈ F.powersetCard k) :
    #{f ∈ (labels F k).filter Function.Injective | univ.image f = t} = k.factorial := by
  have htF := (mem_powersetCard.mp ht).1
  have htK : Fintype.card t = k := by
    rw [Fintype.card_coe, (mem_powersetCard.mp ht).2]
  let e : Fin k ≃ t := (Fintype.equivFinOfCardEq htK).symm
  let a (σ : Equiv.Perm (Fin k)) (i : Fin k) : ℕ := e (σ i)
  have ha (σ : Equiv.Perm (Fin k)) : univ.image (a σ) = t := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact (e (σ i)).property
    · intro hj
      refine mem_image.mpr ⟨σ.symm (e.symm ⟨j, hj⟩), mem_univ _, ?_⟩
      simp [a]
  have hinj : Function.Injective a := by
    intro σ τ h
    apply Equiv.ext
    intro i
    exact e.injective (Subtype.ext (congrFun h i))
  have he : {f ∈ (labels F k).filter Function.Injective | univ.image f = t} =
      univ.image a := by
    ext f
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hf⟩, hr⟩
      have hm (i : Fin k) : f i ∈ t := hr ▸ mem_image_of_mem f (mem_univ i)
      let b (i : Fin k) := e.symm ⟨f i, hm i⟩
      have hb : Function.Injective b := fun _ _ h =>
        hf (congrArg Subtype.val (e.symm.injective h))
      refine ⟨Equiv.ofBijective b (Finite.injective_iff_bijective.mp hb), ?_⟩
      funext i
      change (e (e.symm ⟨f i, hm i⟩)).val = f i
      simp
    · rintro ⟨σ, rfl⟩
      exact ⟨⟨Fintype.mem_piFinset.mpr (fun i => htF (e (σ i)).property),
        fun _ _ h => σ.injective (e.injective (Subtype.ext h))⟩, ha σ⟩
  rw [he, card_image_of_injective _ hinj, card_univ, Fintype.card_perm, Fintype.card_fin]

open Classical in
theorem ordered_mass (u : ℕ → ℝ) (F : Finset ℕ) (k : ℕ) :
    (∑ f ∈ labels F k, if Function.Injective f then ∏ i, u (f i) else 0) =
    k.factorial * exteriorMass u F k := by
  rw [← Finset.sum_filter, exteriorMass, Finset.mul_sum]
  have hmap (f : Fin k → ℕ) (hf : f ∈ (labels F k).filter Function.Injective) :=
    label_range (mem_filter.mp hf).1 (mem_filter.mp hf).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun t ht => ?_
  refine Eq.trans (b := ∑ _f ∈ {f ∈ (labels F k).filter Function.Injective |
      univ.image f = t}, ∏ i ∈ t, u i) ?_ ?_
  · refine Finset.sum_congr rfl fun f hf => ?_
    obtain ⟨hf', rfl⟩ := mem_filter.mp hf
    rw [Finset.prod_image (mem_filter.mp hf').2.injOn]
  · rw [Finset.sum_const, label_card ht, nsmul_eq_mul]

end RiemannResearch.Analysis.UnitProbe

end

/-!
# Integrating determinants whose columns use separate coordinates
-/

noncomputable section
open MeasureTheory
namespace RiemannResearch.Analysis.UnitProbe

variable {k : ℕ}

def colDet (h : Fin k → Fin k → ℝ → ℝ) (z : Fin k → ℝ) :=
  (Matrix.of fun i j => h i j (z j)).det

theorem colDet_integral (h : Fin k → Fin k → ℝ → ℝ) (hi : ∀ i j, Integrable (h i j)) :
    Integrable (colDet h) ∧
    (∫ z, colDet h z) = (Matrix.of fun i j => ∫ x, h i j x).det := by
  let P (σ : Equiv.Perm (Fin k)) (z : Fin k → ℝ) :=
    (↑(Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, h (σ i) i (z i)
  have hp (σ : Equiv.Perm (Fin k)) (_ : σ ∈ Finset.univ) : Integrable (P σ) :=
    (Integrable.fintype_prod (f := fun i => h (σ i) i) (μ := fun _ => volume)
      (fun i => hi (σ i) i)).const_mul _
  have he : colDet h = fun z => ∑ σ, P σ z := by
    funext z
    exact Matrix.det_apply' _
  rw [he]
  refine ⟨integrable_finsetSum _ hp, ?_⟩
  rw [integral_finsetSum _ hp, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold P
  rw [integral_const_mul]
  exact congrArg _ (integral_fintype_prod_volume_eq_prod (E := fun _ : Fin k => ℝ)
    (fun i => h (σ i) i))

end RiemannResearch.Analysis.UnitProbe

end

/-!
# Real modes of the sine projection diagonalizing the symbol

All assumptions concern a family of functions on the line. There is
no assumption on determinants, products, traces, or point processes.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe
open RiemannResearch.Analysis.DysonFourPoint

structure SineModes (s : Finset Center) where
  v : ℕ → ℝ → ℝ
  cont : ∀ i, Continuous (v i)
  unit : ∀ i, (∫ x, v i x ^ 2) = 1
  kernel : ∀ x y, HasSum (fun i => v i x * v i y) (S (x - y))
  off_diag : ∀ i j, i ≠ j → (∫ x, symbol s x * v i x * v j x) = 0

namespace SineModes
variable {s : Finset Center} (D : SineModes s)

def density (i : ℕ) (x : ℝ) := D.v i x ^ 2
def eigen (i : ℕ) := ∫ x, symbol s x * D.density i x

theorem density_int (i : ℕ) : Integrable (D.density i) := by
  by_contra hn
  exact one_ne_zero ((D.unit i).symm.trans (integral_undef hn))

theorem diagonal (x : ℝ) : HasSum (fun i => D.density i x) 1 := by
  simpa only [density, sq, sub_self, S, mul_zero, Real.sinc_zero] using D.kernel x x

theorem part_norm (F : Finset ℕ) (x : ℝ) : (∑ i ∈ F, D.v i x ^ 2) ≤ 1 :=
  ((D.diagonal x).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans_eq
    (D.diagonal x).tsum_eq

theorem mode_norm (i : ℕ) (x : ℝ) : ‖D.v i x‖ ≤ 1 := by
  have h := D.part_norm {i} x
  rw [Finset.sum_singleton] at h
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (D.v i x + 1), sq_nonneg (D.v i x - 1)]

def atom (i j : ℕ) (x : ℝ) := symbol s x * D.v i x * D.v j x

theorem atom_int (i j : ℕ) : Integrable (D.atom i j) := by
  have hc : Continuous (D.atom i j) := ((symbol_cont s).mul (D.cont i)).mul (D.cont j)
  refine (symbol_int s).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [atom, norm_mul, norm_mul, Real.norm_of_nonneg (symbol_nonneg s x)]
  exact (mul_le_of_le_one_right (mul_nonneg (symbol_nonneg s x) (norm_nonneg _))
    (D.mode_norm j x)).trans (mul_le_of_le_one_right (symbol_nonneg s x) (D.mode_norm i x))

theorem atom_mass (i j : ℕ) :
    (∫ x, D.atom i j x) = if i = j then D.eigen i else 0 := by
  split
  · subst j
    simp only [eigen, density, atom, sq, mul_assoc]
  · exact D.off_diag i j ‹_›

end SineModes
end RiemannResearch.Analysis.UnitProbe

end

/-!
# The coefficient identity for each finite family of sine modes

Multilinearity expands the determinant by column labels. The integral
of each labelled determinant is diagonal when the labels are distinct
and has two identical rows otherwise.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.SineModes
open RiemannResearch.Analysis.DysonFourPoint
variable {s : Finset Center} (D : SineModes s) {k : ℕ}

def partialKernel (F : Finset ℕ) (x y : ℝ) :=
  ∑ i ∈ F, D.v i y * D.v i x

def sectionGram (F : Finset ℕ) (z : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => D.partialKernel F (z i) (z j)

def ranked (F : Finset ℕ) (k : ℕ) (z : Fin k → ℝ) :=
  (D.sectionGram F z).det * ∏ i, symbol s (z i)

def tile (f : Fin k → ℕ) (i j : Fin k) (x : ℝ) := D.atom (f i) (f j) x

private theorem expand_gram (F : Finset ℕ) (z : Fin k → ℝ) :
    (D.sectionGram F z).det =
      ∑ f ∈ labels F k, (Matrix.of fun i j =>
        D.v (f j) (z j) * D.v (f j) (z i)).det := by
  simp only [Matrix.det_apply', sectionGram, Matrix.of_apply, partialKernel,
    Finset.prod_univ_sum, Finset.mul_sum, labels]
  rw [Finset.sum_comm]

theorem expand_ranked (F : Finset ℕ) (z : Fin k → ℝ) :
    D.ranked F k z = ∑ f ∈ labels F k, colDet (D.tile f) z := by
  rw [ranked, D.expand_gram, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => D.v (f j) (z i)
  have he : colDet (D.tile f) z =
      (Matrix.of fun i j => (symbol s (z j) * D.v (f j) (z j)) * M.transpose i j).det := by
    unfold colDet
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.transpose_apply, M, tile, atom]
    ring
  rw [he, Matrix.det_mul_row _ M.transpose, Matrix.det_transpose, Finset.prod_mul_distrib]
  change (Matrix.of fun i j => D.v (f j) (z j) * M i j).det * _ = _
  rw [Matrix.det_mul_row]
  ring

open Classical in
private theorem tile_mass (f : Fin k → ℕ) :
    (∫ z, colDet (D.tile f) z) =
      if Function.Injective f then ∏ i, D.eigen (f i) else 0 := by
  rw [(colDet_integral (D.tile f) (fun i j => D.atom_int (f i) (f j))).2]
  simp only [tile, atom_mass]
  split
  next hi =>
    have he : (Matrix.of fun i j => if f i = f j then D.eigen (f i) else 0) =
        Matrix.diagonal (fun i => D.eigen (f i)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_apply, hi.eq_iff]
    rw [he, Matrix.det_diagonal]
  next hi =>
    by_contra h
    apply hi
    intro i j hij
    by_contra hne
    apply h
    apply Matrix.det_zero_of_row_eq hne
    funext r
    simp only [Matrix.of_apply, hij]

theorem finite_rank_mass (F : Finset ℕ) (k : ℕ) :
    Integrable (D.ranked F k) ∧
    (∫ z, D.ranked F k z) = k.factorial * exteriorMass D.eigen F k := by
  classical
  have h (f : Fin k → ℕ) (_ : f ∈ labels F k) :
      Integrable (colDet (D.tile f)) :=
    (colDet_integral (D.tile f) (fun i j => D.atom_int (f i) (f j))).1
  rw [show D.ranked F k = fun z => ∑ f ∈ labels F k, colDet (D.tile f) z from
    funext (D.expand_ranked F)]
  refine ⟨integrable_finsetSum _ h, ?_⟩
  rw [integral_finsetSum _ h, ← ordered_mass]
  exact Finset.sum_congr rfl fun f _ => D.tile_mass f

end RiemannResearch.Analysis.UnitProbe.SineModes

end
