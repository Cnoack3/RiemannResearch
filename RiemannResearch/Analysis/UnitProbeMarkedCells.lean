import RiemannResearch.Analysis.UnitProbeWindowIntegral
import RiemannResearch.Analysis.UnitProbeVoidAverage
import RiemannResearch.Analysis.UnitProbeVoidMesh
import RiemannResearch.Analysis.UnitProbeDeficit
import RiemannResearch.Analysis.SineWindowClustering
import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Averaging the Fredholm integrand over unions of marked cells

A cell touched more than once contributes its inclusion probability just
once. Distinct coordinates eventually have different marks. Repeated
coordinates give a zero determinant for every mesh.

Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.VoidAverage
open RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint

variable {k : ℕ}

/-- The set of distinct cells touched by the tuple, before imposing the cutoff. -/
def marked (n : ℕ) (z : Fin k → ℝ) : Finset ℤ :=
  Finset.univ.image fun i => mark n (z i)

def avgMask (s : Finset Center) (n k : ℕ) (z : Fin k → ℝ) : ℝ :=
  ∑ t ∈ (grid n).powerset, weight (selectProb s n) (grid n) t *
    windowMask (cells (cell n) t) k z

def weightedGram (s : Finset Center) (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  (sineGram z).det * ∏ i, symbol s (z i)

theorem mem_cells_mark (n : ℕ) (t : Finset ℤ) (x : ℝ) :
    x ∈ (cells (cell n) t).carrier ↔
      x ∈ Icc (-(n : ℝ)) (n : ℝ) ∧ mark n x ∈ t := by
  change x ∈ ⋃ i ∈ t, (cell n i).carrier ↔ _
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    obtain ⟨hit, hx⟩ := mem_iUnion.mp hi
    exact ⟨hx.1, by rw [show mark n x = i from hx.2]; exact hit⟩
  · rintro ⟨hx, hi⟩
    exact mem_iUnion.mpr ⟨mark n x, mem_iUnion.mpr ⟨hi, hx, rfl⟩⟩

theorem mem_tuple_cells (n : ℕ) (t : Finset ℤ) (z : Fin k → ℝ) :
    z ∈ univ.pi (fun _ : Fin k => (cells (cell n) t).carrier) ↔
      (∀ i, z i ∈ Icc (-(n : ℝ)) (n : ℝ)) ∧ marked n z ⊆ t := by
  constructor
  · intro hz
    have h (i : Fin k) := (mem_cells_mark n t (z i)).mp (hz i (mem_univ i))
    exact ⟨fun i => (h i).1, Finset.image_subset_iff.mpr fun i _ => (h i).2⟩
  · rintro ⟨hz, ht⟩ i _
    exact (mem_cells_mark n t (z i)).mpr
      ⟨hz i, ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩

theorem avgMask_inside (s : Finset Center) (n : ℕ) (z : Fin k → ℝ)
    (hz : ∀ i, z i ∈ Icc (-(n : ℝ)) (n : ℝ)) :
    avgMask s n k z = (sineGram z).det * ∏ j ∈ marked n z, selectProb s n j := by
  have hm : Monotone (mark n) :=
    fun _ _ hxy => Int.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _))
  have hsub : marked n z ⊆ grid n := Finset.image_subset_iff.mpr fun i _ =>
    Finset.mem_Icc.mpr ⟨hm (hz i).1, hm (hz i).2⟩
  rw [avgMask, ← cover (selectProb s n) (grid n) (marked n z) hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : marked n z ⊆ t
  · rw [windowMask, indicator_of_mem ((mem_tuple_cells n t z).mpr ⟨hz, ht⟩),
      if_pos ht, mul_comm]
  · have hn := mt (mem_tuple_cells n t z).mp (fun h => ht h.2)
    rw [windowMask, indicator_of_notMem hn, if_neg ht, mul_zero, mul_zero]

theorem avgMask_outside (s : Finset Center) (n : ℕ) (z : Fin k → ℝ)
    (hz : ¬ ∀ i, z i ∈ Icc (-(n : ℝ)) (n : ℝ)) :
    avgMask s n k z = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  have hn := mt (mem_tuple_cells n t z).mp (fun h => hz h.1)
  rw [windowMask, indicator_of_notMem hn, mul_zero]

theorem repeated_det_zero (z : Fin k → ℝ) (hz : ¬ Function.Injective z) :
    (sineGram z).det = 0 := by
  by_contra hdet
  apply hz
  intro i j hij
  by_contra hne
  apply hdet
  apply Matrix.det_zero_of_row_eq hne
  funext r
  simp only [sineGram, hij]

theorem marks_separate (z : Fin k → ℝ) (hz : Function.Injective z) :
    ∀ᶠ n : ℕ in atTop, Set.InjOn (fun i => mark n (z i)) ↑(Finset.univ : Finset (Fin k)) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ∀ j ∈ (Finset.univ : Finset (Fin k)), mark n (z i) = mark n (z j) → i = j := by
    refine (Finset.eventually_all _).mpr fun i _ => (Finset.eventually_all _).mpr fun j _ => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    have hd := dist_pos.mpr (hz.ne he)
    filter_upwards [near (z j) hd] with n hn
    exact fun heq => (lt_irrefl _ (hn _ heq)).elim
  exact h.mono fun _ h' i hi j hj => h' i hi j hj

theorem selectProb_limit (s : Finset Center) (x : ℝ) :
    Tendsto (fun n => selectProb s n (mark n x)) atTop (𝓝 (symbol s x)) :=
  tendsto_const_nhds.sub (level_limit s x).neg.rexp

/-- The pointwise limit holds on all diagonals and at order zero. -/
theorem avgMask_limit (s : Finset Center) (z : Fin k → ℝ) :
    Tendsto (fun n => avgMask s n k z) atTop (𝓝 (weightedGram s k z)) := by
  have hbox : ∀ᶠ n : ℕ in atTop, ∀ i, z i ∈ Icc (-(n : ℝ)) (n : ℝ) := by
    filter_upwards [(Finset.eventually_all (Finset.univ : Finset (Fin k))).mpr
      (fun i _ => inside (z i))] with n hn
    exact fun i => (hn i (Finset.mem_univ i)).2.1
  by_cases hz : Function.Injective z
  · have hp := tendsto_finsetProd (Finset.univ : Finset (Fin k))
      (fun i _ => selectProb_limit s (z i))
    refine (hp.const_mul (sineGram z).det).congr' ?_
    filter_upwards [hbox, marks_separate z hz] with n hn hi
    rw [avgMask_inside s n z hn, marked, Finset.prod_image hi]
  · have hd := repeated_det_zero z hz
    rw [weightedGram, hd, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hbox] with n hn
    rw [avgMask_inside s n z hn, hd, zero_mul]

end RiemannResearch.Analysis.UnitProbe.VoidAverage

end
