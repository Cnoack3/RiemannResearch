import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-!
# Finite void averages for weighted sine tests

For a finite collection of cells, average the single-window law over
all unions with independent inclusion weights. On the configuration side
an occupied cell contributes once, regardless of its point count. On the
Fredholm side each cell touched by a tuple has to be selected once.
These finite identities precede the mesh limit for the unit probes.
-/

noncomputable section
open Set MeasureTheory
namespace RiemannResearch.Analysis.UnitProbe.VoidAverage
open RiemannResearch.Probability RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint

variable {ι : Type*}

/-- A union of finitely many bounded Borel cells, including the empty union. -/
def cells (W : ι → Window) (t : Finset ι) : Window where
  carrier := ⋃ i ∈ t, (W i).carrier
  measurable := t.measurableSet_biUnion (fun i _ => (W i).measurable)
  bounded := by
    classical
    induction t using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp⟩
    | @insert i t _ ih =>
      obtain ⟨a, b, hab⟩ := (W i).bounded
      obtain ⟨c, d, hcd⟩ := ih
      refine ⟨min a c, max b d, ?_⟩
      intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjt, h⟩ := mem_iUnion.mp hj
      rcases Finset.mem_insert.mp hjt with rfl | hj'
      · exact ⟨(min_le_left ..).trans (hab h).1, (hab h).2.trans (le_max_left ..)⟩
      · have hx' := hcd (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj', h⟩⟩)
        exact ⟨(min_le_right ..).trans hx'.1, hx'.2.trans (le_max_right ..)⟩

theorem void_cells (W : ι → Window) (t : Finset ι) (x : Config) :
    x ∈ OrderedPalm.void (cells W t).carrier ↔
      ∀ i ∈ t, x ∈ OrderedPalm.void (W i).carrier := by
  change (∀ j, pos x j ∉ ⋃ i ∈ t, (W i).carrier) ↔
    ∀ i ∈ t, ∀ j, pos x j ∉ (W i).carrier
  constructor
  · exact fun h i hi j hj => h j (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hj⟩⟩)
  · intro h j hj
    obtain ⟨i, hi⟩ := mem_iUnion.mp hj
    obtain ⟨hit, hp⟩ := mem_iUnion.mp hi
    exact h i hit j hp

variable [DecidableEq ι]

/-- Probability of selecting exactly the cells in t from s when p lies in [0,1]. -/
def weight (p : ι → ℝ) (s t : Finset ι) : ℝ :=
  (∏ i ∈ t, p i) * ∏ i ∈ s \ t, (1 - p i)

/-- The set r of cells touched by a tuple enters without multiplicities. -/
theorem cover (p : ι → ℝ) (s r : Finset ι) (hr : r ⊆ s) :
    (∑ t ∈ s.powerset, if r ⊆ t then weight p s t else 0) = ∏ i ∈ r, p i := by
  let g (i : ι) := if i ∈ r then (0 : ℝ) else 1 - p i
  calc
    _ = ∑ t ∈ s.powerset, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, g i := by
      refine Finset.sum_congr rfl ?_
      intro t _
      by_cases h : r ⊆ t
      · rw [if_pos h, weight]
        have hg : (∏ i ∈ s \ t, g i) = ∏ i ∈ s \ t, (1 - p i) := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          exact if_neg (fun hir => (Finset.mem_sdiff.mp hi).2 (h hir))
        rw [hg]
      · rw [if_neg h]
        obtain ⟨i, hir, hit⟩ := Finset.not_subset.mp h
        have hi := Finset.mem_sdiff.mpr ⟨hr hir, hit⟩
        rw [Finset.prod_eq_zero hi (show g i = 0 from if_pos hir), mul_zero]
    _ = ∏ i ∈ s, (p i + g i) := (Finset.prod_add p g s).symm
    _ = ∏ i ∈ s, (if i ∈ r then p i else 1) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      unfold g
      by_cases hi : i ∈ r
      · rw [if_pos hi, if_pos hi, add_zero]
      · rw [if_neg hi, if_neg hi]
        ring
    _ = ∏ i ∈ r, p i := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hr]

open Classical in
/-- The result of averaging void indicators over the selected unions. -/
theorem occupancy (W : ι → Window) (p : ι → ℝ) (s : Finset ι) (x : Config) :
    (∏ i ∈ s, if x ∈ OrderedPalm.void (W i).carrier then 1 else 1 - p i) =
      ∑ t ∈ s.powerset, (OrderedPalm.void (cells W t).carrier).indicator
        (fun _ => weight p s t) x := by
  let f (i : ι) := if x ∈ OrderedPalm.void (W i).carrier then p i else 0
  calc
    _ = ∏ i ∈ s, (f i + (1 - p i)) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      unfold f
      by_cases hi : x ∈ OrderedPalm.void (W i).carrier
      · rw [if_pos hi, if_pos hi]
        ring
      · rw [if_neg hi, if_neg hi, zero_add]
    _ = _ := by
      rw [Finset.prod_add f (fun i => 1 - p i)]
      refine Finset.sum_congr rfl ?_
      intro t _
      by_cases ht : x ∈ OrderedPalm.void (cells W t).carrier
      · rw [indicator_of_mem ht, weight]
        have hf : (∏ i ∈ t, f i) = ∏ i ∈ t, p i :=
          Finset.prod_congr rfl fun i hi => if_pos ((void_cells W t x).mp ht i hi)
        rw [hf]
      · rw [indicator_of_notMem ht]
        have hn := mt (void_cells W t x).mpr ht
        obtain ⟨i, hi⟩ := not_forall.mp hn
        obtain ⟨hit, hix⟩ := Classical.not_imp.mp hi
        rw [Finset.prod_eq_zero hit (show f i = 0 from if_neg hix), zero_mul]

open Classical in
/-- Exact finite weighted Laplace formula using only the single-window void law. -/
theorem weighted_void (sine : SineProcessExists) (W : ι → Window)
    (p : ι → ℝ) (s : Finset ι) :
    (∫ x, ∏ i ∈ s, if x ∈ OrderedPalm.void (W i).carrier then 1 else 1 - p i
      ∂(ordinarySine sine : Measure Config)) =
      ∑ t ∈ s.powerset, weight p s t *
        windowSeries (cells W t).uniform (cells W t).length := by
  simp_rw [occupancy W p s]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro t _
    rw [integral_indicator_const _ (measurableSet_void (cells W t).measurable),
      (ordinarySine_spec sine).1.single, smul_eq_mul, mul_comm]
  · intro t _
    exact (integrable_const (weight p s t)).indicator (measurableSet_void (cells W t).measurable)

end RiemannResearch.Analysis.UnitProbe.VoidAverage
