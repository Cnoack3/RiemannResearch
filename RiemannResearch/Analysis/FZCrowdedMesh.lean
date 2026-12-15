import RiemannResearch.Analysis.FZInterlacedSamples
import RiemannResearch.Analysis.FZCrowdedTubes
import RiemannResearch.Analysis.FZLatticeMass
import Mathlib.Tactic

/-!
# Cover every crowded occurrence with one sampled tube

A lattice point is chosen below each ordinate. The entire second
half of the tube is still available for a neighboring occurrence.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric


open scoped Classical in
def crowdedCount (T δ a : ℝ) :=
  ∑ i : Copies T, if nearCore T δ a i then (1:ℝ) else 0

def coarseIndices (α T : ℝ) := Finset.Icc (-1:ℤ) (⌊α * T⌋+1)

theorem mesh_phase_mem {N l : ℕ} (hl : l ∈ Finset.range N) :
    phaseMesh N l ∈ Icc (0:ℝ) 1 := by
  have h := Finset.mem_range.mp hl
  have hn : 0 < N := by omega
  exact ⟨by unfold phaseMesh; positivity, (div_le_one (by positivity)).mpr
    (by exact_mod_cast h.le)⟩

theorem mesh_floor (x : ℝ) {N : ℕ} (hn : 0 < N) :
    ∃ l ∈ Finset.range N, 0 ≤ x - ((⌊x⌋:ℤ) + phaseMesh N l) ∧
      x - ((⌊x⌋:ℤ) + phaseMesh N l) ≤ 1 / (N:ℝ) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  let l := ⌊(N:ℝ) * Int.fract x⌋₊
  have h1 : (l:ℝ) ≤ N * Int.fract x := Nat.floor_le (mul_nonneg hN.le (Int.fract_nonneg _))
  have h2 : N * Int.fract x < (l:ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 := h1.trans_lt (mul_lt_of_lt_one_right hN (Int.fract_lt_one x))
  refine ⟨l, Finset.mem_range.mpr (by exact_mod_cast h3), ?_⟩
  rw [← sub_sub, ← Int.fract, phaseMesh]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hN).mpr (by linarith))
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
    linarith

theorem mesh_witness {α T a : ℝ} {N : ℕ} (hα : 0 < α) (hT : 1 < T)
    (hn : 0 < N) (ha : 0 < a) (hN : 2 / (α * a) * Real.log T ≤ (N:ℝ)) (i : Copies T) :
    ∃ l ∈ Finset.range N, ∃ j ∈ nodes α T (phaseMesh N l),
      |i.1.1.im - node α (phaseMesh N l) j| ≤ a / 2 / Real.log T := by
  let y := i.1.1.im
  have hL := Real.log_pos hT
  have hy : 0 < y := (mem_cutoff.mp i.1.2).2.1
  have hy' : y ≤ T := (mem_cutoff.mp i.1.2).2.2
  let j := ⌊α * y⌋
  have hj : 0 ≤ j := Int.floor_nonneg.mpr (by positivity)
  have hj' : j ≤ ⌊α * T⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left hy' hα.le)
  obtain ⟨l, hl, h1, h2⟩ := mesh_floor (α * y) hn
  let z := phaseMesh N l
  have hz : 0 ≤ z := (mesh_phase_mem hl).1
  have hu : (j:ℝ) + z ≤ α * y := sub_nonneg.mp h1
  have hn' : (0:ℝ) < N := by positivity
  have hny : node α z j ≤ y := (div_le_iff₀ hα).mpr (by linarith)
  have hq : 1 / (N:ℝ) ≤ a / 2 / Real.log T * α := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hn' hL]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hN
    linarith
  refine ⟨l, hl, j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
  · change |node α z j| ≤ T + 1
    rw [abs_of_nonneg (show 0 ≤ node α z j by unfold node; positivity)]
    linarith
  change |y - node α z j| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr hny), node, sub_le_comm, le_div_iff₀ hα]
  have h3 : α * y - ((j:ℝ) + z) ≤ 1 / (N:ℝ) := h2
  linarith

theorem crowd_cover {α T a : ℝ} {N : ℕ} (hα : 0 < α) (hT : 1 < T)
    (hn : 0 < N) (ha : 0 < a) (hN : 2 / (α * a) * Real.log T ≤ (N:ℝ)) (δ : ℝ) :
    crowdedCount T δ a ≤ ∑ l ∈ Finset.range N, ∑ j ∈ nodes α T (phaseMesh N l),
      crowdedRow T δ a (node α (phaseMesh N l) j) := by
  classical
  let v (i : Copies T) (l : ℕ) (j : ℤ) :=
    if |i.1.1.im - node α (phaseMesh N l) j| ≤ a / 2 / Real.log T ∧ nearCore T δ a i then
      (1:ℝ) else 0
  let J (l : ℕ) := nodes α T (phaseMesh N l)
  have hv (i : Copies T) (l : ℕ) (j : ℤ) : 0 ≤ v i l j := by unfold v; split <;> norm_num
  have hswap (l : ℕ) : ∑ j ∈ J l, crowdedRow T δ a (node α (phaseMesh N l) j) =
      ∑ i : Copies T, ∑ j ∈ J l, v i l j := Finset.sum_comm
  change _ ≤ ∑ l ∈ Finset.range N, ∑ j ∈ J l, crowdedRow T δ a (node α (phaseMesh N l) j)
  simp_rw [hswap]
  rw [Finset.sum_comm]
  unfold crowdedCount
  refine Finset.sum_le_sum fun i _ => ?_
  have hrow (l : ℕ) (_ : l ∈ Finset.range N) : 0 ≤ ∑ j ∈ J l, v i l j :=
    Finset.sum_nonneg fun j _ => hv i l j
  split
  · rename_i hi
    obtain ⟨l, hl, j, hj, hv'⟩ := mesh_witness hα hT hn ha hN i
    have he : v i l j = 1 := if_pos ⟨hv', hi⟩
    exact he.symm.le.trans ((Finset.single_le_sum (s := J l) (fun j _ => hv i l j) hj).trans
      (Finset.single_le_sum hrow hl))
  exact Finset.sum_nonneg hrow

end RiemannResearch.Analysis.FZInterval
