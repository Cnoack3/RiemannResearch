import RiemannResearch.Analysis.FZSampleWindow
import RiemannResearch.Analysis.FZLatticeMass
import Mathlib.Tactic

/-!
# The remaining low-energy count is necessary and sufficient

At log T > 1 the closed arcs are shorter than a full turn. Every occurrence
has at most one lattice representative, even at an endpoint.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem node_inverse {α T z : ℝ} (ha : 0 < α) (hl : 1 < Real.log T)
    (i : Copies T) {j : ℤ} (hj : |i.1.1.im - node α z j| ≤ halfWidth α T) :
    offset (point α T i) z = α*i.1.1.im - (j+z) ∧
      Real.log T * |offset (point α T i) z| ≤ 1/2 := by
  let y := α*i.1.1.im
  have hL := zero_lt_one.trans hl
  have hw : Real.log T * |y - (j+z)| ≤ 1/2 := by
    rw [node,← mul_div_cancel_left₀ i.1.1.im ha.ne',← sub_div,abs_div,abs_of_pos ha,
      halfWidth,div_le_div_iff₀ ha (by positivity)] at hj
    apply le_of_mul_le_mul_left _ ha
    unfold y
    linarith
  have hs : |y - (j+z)| < 1/2 := by
    apply lt_of_mul_lt_mul_left _ hL.le
    linarith
  have hpt : point α T i = Int.fract y := rfl
  have he : offset (point α T i) z = y - (j+z) := by
    obtain ⟨hs1,hs2⟩ := abs_lt.mp hs
    rw [hpt,offset,show Int.fract y - z + 1 / 2 = y-z+1 / 2-⌊y⌋ by rw [Int.fract]; ring,
      Int.fract_sub_intCast,show y-z+1/2 = (y-(j+z)+1/2)+(j:ℝ) by ring,
      Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    ring
  exact ⟨he,by rw [he]; exact hw⟩

theorem arc_eq_lattice {α T z : ℝ} (ha : 0 < α) (hl : 1 < Real.log T)
    (hw : halfWidth α T < 1/2) (c δ : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
    coreArc α T c δ z =
      ∑ j ∈ nodes α T z, tubeMass T c δ (node α z j) (halfWidth α T) := by
  classical
  unfold tubeMass coreArc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell]
  split
  · rename_i hh
    obtain ⟨j,hj,he⟩ := node_witness ha hl hw hz i hh
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [coreWeight]
      split
      · rename_i hd
        have hm : InTube δ (node α z j) (halfWidth α T) i.1.1 := ⟨hd,he⟩
        exact (if_pos hm).symm
      · rename_i hd
        have hm : ¬ InTube δ (node α z j) (halfWidth α T) i.1.1 := fun h => hd h.1
        exact (if_neg hm).symm
    · intro k _ hne
      rw [if_neg]
      intro h
      have h1 := (node_inverse ha hl i h.2).1
      have h2 := (node_inverse ha hl i he).1
      exact hne (by exact_mod_cast (show (k:ℝ) = j by linarith))
  · rename_i hh
    symm
    exact Finset.sum_eq_zero fun j _ => if_neg (fun h => hh (node_inverse ha hl i h.2).2)


theorem localMass_iff_low_energy {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hc' : c ≤ 1 / 3) :
    (∃ H : ℝ, LocalMass α c H) ↔ LowEnergyCount α c := by
  refine ⟨?_,low_energy_suffices ha hc hc'⟩
  rintro ⟨H,h⟩
  obtain ⟨A,hA,hb⟩ := core_of_localMass h (coreRadius c)
  refine ⟨A,hA,?_⟩
  filter_upwards [hb,eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (max 1 (1/α)))] with T ht hT hl
  have hL := (le_max_left _ _).trans_lt hl
  have hL' := zero_lt_one.trans hL
  have hq := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hl)
  have hw : halfWidth α T < 1 / 2 := by
    rw [halfWidth,div_lt_iff₀ (by positivity)]
    linarith
  intro z hz
  refine ⟨2,4,by norm_num,by norm_num,by push_cast;linarith,?_⟩
  have hs := ht z
  rw [arc_eq_lattice ha hL hw c _ hz] at hs
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => tubeMass_nonneg _ _ _ _ _)) hs

#print axioms arc_eq_lattice
#print axioms localMass_iff_low_energy

end RiemannResearch.Analysis.FZInterval
