import RiemannResearch.Analysis.FZCoreMass
import RiemannResearch.Analysis.FZCoarseTube
import Mathlib.Tactic

/-!
# Weighted circle mass from local analytic estimates on one vertical lattice

This is the all-center assembly of the Jensen method in RH/FZEndpointEstimates.md §2.
The only sampled quantities in the disk condition are values of an analytic
product. No phase equidistribution, RH, or simplicity premise is used.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def node (α z : ℝ) (j : ℤ) := (j + z) / α

def nodes (α T z : ℝ) :=
  (Finset.Icc (-1 : ℤ) (⌊α*T⌋+1)).filter fun j => |node α z j| ≤ T+1

def halfWidth (α T : ℝ) := 1 / (2*α*Real.log T)

theorem node_witness {α T z : ℝ} (hα : 0 < α) (hL : 1 < Real.log T)
    (hw : halfWidth α T < 1 / 2) (hz : z ∈ Icc (0 : ℝ) 1) (i : Copies T)
    (h : Real.log T * |offset (point α T i) z| ≤ 1 / 2) :
    ∃ j ∈ nodes α T z, |i.1.1.im - node α z j| ≤ halfWidth α T := by
  let y := α * i.1.1.im
  let j := ⌊y-z+1 / 2⌋
  have hl := zero_lt_one.trans hL
  have hpt : point α T i = Int.fract y := rfl
  have he : offset (point α T i) z = y - (j+z) := by
    rw [hpt,offset,show Int.fract y - z + 1 / 2 = y-z+1 / 2-⌊y⌋ by rw [Int.fract]; ring,
      Int.fract_sub_intCast,Int.fract]
    dsimp only [j]
    ring
  rw [he] at h
  have hy : 0 < i.1.1.im := (mem_cutoff.mp i.1.2).2.1
  have hy' : i.1.1.im ≤ T := (mem_cutoff.mp i.1.2).2.2
  have h0 : 0 ≤ y := (mul_pos hα hy).le
  have h1 : y ≤ α*T := mul_le_mul_of_nonneg_left hy' hα.le
  have hj : |i.1.1.im - node α z j| ≤ halfWidth α T := by
    rw [node,← mul_div_cancel_left₀ i.1.1.im hα.ne',← sub_div,abs_div,abs_of_pos hα,
      halfWidth,div_le_div_iff₀ hα (by positivity)]
    dsimp only [y] at h
    linarith [mul_le_mul_of_nonneg_left h hα.le]
  have ht : |node α z j| ≤ T+1 := by
    rw [abs_le] at hj ⊢
    constructor <;> linarith
  refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,ht⟩,hj⟩
  · exact Int.le_floor.mpr (by push_cast; linarith [hz.2])
  · have hl' := Int.floor_le (y-z+1 / 2)
    have hu := Int.lt_floor_add_one (α*T)
    have hq : (j : ℝ) < (⌊α*T⌋ : ℝ)+2 := by dsimp only [j]; linarith [hz.1]
    have hh : j < ⌊α*T⌋+2 := by exact_mod_cast hq
    omega

/-- Move the circle condition to the real ordinate line. The inclusive
height cutoff is already built into the type of zero occurrences. -/
theorem arc_le_lattice {α T : ℝ} (hα : 0 < α) (hL : 1 < Real.log T)
    (hw : halfWidth α T < 1 / 2) (c δ : ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    coreArc α T c δ z ≤ ∑ j ∈ nodes α T z, tubeMass T c δ (node α z j) (halfWidth α T) := by
  classical
  unfold tubeMass coreArc
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  let v := fun j => if InTube δ (node α z j) (halfWidth α T) i.1.1 then tilt T c i else 0
  have hv : ∀ j, 0 ≤ v j := by intro j; unfold v tilt; split <;> positivity
  have hsum := Finset.sum_nonneg (s:=nodes α T z) fun j _ => hv j
  change cell _ _ _ _ ≤ ∑ j ∈ nodes α T z, v j
  rw [cell]
  split
  · rename_i hi
    rw [coreWeight]
    split
    · rename_i hd
      obtain ⟨j,hj,ht⟩ := node_witness hα hL hw hz i hi
      have hm : InTube δ (node α z j) (halfWidth α T) i.1.1 := ⟨hd,ht⟩
      exact (show tilt T c i = v j by unfold v; rw [if_pos hm]).le.trans
        (Finset.single_le_sum (fun j _ => hv j) hj)
    · exact hsum
  · exact hsum

/-- The aperture and radius cost are explicit. At a large radius the
unconditional unit-interval bound replaces the analytic estimate. -/
def LatticeTest (α c : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0 : ℝ) 1,
    ∃ r : ℤ → ℝ,
      (∀ j ∈ nodes α T z, 1 ≤ r j ∧ halfWidth α T ≤ r j / Real.log T ∧
        ((Real.log T ≤ 256*r j ∧ Real.log T * δ T ≤ r j) ∨
          DiskTest T (δ T) (node α z j) (halfWidth α T) (r j) K)) ∧
      ∑ j ∈ nodes α T z, r j * Real.exp (c * r j) ≤ A*T

theorem coreMass_of_lattice {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    {δ : ℝ → ℝ} (h : LatticeTest α c δ) : CoreMass α c δ := by
  obtain ⟨A,K,hA,hK,h⟩ := h
  obtain ⟨D,hD,hd⟩ := uniform_tubeCost hK
  refine ⟨D*A,mul_nonneg hD hA,?_⟩
  filter_upwards [h,eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (max 1 (1/α)))] with T ht hT hl
  have hL := (le_max_left _ _).trans_lt hl
  have hL' := zero_lt_one.trans hL
  have hq := (div_lt_iff₀ hα).mp ((le_max_right _ _).trans_lt hl)
  have hw : halfWidth α T < 1 / 2 := by
    rw [halfWidth,div_lt_iff₀ (by positivity)]
    linarith
  intro z
  let u := Int.fract z
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hp : coreArc α T c (δ T) z = coreArc α T c (δ T) u := by
    simp only [u,coreArc,cell,offset_fract]
  rw [hp]
  obtain ⟨r,hr,hb⟩ := ht u hu
  refine (arc_le_lattice hα hL hw c _ hu).trans ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hD)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hr1,hr2,he⟩ := hr j hj
  exact hd hT hc (Finset.mem_filter.mp hj).2 hw hr1 hr2 he

def coreRadius (c T : ℝ) := radiusCut 3 (4 / 3) c T 0

theorem localMass_of_lattice {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (hca : c < 4 / 3)
    (h : LatticeTest α c (coreRadius c)) : ∃ H : ℝ, LocalMass α c H :=
  (localMass_iff_ingham_core hc hca).mpr (coreMass_of_lattice hα hc h)

theorem hlawka_of_lattice {α c D K : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (hca : c < 4 / 3)
    (h : LatticeTest α c (coreRadius c)) (hk : 0 ≤ K) (hs : SmoothMajorant α c D K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, starD α T ≤ C / Real.log T := by
  obtain ⟨H,hm⟩ := localMass_of_lattice hα hc hca h
  exact hlawka_of_endpoints hk hm hs

#print axioms localMass_of_lattice
#print axioms hlawka_of_lattice

end RiemannResearch.Analysis.FZInterval
