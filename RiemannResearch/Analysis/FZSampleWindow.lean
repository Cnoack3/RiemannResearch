import RiemannResearch.Analysis.FZSampleDistribution
import RiemannResearch.Analysis.FZActualSmoothing
import RiemannResearch.Analysis.FZCoarseTube
import Mathlib.Tactic

/-!
# Isolating the remaining lattice samples for LocalMass

The full core on high-energy nodes is summable at scale T. No disk
estimates are needed on these nodes. This is a direct consequence of
the actual product distribution and the unit-interval zero count.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators ComplexConjugate
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

theorem core_mark_le {T c : ℝ} (ht : 1 < T) (hl : 1 ≤ Real.log T) (hc : c ≤ 1/3) :
    Real.log T * coreRadius c T ≤ 3 * Real.log (Real.log T) := by
  have hL := Real.log_pos ht
  have hd : 1 ≤ 4/3-c := by linarith
  rw [coreRadius,radiusCut,add_zero,← mul_div_assoc,div_le_iff₀
    (mul_pos (zero_lt_one.trans_le hd) hL)]
  push_cast
  have hll := Real.log_nonneg hl
  nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hL.le hll)]

theorem coreTube_uniform :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 4 ≤ T → 1 ≤ Real.log T →
      ∀ c : ℝ, 0 ≤ c → c ≤ 1/3 → ∀ t h : ℝ, |t| ≤ T+1 → h < 1/2 →
        tubeMass T c (coreRadius c T) t h ≤ B * Real.exp ((1+3*c)*Real.log (Real.log T)) := by
  obtain ⟨B,hB,hb⟩ := local_zero_count
  have hb0 := zero_lt_one.trans_le hB
  refine ⟨2*B,by positivity,?_⟩
  intro T ht hl c hc hc' t h hpos hh
  have ht' : 1 < T := by linarith
  have hlt : |t-1/2|+3 ≤ T^2 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hpos
    have hh' : |t-1/2| ≤ T+2 := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith
  have hlog := Real.log_le_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  push_cast at hlog
  refine (tubeMass_unit ht' hc hh (core_mark_le ht' hl hc')).trans ?_
  refine (mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left hlog hb0.le))
    (Real.exp_nonneg _)).trans_eq ?_
  rw [add_mul,Real.exp_add,one_mul,Real.exp_log (Real.log_pos ht')]
  ring


def tubeRow (α c T z : ℝ) (j : ℤ) : ℝ :=
  tubeMass T c (coreRadius c T) (node α z j) (halfWidth α T)

def sampleCut (c T : ℝ) :=
  max 1 ((3 + 9*c/4) * Real.log (Real.log T))

/-- An arbitrary extra margin has an explicit exponentially decaying cost. -/
theorem high_energy_tubes :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 4 ≤ T → 1 ≤ Real.log T →
      ∀ X Y : ℕ, 1 ≤ X → X < Y → (Y:ℝ) ≤ 2*T →
      ∀ α z c : ℝ, 0 ≤ c → c ≤ 1/3 → halfWidth α T < 1/2 → ∀ g : ℝ, 0 ≤ g →
      ∑ j ∈ (nodes α T z).filter (fun j =>
        sampleCut c T + g ≤ Real.log (sampleLevel α T z X Y j)), tubeRow α c T z j ≤
          D*T*Real.exp (-(4/3)*g) := by
  obtain ⟨C,hC,h⟩ := sample_tail_unconditional
  obtain ⟨B,hB,hb⟩ := coreTube_uniform
  refine ⟨C*B,by positivity,?_⟩
  intro T ht hl X Y hx hy hY α z c hc hc' hw g hg
  have ht' : 1 < T := by linarith
  have ht0 : 0 < T := by linarith
  let u := sampleCut c T + g
  let J := (nodes α T z).filter fun j => u ≤ Real.log (sampleLevel α T z X Y j)
  have hu : 1 ≤ u := (le_max_left _ _).trans (le_add_of_nonneg_right hg)
  let L := Real.log (Real.log T)
  have hcut : (3 + 9*c/4) * L ≤ sampleCut c T := le_max_right _ _
  have he : 3*L - 4/3*u + (1+3*c)*L ≤ -(4/3)*g := by
    unfold u
    linarith
  refine le_trans (b:=∑ _ ∈ J, B*Real.exp ((1+3*c)*L)) ?_ ?_
  · refine Finset.sum_le_sum fun j hj => hb T ht hl c hc hc' _ _
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2 hw
  · rw [Finset.sum_const,nsmul_eq_mul]
    have hj := h T ht' hl X Y hx hy hY α z (nodes α T z) u hu
    refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ B*Real.exp ((1+3*c)*L))).trans ?_
    change C*T*Real.exp (3*L-4/3*u)*(B*Real.exp ((1+3*c)*L)) ≤ _
    rw [mul_mul_mul_comm,← Real.exp_add,mul_right_comm C T B]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

def lowEnergy (α c T z : ℝ) (X Y : ℕ) :=
  (nodes α T z).filter fun j => Real.log (sampleLevel α T z X Y j) < sampleCut c T

def LowEnergyCount (α c : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ z ∈ Icc (0:ℝ) 1,
    ∃ X Y : ℕ, 1 ≤ X ∧ X < Y ∧ (Y:ℝ) ≤ 2*T ∧
      ∑ j ∈ lowEnergy α c T z X Y, tubeRow α c T z j ≤ A*T

theorem low_energy_suffices {α c : ℝ} (ha : 0 < α) (hc : 0 ≤ c) (hc' : c ≤ 1/3)
    (h : LowEnergyCount α c) : ∃ H : ℝ, LocalMass α c H := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨D,hD,hd⟩ := high_energy_tubes
  apply (localMass_iff_ingham_core hc (by linarith : c < 4/3)).mpr
  refine ⟨A+D,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (4:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (max 1 (1/α)))] with T ht hT hl
  have hL := (le_max_left _ _).trans_lt hl
  have hL' := zero_lt_one.trans hL
  have hq := (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hl)
  have hw : halfWidth α T < 1 / 2 := by
    rw [halfWidth,div_lt_iff₀ (by positivity)]
    linarith
  intro z
  let u := Int.fract z
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hp : coreArc α T c (coreRadius c T) z = coreArc α T c (coreRadius c T) u := by
    simp only [u,coreArc,cell,offset_fract]
  change coreArc α T c (coreRadius c T) z ≤ _
  rw [hp]
  obtain ⟨X,Y,hx,hy,hY,hs⟩ := ht u hu
  have hd' := hd T hT hL.le X Y hx hy hY α u c hc hc' hw 0 le_rfl
  simp only [add_zero,mul_zero,Real.exp_zero,mul_one] at hd'
  refine (arc_le_lattice ha hL hw c _ hu).trans ?_
  let p (j : ℤ) := Real.log (sampleLevel α T u X Y j) < sampleCut c T
  change ∑ j ∈ nodes α T u, tubeRow α c T u j ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not (nodes α T u) p,add_mul]
  refine add_le_add hs ?_
  simpa only [p,not_lt] using hd'

#print axioms high_energy_tubes
#print axioms low_energy_suffices

end RiemannResearch.Analysis.FZInterval
