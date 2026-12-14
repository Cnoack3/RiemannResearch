import RiemannResearch.Analysis.FZCircleWindows
import RiemannResearch.Analysis.FZExteriorMass
import RiemannResearch.Analysis.FZSmoothedEndpoints
import Mathlib.Tactic

/-!
# The exact remaining window for LocalMass

For 0 ≤ c < 4 / 3, only arcs of total length 1/log T in the indicated
central strip have to be checked. The exterior estimate is unconditional.
We also record the optional one-log variant with slope 9 / 8. The target
and analytic motivation are in RH/FZEndpointEstimates.md, §§2–3.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

def coreWeight (T c δ : ℝ) (i : Copies T) :=
  if copyDisplacement T i ≤ δ then tilt T c i else 0

def coreArc (α T c δ z : ℝ) :=
  ∑ i : Copies T, cell (Real.log T) (point α T i) z (coreWeight T c δ i)

def CoreMass (α c : ℝ) (δ : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ z : ℝ, coreArc α T c (δ T) z ≤ A*T

theorem coreWeight_nonneg (T c δ : ℝ) (i : Copies T) : 0 ≤ coreWeight T c δ i := by
  unfold coreWeight tilt
  split <;> positivity

theorem tilt_split (T c δ : ℝ) (i : Copies T) :
    tilt T c i = coreWeight T c δ i +
      (if δ < copyDisplacement T i then tilt T c i else 0) := by
  unfold coreWeight
  by_cases h : copyDisplacement T i ≤ δ
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

theorem soft_split (α T c δ z : ℝ) :
    (∑ i, softWeight α c T z i) =
      (∑ i, soft (Real.log T) (point α T i) z (coreWeight T c δ i)) +
      ∑ i, soft (Real.log T) (point α T i) z
        (if δ < copyDisplacement T i then tilt T c i else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change soft (Real.log T) (point α T i) z (tilt T c i) = _
  unfold soft
  rw [← add_div,← tilt_split]

theorem soft_exterior_le (α T c δ z : ℝ) (hT : 1 ≤ T) :
    (∑ i, soft (Real.log T) (point α T i) z
      (if δ < copyDisplacement T i then tilt T c i else 0)) ≤ exterior T c δ := by
  unfold exterior badWeightedSum FiniteStrictTail.badSum
  refine Finset.sum_le_sum fun i _ => ?_
  have hL := Real.log_nonneg hT
  unfold soft tilt
  split
  · apply div_le_self (Real.exp_pos _).le
    exact one_le_pow₀ (by simpa using
      (mul_nonneg hL (abs_nonneg (offset (point α T i) z))))
  · simp


theorem localMass_of_core {α c D : ℝ} {δ : ℝ → ℝ}
    (h : CoreMass α c δ) (he : ∀ᶠ T : ℝ in atTop, exterior T c (δ T) ≤ D * T) :
    ∃ H : ℝ, LocalMass α c H := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨4*A + D,?_⟩
  filter_upwards [ha,he,eventually_gt_atTop (Real.exp 1)] with T hT ht hT'
  have hl : 1 < Real.log T := by
    simpa using Real.log_lt_log (Real.exp_pos 1) hT'
  have htp := (Real.exp_pos _).trans hT'
  intro z _
  rw [soft_split α T c (δ T),add_mul,mul_assoc]
  exact add_le_add (soft_of_cells (point α T) (coreWeight T c (δ T)) hl
    (coreWeight_nonneg T c (δ T)) (mul_nonneg hA htp.le) hT z)
    ((soft_exterior_le _ _ _ _ _ (by linarith [Real.add_one_le_exp 1])).trans ht)

theorem core_of_localMass {α c H : ℝ} (h : LocalMass α c H) (δ : ℝ → ℝ) :
    CoreMass α c δ := by
  refine ⟨9/4 * |H|,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with T ht hT
  have hl := Real.log_pos hT
  intro z
  have hfrac : Int.fract z ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have hu := (ht _ hfrac).trans (mul_le_mul_of_nonneg_right
    (le_abs_self H) (zero_lt_one.trans hT).le)
  unfold coreArc
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 9/4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (cell_le_soft hl.le (coreWeight_nonneg T c (δ T) i)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change soft _ _ _ _ ≤ soft (Real.log T) (point α T i) (Int.fract z) (tilt T c i)
  rw [soft,soft,offset_fract]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold coreWeight tilt
  split <;> simp [Real.exp_nonneg]

/-- Uniformity over all phase centers at one short width, retaining only
marks Ld ≤ 3 log L / (4 / 3-c), is necessary and sufficient. -/
theorem localMass_iff_ingham_core {α c : ℝ} (hc : 0 ≤ c) (hca : c < 4 / 3) :
    (∃ H : ℝ, LocalMass α c H) ↔
      CoreMass α c (fun T => radiusCut 3 (4 / 3) c T 0) := by
  refine ⟨fun ⟨_,h⟩ => core_of_localMass h _,fun h => ?_⟩
  obtain ⟨D,_,hd⟩ := ingham_exterior hc hca
  apply localMass_of_core (D := D) h
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp 1))] with T ht
  simpa using hd T ht 0 le_rfl

theorem localMass_iff_one_log_core {α c a : ℝ} (ha : UniformSelbergDensity a)
    (hc : 0 ≤ c) (hca : c < a) :
    (∃ H : ℝ, LocalMass α c H) ↔
      CoreMass α c (fun T => radiusCut 1 a c T 0) := by
  refine ⟨fun ⟨_,h⟩ => core_of_localMass h _,fun h => ?_⟩
  obtain ⟨D,_,hd⟩ := selberg_exterior ha hc hca
  apply localMass_of_core (D:=D) h
  filter_upwards [hd] with T ht
  simpa using ht 0 le_rfl

theorem localMass_iff_nine_eighths {α c : ℝ} (h : ConreyBaluyotDensityHypothesis)
    (hc : 0 ≤ c) (hca : c < 9 / 8) :
    (∃ H : ℝ, LocalMass α c H) ↔
      CoreMass α c (fun T => radiusCut 1 (9 / 8) c T 0) :=
  localMass_iff_one_log_core (h (9 / 8) (by norm_num) (by norm_num)) hc hca

#print axioms localMass_iff_ingham_core
#print axioms localMass_iff_nine_eighths

end RiemannResearch.Analysis.FZInterval
