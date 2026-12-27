import RiemannResearch.Analysis.PrimeShiftEnergyDrop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import RiemannResearch.Analysis.PrimeShiftInfiniteWave
import RiemannResearch.Analysis.PrimeShiftTupleAbel
import RiemannResearch.Analysis.PrimeShiftTupleOccupancy
import RiemannResearch.Analysis.PrimeShiftTupleSeries
import RiemannResearch.Analysis.PrimeShiftTupleDyadic
import RiemannResearch.Analysis.PrimeShiftRank
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Boundary slope of the reversible pair energy

Source: user-provided Mellin and Fourier argument. The scalar kernel
squeezes the slope between the first moments at two damping levels.
-/
noncomputable section
open Finset Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.PrimeShift.Reversible

def slope (s : ℝ) := dropEnergy s / s

def speed (j : ℕ) : ℝ := j * Real.log 2

def rate (s : ℝ) (j : ℕ) : ℝ := radius s ^ j * (1 - radius s ^ j) / s

theorem speed_nonneg (j : ℕ) : 0 ≤ speed j :=
  mul_nonneg (Nat.cast_nonneg j) (Real.log_nonneg (by norm_num))

theorem rate_bounds {s : ℝ} (hs : 0 < s) (j : ℕ) :
    speed j * (radius s ^ j)^2 ≤ rate s j ∧ rate s j ≤ speed j * radius s ^ j := by
  have e : radius s ^ j = Real.exp (-(s * speed j)) := by
    rw [radius, ← Real.exp_nat_mul, speed]
    congr 1
    ring
  have hp : 0 ≤ radius s ^ j := pow_nonneg (radius_mem hs).1.le j
  have lo : s * speed j * radius s ^ j ≤ 1 - radius s ^ j := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s * speed j)) hp
    rw [e, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    rw [e]
    linarith only [h]
  have hi : 1 - radius s ^ j ≤ s * speed j := by
    rw [e]
    linarith only [Real.add_one_le_exp (-(s * speed j))]
  rw [rate, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lo hp]
  · linarith only [mul_le_mul_of_nonneg_left hi hp]

theorem rate_range {s : ℝ} (hs : 0 < s) (j : ℕ) :
    0 ≤ rate s j ∧ rate s j ≤ speed j := by
  obtain ⟨hl,hu⟩ := radius_mem hs
  obtain ⟨lo,hi⟩ := rate_bounds hs j
  exact ⟨(mul_nonneg (speed_nonneg j) (sq_nonneg _)).trans lo,
    hi.trans (mul_le_of_le_one_right (speed_nonneg j) (pow_le_one₀ hl.le hu.le))⟩

theorem rate_limit (j : ℕ) :
    Tendsto (fun s => rate s j) (𝓝[>] (0 : ℝ)) (𝓝 (speed j)) := by
  have hr : Tendsto radius (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have he : Continuous radius := by unfold radius; fun_prop
    simpa [radius] using he.tendsto 0
  have lo : Tendsto (fun s => speed j * (radius s ^ j)^2) (𝓝[>] (0 : ℝ)) (𝓝 (speed j)) := by
    simpa only [one_pow,mul_one] using ((hr.pow j).pow 2).const_mul (speed j)
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    (hp.mono fun _ hs => (rate_bounds hs j).1)
    (hp.mono fun _ hs => (rate_range hs j).2)

theorem slope_series {s : ℝ} (hs : 0 < s) :
    HasSum (fun j => square j * rate s j) (slope s) := by
  simpa only [slope, piece, rate, mul_div_assoc] using (drop_series hs).div_const s

def slopeMoment (a : ℕ → ℝ) (j : ℕ) := a j * speed j

def responseSlope (a : ℕ → ℝ) (s : ℝ) := ∑' j, a j * rate s j

theorem slope_eq {s : ℝ} (hs : 0 < s) : slope s = responseSlope square s :=
  (slope_series hs).tsum_eq.symm

theorem rate_majorant {s : ℝ} (hs : 0 < s) (a : ℕ → ℝ) (j : ℕ) :
    ‖a j * rate s j‖ ≤ ‖slopeMoment a j‖ := by
  rw [slopeMoment, norm_mul, norm_mul, Real.norm_eq_abs (rate _ _),
    Real.norm_eq_abs (speed _), abs_of_nonneg (rate_range hs j).1,
    abs_of_nonneg (speed_nonneg j)]
  exact mul_le_mul_of_nonneg_left (rate_range hs j).2 (norm_nonneg _)

theorem moment_limit {a : ℕ → ℝ} (ha : Summable (slopeMoment a)) :
    Tendsto (responseSlope a) (𝓝[>] (0 : ℝ)) (𝓝 (∑' j, slopeMoment a j)) := by
  unfold responseSlope
  apply tendsto_tsum_of_dominated_convergence ha.norm
  · exact fun j => (rate_limit j).const_mul (a j)
  · have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    exact hp.mono fun _ hs => rate_majorant hs a

theorem finite_lower {s : ℝ} (hs : 0 < s) (F : Finset ℕ) :
    ∑ j ∈ F, slopeMoment square j * (radius s ^ j)^2 ≤ slope s := by
  have h := slope_series hs
  rw [← h.tsum_eq]
  refine le_trans ?_ (h.summable.sum_le_tsum F
    (fun j _ => mul_nonneg (square_range j).1 (rate_range hs j).1))
  refine sum_le_sum fun j _ => ?_
  rw [slopeMoment,mul_assoc]
  exact mul_le_mul_of_nonneg_left (rate_bounds hs j).1 (square_range j).1

theorem slope_top_iff :
    Tendsto slope (𝓝[>] (0 : ℝ)) atTop ↔ ¬ Summable (slopeMoment square) := by
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hn (j : ℕ) : 0 ≤ slopeMoment square j :=
    mul_nonneg (square_range j).1 (speed_nonneg j)
  constructor
  · intro h hs
    obtain ⟨s,hs',ht⟩ := (hp.and
      (h.eventually (eventually_gt_atTop (∑' j, slopeMoment square j)))).exists
    have hx := slope_series hs'
    rw [← hx.tsum_eq] at ht
    exact (not_lt.mpr (hx.summable.tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_left (rate_range hs' j).2 (square_range j).1) hs)) ht
  · intro h
    refine tendsto_atTop.2 fun b => ?_
    have hex : ∃ J : ℕ, b < ∑ j ∈ range J, slopeMoment square j := by
      by_contra! hc
      exact h (summable_of_sum_range_le hn hc)
    obtain ⟨J,hJ⟩ := hex
    have hm : Tendsto (fun s => ∑ j ∈ range J, square j * rate s j)
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ j ∈ range J, slopeMoment square j)) := by
      apply tendsto_finsetSum
      exact fun j _ => (rate_limit j).const_mul (square j)
    filter_upwards [hp,hm.eventually (lt_mem_nhds hJ)] with s hs hb
    have hx := slope_series hs
    rw [← hx.tsum_eq]
    exact hb.le.trans (hx.summable.sum_le_tsum _ (fun j _ =>
      mul_nonneg (square_range j).1 (rate_range hs j).1))

theorem slope_finite (h : Summable (slopeMoment square)) :
    Tendsto slope (𝓝[>] (0 : ℝ)) (𝓝 (∑' j, slopeMoment square j)) := by
  apply (moment_limit h).congr'
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  filter_upwards [hp] with s hs
  exact (slope_eq hs).symm

/-- Every real upper bound fails on every punctured right neighborhood. -/
def unboundedSlope : Prop :=
  ∀ C η : ℝ, 0 < η → ∃ s : ℝ, 0 < s ∧ s < η ∧ C < slope s

theorem unboundedSlope_iff :
    unboundedSlope ↔ Tendsto slope (𝓝[>] (0 : ℝ)) atTop := by
  constructor
  · intro h
    rw [slope_top_iff]
    intro hs
    obtain ⟨s,hp,_,ht⟩ := h (∑' j, slopeMoment square j) 1 zero_lt_one
    have hx := slope_series hp
    rw [← hx.tsum_eq] at ht
    exact (not_lt.mpr (hx.summable.tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_left (rate_range hp j).2 (square_range j).1) hs)) ht
  · intro h C η hη
    have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    have hu : ∀ᶠ s : ℝ in 𝓝[>] 0, s < η :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hη)
    exact (hp.and (hu.and (h.eventually (eventually_gt_atTop C)))).exists

theorem slope_energy (rh : RiemannHypothesis) :
    Tendsto slope (𝓝[>] (0 : ℝ)) atTop ↔ Tendsto energy (𝓝[>] (0 : ℝ)) atTop := by
  rw [← unboundedSlope_iff, ← no_linear_bound_iff rh]
  constructor
  · intro h C η hη
    obtain ⟨s,hs,he,hc⟩ := h C η hη
    exact ⟨s,hs,he,(lt_div_iff₀ hs).mp hc⟩
  · intro h C η hη
    obtain ⟨s,hs,he,hc⟩ := h C η hη
    exact ⟨s,hs,he,(lt_div_iff₀ hs).mpr hc⟩

theorem slope_twins (rh : RiemannHypothesis) :
    Tendsto slope (𝓝[>] (0 : ℝ)) atTop ↔ ∀ N : ℕ, ∃ p > N, Twin p :=
  (slope_energy rh).trans (infinite_energy_iff rh)

theorem slope_of_finite (rh : RiemannHypothesis) (hf : ¬ ∀ N : ℕ, ∃ p > N, Twin p) :
    Summable (slopeMoment square) ∧
    Tendsto slope (𝓝[>] (0 : ℝ)) (𝓝 (∑' j, slopeMoment square j)) := by
  have h : Summable (slopeMoment square) := by
    by_contra hn
    exact hf ((slope_twins rh).mp (slope_top_iff.mpr hn))
  exact ⟨h,slope_finite h⟩

theorem radius_pow_eq (s : ℝ) (j : ℕ) :
    radius s ^ j = Real.exp (-(s * speed j)) := by
  rw [radius, ← Real.exp_nat_mul, speed]
  congr 1
  ring

theorem radius_pow_order {s t : ℝ} (hst : s ≤ t) (j : ℕ) :
    radius t ^ j ≤ radius s ^ j := by
  rw [radius_pow_eq, radius_pow_eq]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst (speed_nonneg j)))

theorem rate_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (j : ℕ) :
    rate t j ≤ rate s j := by
  have ht := hs.trans_le hst
  have hp := pow_pos (radius_mem hs).1 j
  have aux (u : ℝ) : (1 - (u - s) * speed j) * radius s ^ j ≤ radius u ^ j := by
    have hb := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((u-s)*speed j))) hp.le
    rw [radius_pow_eq,← Real.exp_add,
      show -((u-s)*speed j) + -(s * speed j) = -(u * speed j) by ring] at hb
    rw [radius_pow_eq,radius_pow_eq]
    linarith only [hb]
  have h0 : s * speed j * radius s ^ j ≤ 1 - radius s ^ j := by
    have h := aux 0
    rw [show radius 0 = 1 by simp [radius],one_pow] at h
    linarith only [h]
  have h1 : (1 - radius t ^ j) / t ≤ (1 - radius s ^ j) / s := by
    rw [div_le_div_iff₀ ht hs]
    linarith only [mul_le_mul_of_nonneg_left (aux t) hs.le,
      mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hst)]
  rw [rate,rate,mul_div_assoc,mul_div_assoc]
  exact mul_le_mul (radius_pow_order hst j) h1
    (div_nonneg (sub_nonneg.mpr (pow_le_one₀ (radius_mem ht).1.le
      (radius_mem ht).2.le)) ht.le) hp.le

theorem slope_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    slope t ≤ slope s := by
  have ht := slope_series (hs.trans_le hst)
  have hp := slope_series hs
  rw [← ht.tsum_eq,← hp.tsum_eq]
  exact ht.summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (rate_antitone hs hst j) (square_range j).1)
    hp.summable

theorem persistent_lower {j : ℕ} (hj : 0 < j) {s : ℝ} (hs : 0 < s)
    (hu : s ≤ 1 / (j : ℝ)) :
    slopeMoment square j / 4 ≤ slope s := by
  have h := finite_lower hs {j}
  rw [sum_singleton] at h
  refine le_trans ?_ h
  have he := radius_pow_order hu j
  rw [peak hj] at he
  have hm : 0 ≤ slopeMoment square j := mul_nonneg (square_range j).1 (speed_nonneg j)
  have hd := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) he 2
  linarith only [mul_le_mul_of_nonneg_left hd hm]

theorem occupied_interval (rh : RiemannHypothesis) :
    ∀ᶠ j : ℕ in atTop, 0 < delta j → ∀ s : ℝ, 0 < s → s ≤ 1 / (j : ℝ) →
      speed j / 8 < slope s := by
  have ht := (bit_summable rh).tendsto_atTop_zero
  have h1 : Tendsto (fun j => (boundedMass j - bit j + 1)^2) atTop (𝓝 (1 : ℝ)) := by
    simpa only [zero_add,one_pow] using (ht.add_const 1).pow 2
  filter_upwards [eventually_gt_atTop 0,h1.eventually
    (lt_mem_nhds (by norm_num : (1 : ℝ)/2 < 1))] with j hj h
  intro hd s hs hu
  have h2 : 1 / 2 < square j := by simpa only [square,bit,if_pos hd,sub_add_cancel] using h
  have hx : 0 < speed j := mul_pos (by exact_mod_cast hj) (Real.log_pos (by norm_num))
  refine lt_of_lt_of_le ?_ (persistent_lower hj hs hu)
  rw [slopeMoment]
  linarith only [mul_lt_mul_of_pos_right h2 hx]

end RiemannResearch.Analysis.PrimeShift.Reversible
