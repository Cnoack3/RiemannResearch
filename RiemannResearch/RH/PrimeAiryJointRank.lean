import RiemannResearch.Analysis.WienerPassageEnvelope
import RiemannResearch.Analysis.FiniteWienerStack
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.RH.PrimeAiryBrownianClock
import RiemannResearch.RH.PrimeAiryGrid
import RiemannResearch.RH.PrimeAiryDisplacement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost sure recovery from finite Wiener passages at growing ranks

The arithmetic input is the signed prime grid and its deterministic barrier
rate. We use the same Wiener stack at every rank. The raw grid maximum,
divided by the square root of the mesh parameter, is a different statistic
from the logarithmic cost of its event at zero. No scalar edge limit,
Fredholm law, or bound on rare-event probabilities is used.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open RiemannResearch.Analysis.PrimePhasePassage.FiniteStack
open RiemannResearch.Analysis.PrimePhasePassage.SharedArray
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian

def envelope (r : ℕ) (u : ℝ) : ℝ := (6 * u + 4) * (r : ℝ) ^ (2 / 3 : ℝ)

theorem centered_envelope {r : ℕ} (hr : 0 < r) {ω : Stack} {u : ℝ} (hu : 0 ≤ u)
    (hgood : ω ∉ badCells r u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |first r ω x - x ^ 2| ≤ envelope r u := by
  have h₁ : 1 ≤ scale r := Real.one_le_rpow (by exact_mod_cast hr) (by norm_num)
  have h₂ : 1 ≤ scale r ^ 2 := one_le_pow₀ h₁
  have h₄ : scale r ^ 4 = (r : ℝ) ^ (2 / 3 : ℝ) := by
    unfold scale sixth
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (r : ℝ))]
    norm_num
  have hh : 0 ≤ offset r x ∧ offset r x ≤ 1 := by
    unfold offset
    exact ⟨div_nonneg hx.1 (sq_nonneg _),
      (div_le_one (by linarith : 0 < scale r ^ 2)).mpr (hx.2.trans h₂)⟩
  have ht : 0 + duration r r x ∈ Icc (0 : ℝ) 3 := by
    rw [duration,ratio_self hr]
    constructor <;> linarith [hh.1,hh.2]
  have hb := mul_le_mul_of_nonneg_left (passage_envelope hr hu hgood ht) (scale_pos hr).le
  rw [← sixth_cube (by positivity : (0 : ℝ) ≤ r)] at hb
  change scale r * |block 0 r 0 (0 + duration r r x) ω| ≤
      scale r * (6 * scale r ^ 3 * u) at hb
  have hb' : |scale r * block 0 r 0 (0 + duration r r x) ω| ≤
      scale r * (6 * scale r ^ 3 * u) := by
    rw [abs_mul,abs_of_nonneg (scale_pos hr).le]
    exact hb
  have hlin : 0 ≤ x * scale r ^ 2 := mul_nonneg hx.1 (sq_nonneg _)
  have hub : x * scale r ^ 2 ≤ scale r ^ 4 := by
    calc
      _ ≤ 1 * scale r ^ 2 := mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
      _ ≤ scale r ^ 4 := by nlinarith [sq_nonneg (scale r ^ 2 - 1)]
  rw [first, add_sub_cancel_right, centered, ratio_self hr, envelope, ← h₄]
  have hp := pow_nonneg (scale_pos hr).le 4
  rw [abs_le]
  constructor <;> linarith only [hp,hub,hlin,(abs_le.mp hb').1,(abs_le.mp hb').2]

/-- Every center and every mesh, on the same event. -/
theorem grid_deviation {r : ℕ} (hr : 0 < r) {ω : Stack} {u : ℝ} (hu : 0 ≤ u)
    (hgood : ω ∉ badCells r u) (s n : ℕ) :
    |grid s n (first r ω) - barrier s n| ≤ envelope r u := by
  have hx (j : ℕ) (hj : j ≤ n) : (j : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
    by_cases hn : n = 0
    · simp [hn]
    exact ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < n)).mpr
      (Nat.cast_le.mpr hj)⟩
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply (Finset.sup'_le_iff _ _).mpr
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact add_le_add (abs_le.mp (centered_envelope hr hu hgood (hx j hj'))).2
      (Finset.le_sup' (fun i => height s i / Real.sqrt n) hj)
  · apply sub_le_iff_le_add.mpr
    apply (Finset.sup'_le_iff _ _).mpr
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hle := le_grid s n (first r ω) hj'
    unfold score at hle
    linarith only [hle,(abs_le.mp (centered_envelope hr hu hgood (hx j hj'))).1]

theorem grid_deviation_probability {r : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u) :
    law.real {ω | ∃ s n, envelope r u < |grid s n (first r ω) - barrier s n|} ≤
      16 * (r : ℝ)^2 * Real.exp (1 / 2 - u) := by
  refine le_trans (measureReal_mono ?_) (badCells_le hr u)
  rintro ω ⟨s,n,h⟩
  by_contra hn
  exact h.not_ge (grid_deviation hr hu hn s n)

/-- The rank and the grid need not be successive limits. This is the entire
rank restriction, including the logarithmic loss from the cell maximum. -/
def Fits (ρ N : ℕ → ℕ) : Prop :=
  Tendsto ρ atTop atTop ∧ Tendsto N atTop atTop ∧
    Tendsto (fun k => envelope (ρ k) (level (ρ k)) / Real.sqrt (N k)) atTop (𝓝 0)

/-- A pathwise transfer for arbitrary moving centers and a deterministic
normalization. In particular the same null set works for all schedules. -/
theorem transfer_deviation :
    ∀ᵐ ω ∂law, ∀ ρ N S : ℕ → ℕ, ∀ w : ℕ → ℝ, Tendsto ρ atTop atTop →
      Tendsto (fun k => |w k| * envelope (ρ k) (level (ρ k))) atTop (𝓝 0) →
      Tendsto (fun k => w k * (grid (S k) (N k) (first (ρ k) ω) -
        barrier (S k) (N k))) atTop (𝓝 0) := by
  filter_upwards [eventually_good_cells] with ω hω ρ N S w hr hsize
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simp only [Function.comp_def]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hsize
  filter_upwards [hr.eventually hω, hr.eventually (eventually_ge_atTop 1)] with k hk hk'
  have hp := Real.log_nonneg (show (1 : ℝ) ≤ ρ k by exact_mod_cast hk')
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (grid_deviation hk' (by unfold level; positivity) hk _ _) (abs_nonneg _)

/-- The unconditioned law of the stack is the only probability input. -/
theorem joint_rank_limit :
    ∀ᵐ ω ∂law, ∀ ρ N : ℕ → ℕ, Fits ρ N → ∀ s : ℕ, 3 ≤ s →
      Tendsto (fun k => grid s (N k) (first (ρ k) ω) / Real.sqrt (N k))
        atTop (𝓝 (Real.log (growth s))) := by
  filter_upwards [transfer_deviation] with ω hω ρ N h s hs
  have herr := hω ρ N (fun _ => s) (fun k => (Real.sqrt (N k))⁻¹) h.1 (by
    simpa only [abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_comm]
      using h.2.2)
  have hmain := (barrier_rate hs).comp h.2.1
  simpa only [Function.comp_apply, zero_add, ← div_eq_inv_mul, sub_div, sub_add_cancel]
    using herr.add hmain

/-- The outer limit of the observed finite passages recovers the largest
horizontal displacement. The inner limit exists for every center from 3 on. -/
theorem joint_rank_displacement :
    ∀ᵐ ω ∂law, ∀ ρ N : ℕ → ℕ, Fits ρ N →
      Tendsto (fun s : ℕ => (s : ℝ) * limUnder atTop
        (fun k => grid s (N k) (first (ρ k) ω) / Real.sqrt (N k)))
        atTop (𝓝 maximalDisplacement) := by
  filter_upwards [joint_rank_limit] with ω hω ρ N h
  refine outer_limit.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with s hs
  rw [(hω ρ N h s hs).limUnder_eq]

theorem joint_rank_iff_RH :
    ∀ᵐ ω ∂law, ∀ ρ N : ℕ → ℕ, Fits ρ N →
      (Tendsto (fun s : ℕ => (s : ℝ) * limUnder atTop
        (fun k => grid s (N k) (first (ρ k) ω) / Real.sqrt (N k)))
        atTop (𝓝 0) ↔ RiemannHypothesis) := by
  filter_upwards [joint_rank_displacement] with ω hω ρ N h
  rw [← maximalDisplacement_eq_zero_iff_RH]
  exact ⟨fun hh => tendsto_nhds_unique (hω ρ N h) hh, fun hh => hh ▸ hω ρ N h⟩

/-- Any fixed power margin over rank to the 4/3 in the mesh is sufficient. -/
theorem fits_of_power {ρ N : ℕ → ℕ} (hr : Tendsto ρ atTop atTop)
    (hn : Tendsto N atTop atTop) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ k in atTop, (ρ k : ℝ) ^ (2 / 3 + δ) ≤ Real.sqrt (N k)) : Fits ρ N := by
  have hρ : Tendsto (fun k => (ρ k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hl : Tendsto (fun k => Real.log (ρ k) / (ρ k : ℝ) ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero.comp hρ
  have hc : Tendsto (fun k => (7 : ℝ) / (ρ k : ℝ) ^ δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hd).comp hρ)
  have hb := hc.add (hl.const_mul 24)
  rw [mul_zero,add_zero] at hb
  refine ⟨hr,hn,squeeze_zero' ?_ ?_ hb⟩
  · filter_upwards [hr.eventually (eventually_ge_atTop 1)] with k hk
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ ρ k by exact_mod_cast hk)
    unfold envelope level
    positivity
  · filter_upwards [hr.eventually (eventually_ge_atTop 1), h] with k hk hsize
    have hpos : (0 : ℝ) < ρ k := by exact_mod_cast hk
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ ρ k by exact_mod_cast hk)
    refine (div_le_div_of_nonneg_left (by unfold envelope level; positivity)
      (by positivity) hsize).trans_eq ?_
    rw [Real.rpow_add hpos]
    unfold envelope level
    field_simp
    ring

theorem fits_square : Fits (fun k => k) (fun k => k ^ 2) := by
  have hn : Tendsto (fun k : ℕ => k ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (f := fun k => k) ?_ tendsto_id
    intro k
    exact Nat.le_self_pow (by decide) _
  refine fits_of_power tendsto_id hn (δ := 1 / 3) (by norm_num) ?_
  filter_upwards with k
  rw [show (2 / 3 + 1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one, Nat.cast_pow,
    Real.sqrt_sq (by positivity)]

/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.grid_deviation_probability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grid_deviation_probability
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.joint_rank_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_rank_limit
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.joint_rank_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_rank_displacement
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.joint_rank_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_rank_iff_RH
/-- info: 'RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian.fits_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fits_square

end RiemannResearch.RH.Burnol.PrimeAiryGrid.Brownian
