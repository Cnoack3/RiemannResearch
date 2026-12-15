import RiemannResearch.Analysis.FZCrowdedBudget
import RiemannResearch.Analysis.FZMeshEnergy
import RiemannResearch.Analysis.FZShiftedTransfer
import Mathlib.Tactic

/-!
# A consequence of the precise shifted comparison at positive tilt

The mesh has order log T. The excess energy of all its nodes
together is only O(T). At positive tilt the remaining exceptional
nodes contribute o(T log T) even using the full unit-interval cost.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

theorem comparison_width {α κ : ℝ} (hα : 0 < α) (hk : 1 ≤ κ) (K : ℝ) :
    ∃ a : ℝ, 0 < a ∧ 3 * a < 1 ∧ 2 * α * a ≤ 1 ∧ 36 * κ * circleCap κ K * a < 1 := by
  have hk' := zero_lt_one.trans_le hk
  have hm : 0 < circleCap κ K := Real.exp_pos _
  let d := 4 + 2 * α + 36 * κ * circleCap κ K
  have hd : 0 < d := by unfold d; positivity
  have h : 0 < 36 * κ * circleCap κ K := by positivity
  refine ⟨1 / d, by positivity, ?_, ?_, ?_⟩
  all_goals
    rw [← mul_div_assoc, mul_one]
    first | rw [div_lt_one hd] | rw [div_le_one hd]
    unfold d
    linarith

theorem crowd_bound_of_comparison {α c κ K a : ℝ} (hα : 0 < α)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ)
    (ha : 0 < a) (ha' : 3 * a < 1) (hw : 2 * α * a ≤ 1)
    (hcost : 36 * κ * circleCap κ K * a < 1) (hp : ShiftedComparison α c κ K) :
    ∃ U V : ℝ, 0 ≤ U ∧ 0 ≤ V ∧ ∀ᶠ T : ℝ in atTop,
      crowdedCount T (radiusCut 1 1 c T 0) a ≤
        U * T + V * T * Real.log T * (Real.log T / Real.exp (thinMark c T)) := by
  obtain ⟨H₀, P, h₀, hP, he⟩ := meshStack_sum
  obtain ⟨H, ⟨C, G, hC, hG, hp'⟩, hH⟩ :=
    ((crowd_phase_bound hα hk hK hκ ha ha' hw hcost hp).and
      (eventually_ge_atTop H₀)).exists
  let D := 2 / (α * a) + 1
  have hd : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have hd0 := zero_lt_one.trans_le hd
  refine ⟨C * P * D^2, D * G, by positivity, by positivity, ?_⟩
  filter_upwards [hp', eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with T ht ht' hl
  have ht0 := zero_lt_one.trans ht'
  have hL := Real.log_pos ht'
  let N := ⌈2 / (α * a) * Real.log T⌉₊
  have hN : 2 / (α * a) * Real.log T ≤ (N:ℝ) := Nat.le_ceil _
  have hn : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hn' : (N:ℝ) ≤ D * Real.log T := by
    unfold D N
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 / (α * a) * Real.log T by positivity)]
  obtain ⟨m, hm, hend⟩ := full_block_range (h₀.trans_le hH) T
  have hm' : blockRange H₀ T m := fun i hi => hH.trans (hm i hi)
  have hs := he T ht' m hm' D hd N hn hn' α (coarseIndices α T)
  refine (crowd_cover hα ht' hn ha hN _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.range N)
    (fun l hl => ht m hm hend _ (mesh_phase_mem hl))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  rw [add_comm]
  refine add_le_add ((mul_le_mul_of_nonneg_left hs hC).trans_eq (by ring)) ?_
  refine (mul_le_mul_of_nonneg_right hn' (by positivity :
    0 ≤ G * T * Real.log T / Real.exp (thinMark c T))).trans_eq ?_
  ring

theorem mesh_exception_factor {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Tendsto (fun T => Real.log T / Real.exp (thinMark c T)) atTop (𝓝 0) := by
  have hlt := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hd : 0 < 1 - c := by linarith
  have hh := Real.tendsto_exp_atBot.comp
    (hlt.const_mul_atTop_of_neg (show -(c / (1 - c)) < 0 by exact neg_neg_of_pos (by positivity)))
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  change Real.exp (-(c / (1 - c)) * Real.log (Real.log T)) = _
  rw [show -(c / (1 - c)) * Real.log (Real.log T) = Real.log (Real.log T) - thinMark c T by
        unfold thinMark; field_simp; ring,
      Real.exp_sub, Real.exp_log (Real.log_pos ht)]

theorem crowd_sparse_of_comparison {α c κ K : ℝ} (hα : 0 < α)
    (hc : 0 < c) (hc' : c < 1)
    (hk : 1 ≤ κ) (hK : 0 ≤ K) (hκ : 1 ≤ 2 * α * κ)
    (hp : ShiftedComparison α c κ K) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun T =>
      crowdedCount T (radiusCut 1 1 c T 0) a / (T * Real.log T)) atTop (𝓝 0) := by
  obtain ⟨a, ha, ha', hw, hcost⟩ := comparison_width hα hk K
  obtain ⟨U, V, _, _, hu⟩ := crowd_bound_of_comparison hα hk hK hκ ha ha' hw hcost hp
  refine ⟨a, ha, ?_⟩
  have hf : Tendsto (fun T => U / Real.log T + V * (Real.log T / Real.exp (thinMark c T)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := U)).div_atTop Real.tendsto_log_atTop).add
      ((mesh_exception_factor hc hc').const_mul V)
  refine squeeze_zero' ?_ ?_ hf
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
    have ht0 := zero_lt_one.trans ht
    have hL := Real.log_pos ht
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    split <;> norm_num
  filter_upwards [hu, eventually_gt_atTop (1:ℝ)] with T h ht
  have ht0 := zero_lt_one.trans ht
  have hL := Real.log_pos ht
  apply (div_le_iff₀ (by positivity : 0 < T * Real.log T)).mpr
  exact h.trans_eq (by field_simp)

#print axioms crowd_sparse_of_comparison

end RiemannResearch.Analysis.FZInterval
