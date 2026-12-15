import RiemannResearch.Analysis.FZInterlacedSamples
import RiemannResearch.Analysis.ConreyBaluyotSquareRootEnergy
import RiemannResearch.Analysis.ConreyBaluyotMovingEnergy
import Mathlib.Tactic

/-!
# Simultaneous average over a logarithmic number of translated lattices

All shifted levels here are the actual levels used by ShiftedComparison.
Only the excess B² - 1 is summed. The starting height is independent
of the mesh resolution constant D.
-/
noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

open ConreyBaluyot

theorem scaled_grid_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      Real.log T * gridEnergy T (logStrike T) 2 ≤ C * T := by
  let D := 2 * (128 * Real.pi * 64000) + 2704
  refine ⟨D, by unfold D; positivity, ?_⟩
  filter_upwards [squareRoot_energy (B := 2) (by norm_num), eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (2:ℝ))] with T he ht hl hll
  change 2 ≤ Real.log (Real.log T) at hll
  have hk : Real.log (Real.log T) ≤ (logStrike T : ℝ) := Nat.le_ceil _
  have hk0 : 2 ≤ logStrike T := by exact_mod_cast hll.trans hk
  have hk1 : (logStrike T : ℝ) ≤ 2 * Real.log (Real.log T) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ Real.log (Real.log T) by linarith)
    unfold logStrike
    linarith
  have hb : gridEnergy T (logStrike T) 2 ≤ D * T * Real.exp (-(logStrike T : ℝ)) :=
    he _ hk0 hk1
  have hL := Real.log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hsave : Real.log T * Real.exp (-(logStrike T : ℝ)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (Real.exp_log hL).symm.le.trans (Real.exp_le_exp.mpr hk)
  refine (mul_le_mul_of_nonneg_left hb hL.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by unfold D; positivity) hsave

def blockReserve (i : ℕ) := 2 * (i:ℝ)^2 + 8 * (i:ℝ) + 12

theorem block_reserve_step (T : ℝ) (i : ℕ) :
    ((i:ℝ) + 1)^2 * blockTop T i =
      blockReserve i * blockTop T i - blockReserve (i + 1) * blockTop T (i + 1) := by
  unfold blockReserve blockTop
  push_cast
  rw [pow_succ]
  ring

theorem weighted_block_sum {T : ℝ} (ht : 0 < T) (m : ℕ) :
    ∑ i ∈ Finset.range m, ((i:ℝ) + 1)^2 * blockTop T i ≤ 12 * T := by
  have h : ∑ i ∈ Finset.range m, ((i:ℝ) + 1)^2 * blockTop T i =
      12 * T - blockReserve m * blockTop T m := by
    induction m with
    | zero => norm_num [blockReserve, blockTop]
    | succ m ih => rw [Finset.sum_range_succ, ih, block_reserve_step]; ring
  rw [h]
  exact sub_le_self _ (by unfold blockReserve blockTop; positivity)

theorem block_log_le {T : ℝ} (ht : 1 < T) {i : ℕ} (hi : 1 ≤ Real.log (blockTop T i)) :
    Real.log T ≤ ((i:ℝ) + 1) * Real.log (blockTop T i) := by
  have ht0 := zero_lt_one.trans ht
  have he : Real.log (blockTop T i) = Real.log T - (i:ℝ) * Real.log 2 := by
    rw [blockTop, Real.log_div ht0.ne' (by positivity), Real.log_pow]
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans hi) (Nat.cast_nonneg (α := ℝ) i)]

theorem meshStack_sum :
    ∃ H C : ℝ, 1 < H ∧ 0 < C ∧ ∀ T : ℝ, 1 < T → ∀ m : ℕ, blockRange H T m →
      ∀ D : ℝ, 1 ≤ D → ∀ N : ℕ, 0 < N → (N:ℝ) ≤ D * Real.log T →
      ∀ α : ℝ, ∀ J : Finset ℤ,
      ∑ l ∈ Finset.range N, ∑ j ∈ J, shiftedStack α T (phaseMesh N l) m j ≤ C * D^2 * T := by
  obtain ⟨C, hC, hc⟩ := scaled_grid_energy
  obtain ⟨H, h⟩ := eventually_atTop.mp (hc.and ((eventually_gt_atTop (1:ℝ)).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)))))
  refine ⟨H, 12 * 32 * C, (h H le_rfl).2.1, by positivity, ?_⟩
  intro T ht m hm D hd N hn hN α J
  have ht0 := zero_lt_one.trans ht
  have hd0 := zero_lt_one.trans_le hd
  unfold shiftedStack
  have hswap (l : ℕ) : ∑ j ∈ J, ∑ i ∈ Finset.range m,
      shiftEnergy α (blockTop T i) (phaseMesh N l) (logStrike (blockTop T i)) j =
      ∑ i ∈ Finset.range m, ∑ j ∈ J,
      shiftEnergy α (blockTop T i) (phaseMesh N l) (logStrike (blockTop T i)) j :=
    Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ i ∈ Finset.range m, (32 * C * D^2) *
    (((i:ℝ) + 1)^2 * blockTop T i)) ?_ ?_
  · refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨he, hs, hl⟩ := h _ (hm i hi)
    have hd' : 1 ≤ D * ((i:ℝ) + 1) := one_le_mul_of_one_le_of_one_le hd (by simp)
    have hn' : (N:ℝ) ≤ D * ((i:ℝ) + 1) * Real.log (blockTop T i) := by
      rw [mul_assoc]
      exact hN.trans (mul_le_mul_of_nonneg_left (block_log_le ht hl) hd0.le)
    refine (mesh_energy_bound hs hn hd' hn' α _ J).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ (D * ((i:ℝ) + 1))^2 * 32)).trans_eq (by ring)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (weighted_block_sum ht0 m)
    (by positivity : 0 ≤ 32 * C * D^2)).trans_eq (by ring)

#print axioms meshStack_sum

end RiemannResearch.Analysis.FZInterval
