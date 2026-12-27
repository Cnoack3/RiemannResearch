import RiemannResearch.Analysis.WeilArithmeticRank
import RiemannResearch.Analysis.VerticalWindowRuns
import RiemannResearch.Analysis.ActualZeroCountAsymptotics

/-!
# A simultaneous lower bound for the local ranks

Uses Alpöge–Furman, arXiv:2608.13637, Theorem D in its cumulative distinct
form, as formalized in Zeta23.ThmD. The dimension and characteristic are
both allowed to vary. Cubing retains strictly more than half the rational
rank. The simplicity criterion requires an exponent growing with dimension.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.WeilTensor
open ActualZeroOrdinate VerticalWindows
open RiemannResearch.RH.Pareto.GramTransport

/-- Each missing rank costs at least p-1 excess occurrences. -/
theorem local_rank_cost (T : ℝ) (p : ℕ) [Fact p.Prime] :
    p * (integralDiagonal T ℚ).rank ≤
      Ncount 0 T + (p - 1) * (integralDiagonal T (ZMod p)).rank := by
  classical
  rw [rational_rank, local_rank,
    Fintype.card_subtype (fun i : Roots T => ¬ p ∣ orderAt i)]
  have hn : Ncount 0 T = ∑ i : Roots T, orderAt i := by
    rw [count_eq_sum]
    exact (Finset.sum_attach (cutoff T) zeroMult).symm
  have hd : p * Fintype.card (Roots T) = ∑ _i : Roots T, p := by
    simp [mul_comm]
  have hr :
      (Finset.univ.filter (fun i : Roots T => ¬ p ∣ orderAt i)).card =
        ∑ i : Roots T, if ¬ p ∣ orderAt i then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hn, hd, hr, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hm := orderAt_pos i
  split
  · rw [mul_one]
    omega
  · rename_i h
    rw [mul_zero, add_zero]
    exact Nat.le_of_dvd hm (not_not.mp h)

theorem simultaneous_four_fifths :
    ∀ᶠ T : ℝ in atTop, ∀ (p : ℕ) [Fact p.Prime],
      4 * (integralDiagonal T ℚ).rank < 5 * (integralDiagonal T (ZMod p)).rank := by
  have hg : (5:ℝ)/6 < ThmD.GD 1 := by
    rw [ThmD.GD_eq]
    norm_num
    linarith [HD_gt_two_thirds]
  obtain ⟨T₀,h⟩ := ThmD.thmD₀_dist_mult_cumulative
    ((ThmD.GD 1 - 5/6)/2) (by linarith)
  filter_upwards [eventually_ge_atTop T₀, eventually_count_pos] with T ht hpos
  have hc : (integralDiagonal T ℚ).rank = Ndist 0 T := by
    rw [rational_rank, show Fintype.card (Roots T) = (cutoff T).card from Fintype.card_coe _]
    exact (Set.ncard_eq_toFinset_card _ (zerosIn_finite 0 T)).symm
  have hd : 5 * Ncount 0 T < 6 * (integralDiagonal T ℚ).rank := by
    rw [hc]
    have hp : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hpos
    have hu := mul_lt_mul_of_pos_right
      (show (5:ℝ)/6 < ThmD.GD 1 - (ThmD.GD 1 - 5/6)/2 by linarith) hp
    have hr : 5 * (Ncount 0 T : ℝ) < 6 * (Ndist 0 T : ℝ) := by linarith [h T ht]
    exact_mod_cast hr
  intro p hp
  have hb := local_rank_cost T p
  have h2 := hp.out.two_le
  by_contra! hf
  have ha := Nat.mul_le_mul_left (p - 1) hf
  have he : p = (p - 1) + 1 := by omega
  have hm := Nat.mul_le_mul_right (integralDiagonal T ℚ).rank
    (show 1 ≤ p - 1 by omega)
  conv_lhs at hb => lhs; rw [he]
  generalize p - 1 = q at hb ha hm
  linarith only [hd, hb, ha, hm]

theorem tensor_cube_majority :
    ∀ᶠ T : ℝ in atTop, ∀ (p : ℕ) [Fact p.Prime],
      (tensorPower T ℚ 3).rank < 2 * (tensorPower T (ZMod p) 3).rank := by
  filter_upwards [simultaneous_four_fifths] with T h
  intro p hp
  rw [tensorPower_rank, tensorPower_rank]
  have hc := Nat.pow_le_pow_left (h p).le 3
  have hpos : 0 < (integralDiagonal T (ZMod p)).rank := by
    have := h p
    omega
  have hv := pow_pos hpos 3
  rw [mul_pow, mul_pow] at hc
  omega

end RiemannResearch.Analysis.WeilTensor
