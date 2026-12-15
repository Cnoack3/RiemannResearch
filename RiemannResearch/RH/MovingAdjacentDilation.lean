import RiemannResearch.RH.MixedPrimeCorrelationSeries
import RiemannResearch.RH.MixedConductorStrictDescent
import RiemannResearch.RH.MixedConductorCaptureGains
import RiemannResearch.RH.PrimePowerRamanujanLimits
import RiemannResearch.RH.NearbyDilationGram
import RiemannResearch.Analysis.ExhaustiveProjectionWalk
import RiemannResearch.RH.CenteredMeanSquarefreeConverse
import RiemannResearch.RH.RamanujanPacketDilation
import RiemannResearch.RH.ParetoPacketGreenGram
import Mathlib.Tactic.Abel

/-!
# Signed moving fits and squared adjacent-dilation gains

Source: user-provided argument on moving projection layers, December 15, 2026.
All prefixes use the initial block length for normalization. The gain
denominator uses the packet jumps at dilation parameter m + 1.
-/

noncomputable section
open Filter
open scoped Topology BigOperators

namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake
open CoefficientStabilization CaptureGains

/-- The square root of the energy still capturable in the mixed closure. -/
def mixedFitTail (K : ℕ) : ℝ :=
  ‖mixedClosure.starProjection (ramanujanPacketHilbert 2) -
    (mixedSpace (Finset.Icc 2 K)).starProjection (ramanujanPacketHilbert 2)‖

theorem mixedFitTail_tendsto : Tendsto mixedFitTail atTop (𝓝 0) := by
  have hmono : Monotone (fun n : ℕ => mixedSpace (Finset.Icc 2 n)) :=
    fun _ _ h => mixedSpace_mono (Finset.Icc_subset_Icc le_rfl h)
  have h := Submodule.starProjection_tendsto_closure_iSup
    (fun n : ℕ => mixedSpace (Finset.Icc 2 n)) hmono (ramanujanPacketHilbert 2)
  unfold mixedFitTail
  simpa only [mixedClosure, sub_self, norm_zero] using
    ((tendsto_const_nhds (x := mixedClosure.starProjection (ramanujanPacketHilbert 2))).sub h).norm

/-- Exact decrement, also for repeated cutoffs. -/
theorem mixedFitTail_step {K L : ℕ} (h : K ≤ L) :
    mixedFitTail K ^ 2 = mixedFitTail L ^ 2 + gain K L := by
  have a := screenedPacket_norm_sq_decomposition K 2
  have b := screenedPacket_norm_sq_decomposition L 2
  have c := RiemannResearch.Analysis.ExhaustiveWalk.nested_projection_energy
    (mixedSpace (Finset.Icc 2 K)) (mixedSpace (Finset.Icc 2 L))
    (mixedSpace_mono (Finset.Icc_subset_Icc le_rfl h)) (ramanujanPacketHilbert 2)
  unfold mixedFitTail gain
  unfold screenedPacket at a b
  linarith only [a,b,c]

theorem mixedFitTail_antitone : Antitone mixedFitTail := by
  intro K L h
  apply (sq_le_sq₀ (show 0 ≤ mixedFitTail L from norm_nonneg _)
    (show 0 ≤ mixedFitTail K from norm_nonneg _)).mp
  rw [mixedFitTail_step h]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The endpoint only sees the unfitted tail, even when the limiting
centered residual is nonzero. -/
theorem moving_endpoint_le (K q m : ℕ) (hq : 1 < q) (hmix : ¬ IsPrimePow q) :
    |Real.log 2 * fixedFitDilationPair K q m| ≤
      Real.sqrt (m + 1) * ‖ramanujanPacketHilbert q‖ * mixedFitTail K := by
  let x := hilbertDilation (m + 1) (Nat.succ_pos m) (ramanujanPacketHilbert q)
  have hx : x ∈ mixedClosure := mixedSpace_window_le_closure _
    (dilated_mixed_packet_mem_window (m + 1) q (Nat.succ_pos m) hq hmix)
  have ho := (mixedClosure.mem_orthogonal _).mp
    (mixedClosure.sub_starProjection_mem_orthogonal (ramanujanPacketHilbert 2)) x hx
  rw [inner_sub_right, sub_eq_zero] at ho
  have he : Real.log 2 * fixedFitDilationPair K q m =
      inner ℝ x (mixedClosure.starProjection (ramanujanPacketHilbert 2) -
        (mixedSpace (Finset.Icc 2 K)).starProjection (ramanujanPacketHilbert 2)) := by
    unfold fixedFitDilationPair fixedTwoTrial screenedPacket
    rw [real_inner_smul_right, inner_sub_right, inner_sub_right, ← ho]
    exact mul_inv_cancel_left₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' _
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans ?_
  simp only [x, hilbertDilation_norm, Nat.cast_add, Nat.cast_one, mixedFitTail, le_refl]

/-- Exact arithmetic-series factor for a partial block. -/
theorem moving_dilation_weight (M N : ℕ) :
    (∑ j ∈ Finset.range N, ((M + j + 2 : ℕ) : ℝ)) =
      (N : ℝ) * (2 * M + N + 3) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem moving_correction_bound (B : ℕ → ℕ) (hB : Monotone B) (q M N : ℕ) :
    |∑ j ∈ Finset.range N,
      inner ℝ (hilbertDilation (M + j + 2) (by omega) (ramanujanPacketHilbert q))
        (movingProjectionLayer B M j)| ≤
      Real.sqrt ((N : ℝ) * (2 * M + N + 3) / 2) *
        ‖ramanujanPacketHilbert q‖ * mixedFitTail (B M) := by
  have h := moving_projection_correction_sq_le_tail B hB q M N
  rw [moving_dilation_weight] at h
  have ht : 0 ≤ mixedFitTail (B M) := norm_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_comm _ (‖_‖ ^ 2)]
  exact h

/-- Uniform in every prefix of the block. -/
theorem moving_adjacent_prefix_bound (B : ℕ → ℕ) (hB : Monotone B)
    (q M N : ℕ) (hq : 1 < q) (hmix : ¬ IsPrimePow q) (hN : N ≤ M) :
    |∑ j ∈ Finset.range N, adjacentDilationNumerator (B (M + j)) q (M + j)| ≤
      (2 * Real.sqrt (2 * M + 1) + Real.sqrt ((M : ℝ) * (3 * M + 3) / 2)) *
        ‖ramanujanPacketHilbert q‖ * mixedFitTail (B M) := by
  have hNr : (N : ℝ) ≤ M := by exact_mod_cast hN
  have ht : 0 ≤ mixedFitTail (B M) := norm_nonneg _
  rw [moving_adjacent_numerator_identity B q M N hq hmix, mul_sub]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (moving_endpoint_le _ _ _ hq hmix)
    (moving_endpoint_le _ _ _ hq hmix)) (moving_correction_bound B hB q M N)).trans ?_
  rw [add_mul, add_mul, two_mul (Real.sqrt _), add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · apply mul_le_mul _ (mixedFitTail_antitone (hB (Nat.le_add_right M N))) (norm_nonneg _)
      (by positivity)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  · gcongr
    linarith
  · gcongr
    linarith

/-- Abel summation retaining the last prefix. -/
theorem signed_prefix_abel (a w : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, a j * w j) =
      (∑ j ∈ Finset.range N, a j) * w N +
      ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range (k + 1), a j) * (w k - w (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := a),
      Finset.sum_range_succ, Finset.sum_range_succ (f := a)]
    ring

theorem signed_prefix_weight_bound (a w : ℕ → ℝ) (N : ℕ) (R : ℝ)
    (ha : ∀ k ≤ N, |∑ j ∈ Finset.range k, a j| ≤ R)
    (hw : Antitone w) (h0 : 0 ≤ w N) :
    |∑ j ∈ Finset.range N, a j * w j| ≤ R * w 0 := by
  rw [signed_prefix_abel]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h0]
  calc
    _ ≤ R * w N + ∑ k ∈ Finset.range N, R * (w k - w (k + 1)) := by
      refine add_le_add (mul_le_mul_of_nonneg_right (ha N le_rfl) h0)
        ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      apply Finset.sum_le_sum
      intro k hk
      have hd := sub_nonneg.mpr (hw (Nat.le_succ k))
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (ha _ (Finset.mem_range.mp hk)) hd
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      ring

private theorem moving_factor_le {M : ℕ} (hM : 0 < M) :
    2 * Real.sqrt (2 * M + 1) + Real.sqrt ((M : ℝ) * (3 * M + 3) / 2) ≤ 6 * M := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : Real.sqrt (2 * M + 1) ≤ 2 * M := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have h2 : Real.sqrt ((M : ℝ) * (3 * M + 3) / 2) ≤ 2 * M := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  linarith

/-- A triangular family of decreasing weights with initial mass at most
one over the block length. No regularity in the block index is required. -/
theorem moving_adjacent_weighted_tendsto (B : ℕ → ℕ) (hB : Monotone B)
    (hco : Tendsto B atTop atTop) (q : ℕ) (hq : 1 < q) (hmix : ¬ IsPrimePow q)
    (N : ℕ → ℕ) (hN : ∀ M, N M ≤ M)
    (w : ℕ → ℕ → ℝ) (hw : ∀ M, Antitone (w M))
    (hn : ∀ M, 0 ≤ w M (N M)) (h0 : ∀ M : ℕ, (M : ℝ) * w M 0 ≤ 1) :
    Tendsto (fun M => ∑ j ∈ Finset.range (N M),
      adjacentDilationNumerator (B (M + j)) q (M + j) * w M j) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hl : Tendsto (fun M => 6 * ‖ramanujanPacketHilbert q‖ * mixedFitTail (B M))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((mixedFitTail_tendsto.comp hco).const_mul (6 * ‖ramanujanPacketHilbert q‖))
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hl
  filter_upwards [eventually_gt_atTop 0] with M hM
  refine (signed_prefix_weight_bound _ (w M) (N M)
    (6 * M * ‖ramanujanPacketHilbert q‖ * mixedFitTail (B M)) ?_ (hw M) (hn M)).trans ?_
  · intro k hk
    refine (moving_adjacent_prefix_bound B hB q M k hq hmix (hk.trans (hN M))).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (moving_factor_le hM) (norm_nonneg _)) (norm_nonneg _)
  · have ht : 0 ≤ mixedFitTail (B M) := norm_nonneg _
    calc
      _ = 6 * ‖ramanujanPacketHilbert q‖ * mixedFitTail (B M) * ((M : ℝ) * w M 0) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (h0 M)

theorem moving_adjacent_mean_tendsto (B : ℕ → ℕ) (hB : Monotone B)
    (hco : Tendsto B atTop atTop) (q : ℕ) (hq : 1 < q) (hmix : ¬ IsPrimePow q)
    (N : ℕ → ℕ) (hN : ∀ M, N M ≤ M) :
    Tendsto (fun M => (∑ j ∈ Finset.range (N M),
      adjacentDilationNumerator (B (M + j)) q (M + j)) / M) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, Finset.sum_mul] using
    moving_adjacent_weighted_tendsto B hB hco q hq hmix N hN (fun M _ => (M : ℝ)⁻¹)
      (fun _ _ _ _ => le_rfl) (fun M => by positivity) (fun M => by
        by_cases h : (M : ℝ) = 0
        · simp [h]
        · rw [mul_inv_cancel₀ h])

theorem moving_adjacent_harmonic_tendsto (B : ℕ → ℕ) (hB : Monotone B)
    (hco : Tendsto B atTop atTop) (q : ℕ) (hq : 1 < q) (hmix : ¬ IsPrimePow q)
    (N : ℕ → ℕ) (hN : ∀ M, N M ≤ M) :
    Tendsto (fun M => ∑ j ∈ Finset.range (N M),
      adjacentDilationNumerator (B (M + j)) q (M + j) / ((M : ℝ) + j + 1)) atTop (𝓝 0) := by
  simp only [div_eq_mul_inv]
  apply moving_adjacent_weighted_tendsto B hB hco q hq hmix N hN
    (fun M j => ((M : ℝ) + j + 1)⁻¹)
  · intro M i j hij
    dsimp
    gcongr
  · intro M
    positivity
  · intro M
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by simp)

/-- The actual Gram majorant, with the shift used by the numerator. -/
def adjacentGainDenom (q : ℕ) (C : ℝ) (m : ℕ) : ℝ :=
  nearbyDilationHarmonicMain (ramanujanPacket q) (ramanujanPacket q) (m + 1) + 15*C*C

theorem adjacentGainDenom_mono (q : ℕ) (C : ℝ) : Monotone (adjacentGainDenom q C) := by
  intro a b hab
  unfold adjacentGainDenom nearbyDilationHarmonicMain
  refine add_le_add ?_ le_rfl
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
  intro k _ _
  exact div_nonneg (mul_self_nonneg _) (by positivity)

theorem adjacentGainDenom_pos (q : ℕ) {C : ℝ} (hC : 0 < C) (m : ℕ) :
    0 < adjacentGainDenom q C m := by
  apply add_pos_of_nonneg_of_pos _ (by positivity : 0 < 15*C*C)
  exact Finset.sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) (by positivity)

/-- Normalization for signed sums with the genuine denominator. -/
theorem moving_adjacent_gain_weight_tendsto (B : ℕ → ℕ) (hB : Monotone B)
    (hco : Tendsto B atTop atTop) (q : ℕ) (hq : 1 < q) (hmix : ¬ IsPrimePow q)
    {C : ℝ} (hC : 0 < C) (N : ℕ → ℕ) (hN : ∀ M, N M ≤ M) :
    Tendsto (fun M => adjacentGainDenom q C M / M *
      ∑ j ∈ Finset.range (N M),
        adjacentDilationNumerator (B (M + j)) q (M + j) / adjacentGainDenom q C (M + j))
      atTop (𝓝 0) := by
  let H := adjacentGainDenom q C
  have hp : ∀ m, 0 < H m := adjacentGainDenom_pos q hC
  have hl := moving_adjacent_weighted_tendsto B hB hco q hq hmix N hN
    (fun M j => H M / M / H (M + j)) (by
      intro M i j hij
      exact div_le_div_of_nonneg_left (div_nonneg (hp M).le (Nat.cast_nonneg _))
        (hp _) (adjacentGainDenom_mono q C (Nat.add_le_add_left hij M)))
    (fun M => div_nonneg (div_nonneg (hp M).le (Nat.cast_nonneg _)) (hp _).le)
    (fun M => by
      by_cases h : (M : ℝ) = 0
      · simp [h]
      · rw [Nat.add_zero]
        have hpos := hp M
        field_simp
        exact le_rfl)
  apply hl.congr'
  filter_upwards [] with M
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp [H]
  ring

/-- Covered consecutive tests can charge the actual gain only once. -/
theorem adjacent_score_le_gain (q K L m : ℕ) (hq : 1 < q) (hmix : ¬ IsPrimePow q)
    {C : ℝ} (hC : 0 < C) (hb : ∀ k, |ramanujanPacket q k| ≤ C)
    (hKL : K ≤ L) (hcov : q * (m + 2) ≤ L) :
    adjacentDilationNumerator K q m ^ 2 / adjacentGainDenom q C m ≤ gain K L := by
  apply (div_le_iff₀ (adjacentGainDenom_pos q hC m)).mpr
  let U := max K (q * (m + 2))
  have hKU : K ≤ U := le_max_left _ _
  have hUL : U ≤ L := max_le hKL hcov
  have hg : gain K U ≤ gain K L := by
    have hn : 0 ≤ gain U L := sq_nonneg _
    linarith only [deficit_step hKU, deficit_step hUL, deficit_step hKL, hn]
  exact (adjacent_dilation_block_gain K (m + 1) q (by omega) hq hmix C hb).trans
    (mul_le_mul_of_nonneg_right hg (adjacentGainDenom_pos q hC m).le)

theorem adjacent_score_block_le (B : ℕ → ℕ) (hB : Monotone B) (q : ℕ)
    (hq : 1 < q) (hmix : ¬ IsPrimePow q) {C : ℝ} (hC : 0 < C)
    (hb : ∀ k, |ramanujanPacket q k| ≤ C) (hcov : ∀ m, q * (m + 2) ≤ B (m + 1))
    (M N : ℕ) :
    (∑ j ∈ Finset.range N, adjacentDilationNumerator (B (M + j)) q (M + j) ^ 2 /
      adjacentGainDenom q C (M + j)) ≤
      mixedFitTail (B M) ^ 2 - mixedFitTail (B (M + N)) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.add_succ]
    have hl := hB (Nat.le_succ (M + N))
    linarith only [ih, mixedFitTail_step hl,
      adjacent_score_le_gain q _ _ (M + N) hq hmix hC hb hl (hcov _)]

theorem adjacent_scores_summable (B : ℕ → ℕ) (hB : Monotone B) (q : ℕ)
    (hq : 1 < q) (hmix : ¬ IsPrimePow q) {C : ℝ} (hC : 0 < C)
    (hb : ∀ k, |ramanujanPacket q k| ≤ C) (hcov : ∀ m, q * (m + 2) ≤ B (m + 1)) :
    Summable (fun m => adjacentDilationNumerator (B m) q m ^ 2 / adjacentGainDenom q C m) := by
  apply summable_of_sum_range_le
    (fun m => div_nonneg (sq_nonneg _) (adjacentGainDenom_pos q hC m).le)
    (c := mixedFitTail (B 0) ^ 2)
  intro N
  simpa only [Nat.zero_add] using
    (adjacent_score_block_le B hB q hq hmix hC hb hcov 0 N).trans
      (sub_le_self _ (sq_nonneg _))

/-- Only the relative series is proposed to diverge. No divergence
hypothesis is needed in the absolute summability theorem above. -/
theorem riemannHypothesis_of_adjacent_relative_scores (B : ℕ → ℕ) (hB : Monotone B)
    (q : ℕ) (hq : 1 < q) (hmix : ¬ IsPrimePow q) {C : ℝ} (hC : 0 < C)
    (hb : ∀ k, |ramanujanPacket q k| ≤ C) (hcov : ∀ m, q * (m + 2) ≤ B (m + 1))
    (hs : ¬ Summable (fun m => adjacentDilationNumerator (B m) q m ^ 2 /
      adjacentGainDenom q C m / deficit (B m))) : RiemannHypothesis := by
  apply riemannHypothesis_of_boundary_eq_zero
  by_contra hn
  have hp : 0 < ‖boundary‖ ^ 2 * Real.log 2 ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (by positivity)
  apply hs
  refine Summable.of_nonneg_of_le
    (fun m => div_nonneg (div_nonneg (sq_nonneg _) (adjacentGainDenom_pos q hC m).le)
      (deficit_pos _).le) ?_
    ((adjacent_scores_summable B hB q hq hmix hC hb hcov).div_const
      (‖boundary‖ ^ 2 * Real.log 2 ^ 2))
  intro m
  exact div_le_div_of_nonneg_left (div_nonneg (sq_nonneg _) (adjacentGainDenom_pos q hC m).le)
    hp (boundary_energy_lt_deficit _).le

/-- The harmonic majorant is a sum of squared Ramanujan sums. -/
theorem adjacentGainDenom_eq (q : ℕ) (hq : 1 < q) (C : ℝ) (m : ℕ) :
    adjacentGainDenom q C m =
      (∑ j ∈ Finset.range (m + 1), ramanujanSum q (j + 1) ^ 2 / ((j : ℝ) + 1)) +
        15 * C * C := by
  unfold adjacentGainDenom nearbyDilationHarmonicMain
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h := ramanujanPacket_increment q (j + 1) hq (Nat.succ_pos _)
  simp only [Nat.add_sub_cancel] at h
  rw [h, neg_mul_neg, sq]

/-- On covered blocks even arbitrary signed weights are controlled by
the actual energy lost on this block and their weighted squared norm. -/
theorem adjacent_weighted_sq_le (B : ℕ → ℕ) (hB : Monotone B) (q : ℕ)
    (hq : 1 < q) (hmix : ¬ IsPrimePow q) {C : ℝ} (hC : 0 < C)
    (hb : ∀ k, |ramanujanPacket q k| ≤ C) (hcov : ∀ m, q * (m + 2) ≤ B (m + 1))
    (M N : ℕ) (w : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, adjacentDilationNumerator (B (M + j)) q (M + j) * w j)^2 ≤
      (mixedFitTail (B M) ^ 2 - mixedFitTail (B (M + N)) ^ 2) *
      ∑ j ∈ Finset.range N, w j ^ 2 * adjacentGainDenom q C (M + j) := by
  let A (j : ℕ) := adjacentDilationNumerator (B (M + j)) q (M + j)
  let H (j : ℕ) := adjacentGainDenom q C (M + j)
  have hp (j : ℕ) : 0 < H j := adjacentGainDenom_pos q hC _
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun j => A j / Real.sqrt (H j)) (fun j => w j * Real.sqrt (H j))
  have he (j : ℕ) : A j / Real.sqrt (H j) * (w j * Real.sqrt (H j)) = A j * w j := by
    have hne := (Real.sqrt_pos.mpr (hp j)).ne'
    field_simp
  have hs (j : ℕ) : Real.sqrt (H j) ^ 2 = H j := Real.sq_sqrt (hp j).le
  simp only [he, div_pow, mul_pow, hs] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (adjacent_score_block_le B hB q hq hmix hC hb hcov M N)
    (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hp j).le))

/-- The one new generator at a mixed step. Nonmixed steps contribute zero. -/
def nextMixedPacket (K : ℕ) : ThresholdHilbert :=
  if 1 < K + 1 ∧ ¬ IsPrimePow (K + 1) then ramanujanPacketHilbert (K + 1) else 0

private theorem nextMixedPacket_mem (K : ℕ) :
    nextMixedPacket K ∈ mixedSpace (Finset.Icc 2 (K + 1)) := by
  unfold nextMixedPacket
  split
  · rename_i h
    exact Submodule.subset_span ⟨⟨K + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h.1, le_rfl⟩, h.2⟩⟩, rfl⟩
  · exact Submodule.zero_mem _

private theorem mixedSpace_step_le (K : ℕ) :
    mixedSpace (Finset.Icc 2 (K + 1)) ≤
      mixedSpace (Finset.Icc 2 K) ⊔ Submodule.span ℝ {nextMixedPacket K} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨q, rfl⟩
  obtain ⟨hi, hm⟩ := Finset.mem_filter.mp q.property
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  rcases hhi.eq_or_lt with h | h
  · apply Submodule.mem_sup_right
    apply Submodule.subset_span
    change ramanujanPacketHilbert q.val = nextMixedPacket K
    have hnew : 1 < K + 1 ∧ ¬ IsPrimePow (K + 1) := by
      rw [h] at hlo hm
      exact ⟨hlo, hm⟩
    rw [h, nextMixedPacket, if_pos hnew]
  · apply Submodule.mem_sup_left
    exact Submodule.subset_span ⟨⟨q.val, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hlo, Nat.le_of_lt_succ h⟩, hm⟩⟩, rfl⟩

/-- Projection of the single newly available conductor off the old fit. -/
def mixedInnovation (K : ℕ) : ThresholdHilbert :=
  finiteScreening K (nextMixedPacket K)

/-- The residualized score attains the gain, with Lean's zero quotient
convention also covering an unchanged subspace. -/
theorem mixedInnovation_gain (K : ℕ) :
    (inner ℝ (mixedInnovation K) (finiteScreening K centeredParity))^2 /
      ‖mixedInnovation K‖^2 = gain K (K + 1) := by
  let S := mixedSpace (Finset.Icc 2 K)
  let T := mixedSpace (Finset.Icc 2 (K + 1))
  let x := centeredParity
  let z := mixedInnovation K
  have hst : S ≤ T := mixedSpace_mono (Finset.Icc_subset_Icc le_rfl (Nat.le_succ _))
  have hz : z ∈ T := T.sub_mem (nextMixedPacket_mem K)
    (hst (S.starProjection_apply_mem _))
  obtain ⟨v, hv, u, hu, hsum⟩ := Submodule.mem_sup.mp
    (mixedSpace_step_le K (T.starProjection_apply_mem x))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hp : S.starProjection (T.starProjection x) = S.starProjection x := by
    have ho : x - T.starProjection x ∈ Sᗮ := by
      apply (S.mem_orthogonal _).mpr
      intro w hw
      exact (T.mem_orthogonal _).mp (T.sub_starProjection_mem_orthogonal x) w (hst hw)
    have hh := (S.starProjection_apply_eq_zero_iff).mpr ho
    rw [map_sub, sub_eq_zero] at hh
    exact hh.symm
  have he : T.starProjection x - S.starProjection x = a • z := by
    rw [← hp, ← hsum, map_add, map_smul, (Submodule.starProjection_eq_self_iff.mpr hv)]
    change _ = a • (nextMixedPacket K - S.starProjection (nextMixedPacket K))
    rw [smul_sub]
    abel
  have hg : gain K (K + 1) = ‖a • z‖ ^ 2 := by
    rw [← he]
    simp only [x, S, T, project_centeredParity, gain]
  have hpair : inner ℝ z (finiteScreening K centeredParity) = a * ‖z‖^2 := by
    have hr : finiteScreening K centeredParity = x - T.starProjection x + a • z := by
      rw [← he]
      change x - S.starProjection x = _
      abel
    rw [hr, inner_add_right, (T.mem_orthogonal _).mp (T.sub_starProjection_mem_orthogonal x) z hz,
      zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq]
  change (inner ℝ z (finiteScreening K centeredParity))^2 / ‖z‖^2 = _
  rw [hpair, hg, norm_smul, mul_pow, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases h : ‖z‖ = 0
  · simp [h]
  · field_simp <;> ring

/-- An exact RH criterion using every mixed conductor in order. -/
theorem riemannHypothesis_iff_mixedInnovation :
    RiemannHypothesis ↔ ¬ Summable (fun K => correlationShare K (mixedInnovation K)) := by
  have he : (fun K => correlationShare K (mixedInnovation K)) = relativeGain := by
    funext K
    rw [correlationShare, mixedInnovation_gain, relativeGain]
  rw [he, ← fixed_capture_saturation_iff_relativeGain_not_summable,
    fixed_capture_tendsto_saturation_iff_naturalApproximation]
  exact riemannHypothesis_iff_naturalApproximation

/-- At the last cutoff before q(m + 2), residualizing an adjacent contrast
leaves exactly the new mixed packet. All proper divisor terms were fitted. -/
theorem adjacent_residual_eq_innovation (K q m : ℕ) (hq : 1 < q)
    (hmix : ¬ IsPrimePow q) (hK : K + 1 = q * (m + 2)) :
    finiteScreening K
      (hilbertDilation (m + 2) (by omega) (ramanujanPacketHilbert q) -
        hilbertDilation (m + 1) (by omega) (ramanujanPacketHilbert q)) =
      mixedInnovation K := by
  let S := mixedSpace (Finset.Icc 2 K)
  have hkill (x : ThresholdHilbert) (hx : x ∈ S) : finiteScreening K x = 0 := by
    rw [finiteScreening_apply, Submodule.starProjection_eq_self_iff.mpr hx, sub_self]
  have hle : q * (m + 1) ≤ K := by rw [Nat.mul_succ q (m + 1)] at hK; omega
  have hold := mixedSpace_mono (Finset.Icc_subset_Icc le_rfl hle)
    (dilated_mixed_packet_mem_window (m + 1) q (by omega) hq hmix)
  have hm (d : ℕ) : ¬ IsPrimePow (q * d) :=
    fun hp => hmix (hp.dvd (dvd_mul_right q d) (by omega))
  have hn : nextMixedPacket K = ramanujanPacketHilbert (q * (m + 2)) := by
    rw [nextMixedPacket, hK, if_pos ⟨hq.trans_le (Nat.le_mul_of_pos_right _ (by omega)), hm _⟩]
  let F := (m + 2).divisors.filter (fun d => q.Coprime ((m + 2) / d))
  have hf : m + 2 ∈ F := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩, by rw [Nat.div_self (by omega)]; simp⟩
  have hr : (∑ d ∈ F.erase (m + 2), ramanujanPacketHilbert (q * d)) ∈ S := by
    apply Submodule.sum_mem
    intro d hd
    obtain ⟨hne, hd'⟩ := Finset.mem_erase.mp hd
    have hdv := (Finset.mem_filter.mp hd').1
    have hlo := hq.trans_le (Nat.le_mul_of_pos_right q (Nat.pos_of_mem_divisors hdv))
    have hdle : d ≤ m + 1 := by
      have := Nat.le_of_dvd (by omega : 0 < m + 2) (Nat.dvd_of_mem_divisors hdv)
      omega
    exact Submodule.subset_span ⟨⟨q * d, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hlo, (Nat.mul_le_mul_left q hdle).trans hle⟩, hm d⟩⟩, rfl⟩
  rw [map_sub, hkill _ hold, sub_zero, hilbertDilation_ramanujanPacket_divisors _ _ _ hq,
    ← Finset.add_sum_erase F (fun d => ramanujanPacketHilbert (q * d)) hf, map_add,
    hkill _ hr, add_zero, mixedInnovation, hn]

/-- The original signed numerator, squared and divided by the innovation
energy, recovers the whole one-step gain. -/
theorem adjacent_innovation_exact_gain (K q m : ℕ) (hq : 1 < q)
    (hmix : ¬ IsPrimePow q) (hK : K + 1 = q * (m + 2)) :
    adjacentDilationNumerator K q m ^ 2 / ‖mixedInnovation K‖ ^ 2 = gain K (K + 1) := by
  rw [← mixedInnovation_gain]
  have ho : finiteScreening K centeredParity ∈ (mixedSpace (Finset.Icc 2 K))ᗮ :=
    (mixedSpace (Finset.Icc 2 K)).sub_starProjection_mem_orthogonal centeredParity
  unfold adjacentDilationNumerator
  have hi (y : ThresholdHilbert) : inner ℝ (finiteScreening K y) (finiteScreening K centeredParity) =
      inner ℝ y (finiteScreening K centeredParity) := by
    rw [finiteScreening_apply K y, inner_sub_left, (Submodule.mem_orthogonal _ _).mp ho _
      (Submodule.starProjection_apply_mem _ _), sub_zero]
  rw [← adjacent_residual_eq_innovation K q m hq hmix hK, hi]

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.moving_adjacent_prefix_bound'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_adjacent_prefix_bound

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.moving_adjacent_mean_tendsto'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_adjacent_mean_tendsto

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.moving_adjacent_harmonic_tendsto'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_adjacent_harmonic_tendsto

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.moving_adjacent_gain_weight_tendsto'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moving_adjacent_gain_weight_tendsto

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.adjacent_scores_summable'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adjacent_scores_summable

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.riemannHypothesis_of_adjacent_relative_scores'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemannHypothesis_of_adjacent_relative_scores

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.adjacent_innovation_exact_gain'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adjacent_innovation_exact_gain

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.riemannHypothesis_iff_mixedInnovation'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemannHypothesis_iff_mixedInnovation

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.adjacentGainDenom_eq'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adjacentGainDenom_eq

/--
info: 'RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.adjacent_weighted_sq_le'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms adjacent_weighted_sq_le

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake
