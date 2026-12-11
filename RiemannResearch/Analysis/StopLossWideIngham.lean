import RiemannResearch.Analysis.StopLossBandMoments
import RiemannResearch.Analysis.SignedPrimeWideBandPairs
import RiemannResearch.Analysis.LogMarginAsymptotics

/-! # An unconditional moving-strip estimate for the exterior tie count

A unit-scale Cauchy row controls the number of coincident labels of one
excluded occurrence. Ingham's wider moving strip bounds the number of
such occurrences, with constants uniform in the nonnegative margin.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate MontgomeryLocalMass MontgomeryPoisson MontgomeryPositiveGap

/-- A deterministic deletion bound. Each marked label costs at most two
Cauchy rows because the statistic counts ordered pairs. -/
theorem omittedCollisions_le_two_rows (T : ℝ) (E : Set ℂ) {B : ℝ}
    (hr : ∀ i : Copies T, (∑ j : Copies T,
      cauchyWeight (copyOrdinate T i - copyOrdinate T j)) ≤ B) :
    (omittedCollisions T E : ℝ) ≤ 2 * ((omittedLabels T E).card : ℝ) * B := by
  classical
  let S := omittedLabels T E
  let f (i j : Copies T) : ℝ := if i ∈ S then
    cauchyWeight (copyOrdinate T i - copyOrdinate T j) else 0
  have hf (i j : Copies T) : 0 ≤ f i j := by
    dsimp only [f]
    split_ifs
    · unfold cauchyWeight
      positivity
    · exact le_rfl
  have hind (i j : Copies T) : (omittedPairIndicator E i.1.1 j.1.1 : ℝ) ≤ f i j + f j i := by
    unfold omittedPairIndicator
    split_ifs with h
    · have he : copyOrdinate T i = copyOrdinate T j := h.2.1
      rcases h.1 with hi | hj
      · have hm : i ∈ S := by simpa [S, omittedLabels] using hi
        have hone : f i j = 1 := by norm_num [f, hm, he, cauchyWeight]
        rw [Nat.cast_one, hone]
        linarith only [hf j i]
      · have hm : j ∈ S := by simpa [S, omittedLabels] using hj
        have hone : f j i = 1 := by norm_num [f, hm, he, cauchyWeight]
        rw [Nat.cast_one, hone]
        linarith only [hf i j]
    · simpa only [Nat.cast_zero] using add_nonneg (hf i j) (hf j i)
  have hrow : (∑ i : Copies T, ∑ j : Copies T, f i j) ≤ (S.card : ℝ) * B := by
    calc
      _ ≤ ∑ i : Copies T, if i ∈ S then B else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ S
        · simpa [f, hi] using hr i
        · simp [f, hi]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hswap : (∑ i : Copies T, ∑ j : Copies T, f j i) =
      ∑ i : Copies T, ∑ j : Copies T, f i j := Finset.sum_comm
  calc
    _ = ∑ i : Copies T, ∑ j : Copies T, (omittedPairIndicator E i.1.1 j.1.1 : ℝ) := by
      exact_mod_cast (sum_omittedPairIndicator T E).symm
    _ ≤ ∑ i : Copies T, ∑ j : Copies T, (f i j + f j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hind i j
    _ = (∑ i : Copies T, ∑ j : Copies T, f i j) + (∑ i : Copies T, ∑ j : Copies T, f i j) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hswap]
    _ ≤ _ := by change _ ≤ 2 * (S.card : ℝ) * B; linarith only [hrow]

/-- Without any added moment, detector or RH hypothesis, the exterior
collision ratio is O(exp(-g)) at the wide Ingham edge, uniformly in g. -/
theorem omittedCollisions_wideIngham_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ g : ℝ, 0 ≤ g →
      (omittedCollisions T (outsideStrip (inghamVoidBandEdge T g - 1/2)) : ℝ) /
        (Ncount 0 T : ℝ) ≤ K * Real.exp (-g) := by
  classical
  obtain ⟨B, hB, hrow⟩ := exists_actual_cauchy_row_bound
  obtain ⟨C, hC, hfar⟩ := wideInghamBand_exterior_bound
  refine ⟨64 * Real.pi * B * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_count_ge_log, hfar,
    eventually_count_pos] with T ht3 hn hF hN
  intro g hg
  have ht : 1 < T := by linarith only [ht3]
  have hT := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  have hlog : Real.log (T+3) ≤ 2 * Real.log T := by
    calc
      _ ≤ Real.log (T*T) := Real.log_le_log (by positivity) (by nlinarith only [ht3])
      _ = _ := by rw [Real.log_mul hT.ne' hT.ne']; ring
  let d := inghamVoidBandEdge T g - 1/2
  have hout : ((omittedLabels T (outsideStrip d)).card : ℝ) ≤ C*T*Real.exp (-g) := by
    have hh := hF g hg
    change ((Finset.univ \ centralStrip T (Real.log T*d)).card : ℝ) ≤ _ at hh
    rwa [horizontal_strip_outside_card ht d, outside_label_count] at hh
  have hn' : T * Real.log T ≤ (16 * Real.pi) * (Ncount 0 T : ℝ) := by
    have hz : 0 < 16 * Real.pi := by positivity
    have := (div_le_iff₀ hz).mp (show T * Real.log T / (16 * Real.pi) ≤ (Ncount 0 T : ℝ) from
      calc
        _ = (1 / (16 * Real.pi)) * T * Real.log T := by ring
        _ ≤ _ := hn)
    linarith only [this]
  have hdN : 0 < (Ncount 0 T : ℝ) := by exact_mod_cast hN
  have hdlog : 0 ≤ Real.log (T+3) := Real.log_nonneg (by linarith)
  apply (div_le_iff₀ hdN).mpr
  calc
    _ ≤ 2 * ((omittedLabels T (outsideStrip d)).card : ℝ) * (B * Real.log (T+3)) :=
      omittedCollisions_le_two_rows T _ (fun i => hrow T hT.le _)
    _ ≤ (2 * (C*T*Real.exp (-g))) * (B * (2 * Real.log T)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hout (by norm_num))
        (mul_le_mul_of_nonneg_left hlog hB.le) (mul_nonneg hB.le hdlog) (by positivity)
    _ = (4 * B * C * Real.exp (-g)) * (T * Real.log T) := by ring
    _ ≤ (4 * B * C * Real.exp (-g)) * ((16 * Real.pi) * (Ncount 0 T : ℝ)) :=
      mul_le_mul_of_nonneg_left hn' (by positivity)
    _ = _ := by ring

theorem omittedCollisions_wideIngham_tendsto (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun T => (omittedCollisions T (outsideStrip (inghamVoidBandEdge T (g T) - 1/2)) : ℝ) /
      (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := omittedCollisions_wideIngham_bound
  have hz : Tendsto (fun T => K * Real.exp (-(g T))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hg).const_mul K
  apply squeeze_zero' (Eventually.of_forall fun T => by positivity) _ hz
  filter_upwards [hK, hg.eventually_ge_atTop 0] with T hb hm
  exact hb _ hm

/-- A concrete shrinking strip with unconditional O(1/log T) relative loss. -/
theorem omittedCollisions_three_loglog_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop,
      (omittedCollisions T (outsideStrip (3 * Real.log (Real.log T) / Real.log T)) : ℝ) /
        (Ncount 0 T : ℝ) ≤ K / Real.log T := by
  obtain ⟨K, hK, hb⟩ := omittedCollisions_wideIngham_bound
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb, Real.tendsto_log_atTop.eventually_ge_atTop 1] with T h hL
  have w : inghamVoidBandEdge T (Real.log (Real.log T)) - 1/2 =
      3 * Real.log (Real.log T) / Real.log T := by unfold inghamVoidBandEdge; ring
  have hh := h (Real.log (Real.log T)) (Real.log_nonneg hL)
  rwa [w, Real.exp_neg, Real.exp_log (by linarith : 0 < Real.log T), ← div_eq_mul_inv] at hh

/-- At this explicit strip the relative limit is unconditional. On the very
same cumulative cutoffs the absolute threshold remains equivalent to RH. -/
theorem unconditional_relative_and_absolute_three_loglog (T : ℕ → ℝ)
    (hT : Tendsto T atTop atTop) :
    let d := fun j => 3 * Real.log (Real.log (T j)) / Real.log (T j)
    Tendsto (fun j => (omittedCollisions (T j) (outsideStrip (d j)) : ℝ) /
      (Ncount 0 (T j) : ℝ)) atTop (𝓝 0) ∧
    ((∃ᶠ j in atTop, omittedCollisions (T j) (outsideStrip (d j)) < 2) ↔
      RiemannHypothesis) := by
  dsimp only
  have hL := Real.tendsto_log_atTop.comp hT
  have hd := (Real.log_div_self_tendsto_zero.comp hL).const_mul (3 : ℝ)
  simp only [Function.comp_apply, mul_zero, mul_div_assoc] at hd ⊢
  refine ⟨?_, frequently_omittedCollisions_lt_two_iff_RH T _ hT hd⟩
  obtain ⟨K, _, hb⟩ := omittedCollisions_three_loglog_bound
  have hz : Tendsto (fun j => K / Real.log (T j)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hL).const_mul K
  apply squeeze_zero' (Eventually.of_forall fun j => by positivity) _ hz
  filter_upwards [hT.eventually hb] with j hj
  simpa only [mul_div_assoc] using hj

/-- info: 'RiemannResearch.Analysis.PrimeCountingWindow.unconditional_relative_and_absolute_three_loglog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unconditional_relative_and_absolute_three_loglog

end RiemannResearch.Analysis.PrimeCountingWindow
