import RiemannResearch.Analysis.MicroscopicPairStopLoss
import RiemannResearch.Analysis.AdjacentShortfallPairBound

/-!
# A uniform linear microscopic pair stop-loss bound

At every positive unfolded strike up to one, the inclusive pair put per occurrence
is bounded by the strike times the second moment of the forward unit-window count.
One fixed translated count moment therefore gives one constant for all strikes.
The classical estimate furnishing that moment remains an explicit input in Lean.
-/

noncomputable section
open Filter Zeta23
namespace RiemannResearch.Analysis.PrimeCountingWindow
open ActualZeroOrdinate AdjacentShortfallPairBound SinePalmGapBlockSieve
  MontgomeryPositiveGap MicroscopicRankCover

private theorem natCast_le_sq (n : ℕ) : (n : ℝ) ≤ (n : ℝ)^2 := by
  cases n with
  | zero => norm_num
  | succ k =>
    rw [Nat.cast_succ]
    nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

/-- A distinct unordered pair has a unique smaller label, even at equal heights. -/
theorem inclusivePairMass_le_unitRowMoment (x : ℕ → ℝ) (N : ℕ) {q : ℝ}
    (hq : q ≤ 1) : pairMass x N q ≤ unitRowSecondMoment x N := by
  classical
  unfold pairMass unitRowSecondMoment
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Finset.sum_le_sum
  intro i _
  have hrow : laterCount x N i q ≤ laterCount x N i 1 := by
    unfold laterCount
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hmem, hij, hgap⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hmem, hij, hgap.trans hq⟩
  exact hrow.trans (natCast_le_sq _)

/-- The argument is uniform in q and does not exclude horizontal ties. -/
theorem pairStopLoss_le_unitRowMoment_mul {T q : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hq : 0 < q) (hq1 : q ≤ 1) :
    pairStopLoss T q ≤ unitRowSecondMoment (unfoldedLabel T) (Ncount 0 T) * q := by
  have hzero : pairStopLoss T 0 = 0 := by simp [pairStopLoss]
  have hsec : pairStopLoss T q / q ≤ firstUnfoldedCoeff T q := by
    simpa only [hzero, sub_zero] using
      (firstCoeff_stopLoss_secant hT hN (q := 0) (h := q) le_rfl hq).2
  rw [actual_pairMass T q hT] at hsec
  exact (div_le_iff₀ hq).mp (hsec.trans (inclusivePairMass_le_unitRowMoment _ _ hq1))

/-- A single third translated count moment at physical length 2/log T suffices. -/
theorem eventually_pairStopLoss_le_linear_of_thirdWindow
    (hwin : BoundedRankWindowMoment (1 / Real.pi) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ q : ℝ, 0 < q → q ≤ 1 →
      pairStopLoss T q ≤ C*q := by
  obtain ⟨C, hC, hrows⟩ := bounded_unitRowSecondMoment_of_thirdWindow hwin
  refine ⟨C, hC, ?_⟩
  filter_upwards [hrows, eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hr hT hN
  intro q hq hq1
  exact (pairStopLoss_le_unitRowMoment_mul hT hN hq hq1).trans
    (mul_le_mul_of_nonneg_right hr hq.le)

#print axioms eventually_pairStopLoss_le_linear_of_thirdWindow
end RiemannResearch.Analysis.PrimeCountingWindow
