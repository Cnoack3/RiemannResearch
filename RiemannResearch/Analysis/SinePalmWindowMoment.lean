import RiemannResearch.Analysis.SinePalmFirstContourCoefficient
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion
import RiemannResearch.Analysis.LandauPrimeCountingWindow

/-!
# The stationary window second moment and the first Palm coefficient

The translated-window square of the signed prime contour is the physical
triangle energy of the actual zero occurrences. Its fixed-width sine limit
is equivalent to transfer of the inclusive first coefficient. Both statements
keep the contribution from distinct labels at equal heights.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.SinePalmGapBlockSieve

open ActualZeroOrdinate ActualZeroWindowVariance ActualZeroCollisionCertificate
open OrdinateCollisionCertificate MontgomeryPositiveGap PrimeCountingWindow
open DyadicZeroWasserstein ZeroOrdinate

private theorem firstCoeff_collision_normalization {T : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) :
    (actualCollision T : ℝ) / unfoldedCutoff T =
      (2 * firstCoeffTieMass T + 1) * ((Ncount 0 T : ℝ) / unfoldedCutoff T) := by
  have he : actualCollision T = Ncount 0 T + occurrenceExcess (copyOrdinate T) := by
    simpa only [actualCollision, card_copies] using
      occurrenceCollision_eq_card_add_excess (copyOrdinate T)
  have hn : (Ncount 0 T : ℝ) ≠ 0 := (by exact_mod_cast hN : (0 : ℝ) < Ncount 0 T).ne'
  have hd : unfoldedCutoff T ≠ 0 := (div_pos
    (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)).ne'
  rw [he, Nat.cast_add, firstCoeffTieMass]
  field_simp [hn, hd] <;> ring

private theorem firstCoeffTieMass_iff_collision :
    Tendsto firstCoeffTieMass atTop (𝓝 0) ↔
    Tendsto (fun T : ℝ => (actualCollision T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) := by
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  constructor
  · intro ht
    have hh := (((ht.const_mul 2).add_const 1).mul hn)
    simp only [mul_zero, zero_add, one_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
    exact (firstCoeff_collision_normalization hT hN).symm
  · intro hc
    have hh := ((hc.div hn (by norm_num)).sub_const 1).div_const 2
    simp only [div_one, sub_self, zero_div] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos,
      hn.eventually_const_lt zero_lt_one] with T hT hN hpos
    change (((actualCollision T : ℝ) / unfoldedCutoff T) /
      ((Ncount 0 T : ℝ) / unfoldedCutoff T) - 1) / 2 = firstCoeffTieMass T
    rw [firstCoeff_collision_normalization hT hN, mul_div_cancel_right₀ _ hpos.ne']
    ring

/-- The sine second moment of translated windows is equivalent to transfer of
the first inclusive Palm coefficient. Both sides retain the tied-ordinate
atom, so the equivalence requires neither RH nor simplicity. -/
theorem firstCoeffTransfer_iff_sineWindowMoment : FirstCoeffTransfer ↔ SineWindowMoment := by
  rw [firstCoeff_transfer_iff_positiveGapPCC_and_ties, firstCoeffTieMass_iff_collision]
  constructor
  · rintro ⟨hp, hc⟩
    apply sineWindowMoment_of_rational
    intro q hq
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    have hi := (positiveGapPCC_iff_rationalIntegratedGapDeficit.mp hp) q hq
    have hh := (((hc.sub_const 1).sub hi).const_mul (q : ℝ)).add_const (sineWindowEnergy q)
    simp only [sub_self, mul_zero, zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    change (q : ℝ) * ((actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)) -
      1 - integratedGapDeficit T q) + sineWindowEnergy q = unfoldedWindowEnergy T q
    rw [← unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit hT hq']
    ring
  · intro hw
    exact ⟨positiveGapPCC_of_sineWindowMoment hw, collision_limit_of_sineWindowMoment hw⟩

/-- For each fixed positive unfolded width the physical signed-contour
window count has normalized square integral equal to the triangle energy
at every sufficiently large cutoff. The upper endpoint is clipped at T. -/
theorem eventually_primeWindow_square_eq_unfoldedEnergy {A q : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) (hq : 0 < q) :
    ∀ᶠ T : ℝ in atTop, (∫ t : ℝ, primeWindow A T (q / unfoldingScale T) t ^ 2) / T =
      unfoldedWindowEnergy T q := by
  have hw : Tendsto (fun T : ℝ => q / unfoldingScale T) atTop (𝓝 0) := by
    have hi := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (q * (2 * Real.pi))
    simpa [unfoldingScale, div_div_eq_mul_div, div_eq_mul_inv, mul_assoc] using hi
  filter_upwards [hw.eventually_lt_const hA, eventually_gt_atTop (1 : ℝ)] with T hh hT
  have hscale : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hrow := primeWindow_eq_actual_ae hA hbase T (div_pos hq hscale).le
  rw [integral_congr_ae (hrow.mono (fun t ht => congrArg (fun v : ℝ => v^2) ht)),
    integral_actualWindowCount_sq T _ (width_below_copies hbase hh.le)]
  rfl

/-- A criterion directly in terms of the signed horizontal and vertical
contour components encoded in the clipped prime staircase. -/
theorem firstCoeffTransfer_iff_primeWindowSquare {A : ℝ} (hA : 0 < A)
    (hbase : cutoff A = ∅) :
    FirstCoeffTransfer ↔ ∀ q : ℝ, 0 < q →
      Tendsto (fun T : ℝ => (∫ t : ℝ, primeWindow A T (q / unfoldingScale T) t ^ 2) / T)
        atTop (𝓝 (sineWindowEnergy q)) := by
  rw [firstCoeffTransfer_iff_sineWindowMoment]
  constructor
  · intro h q hq
    exact (h q hq).congr' ((eventually_primeWindow_square_eq_unfoldedEnergy hA hbase hq).mono fun _ he => he.symm)
  · intro h q hq
    exact (h q hq).congr' (eventually_primeWindow_square_eq_unfoldedEnergy hA hbase hq)

#print axioms firstCoeffTransfer_iff_sineWindowMoment
#print axioms firstCoeffTransfer_iff_primeWindowSquare

end RiemannResearch.Analysis.SinePalmGapBlockSieve
