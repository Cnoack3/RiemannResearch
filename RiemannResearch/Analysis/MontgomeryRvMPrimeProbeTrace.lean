import RiemannResearch.Analysis.MontgomeryPrimeProbeEnergy

/-! # The clipped Riemann–von Mangoldt increment and the sine two-point test

The forward count uses analytic occurrences and strict lower endpoints. Its signed
increment is the exact cumulative-count error from `MontgomerySampledCountError`.
The finite identity displays the smooth-count and arithmetic probe errors separately.
-/

noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Filter MontgomeryPositiveGap ActualZeroOrdinate DyadicZeroWasserstein Zeta23
open scoped Topology

/-- The two finite errors in the replacement of a positive-gap discrepancy by the
sampled cumulative-count error plus the prime energy. -/
theorem positiveGap_discrepancy_sub_rvMPrimeProbe {T q : ℝ} (hT : 1 < T) (hq : 0 < q) :
    (positiveGapMass T q - sineGapMass q) - (sampledRvMError T q + primeProbeEnergy T q) =
      (sampledHeightIncrement countMain T q - q) - (primeProbeEnergy T q - (q - sineGapMass q)) := by
  rw [positiveGapMass_eq_sampled_main_add_RvMError hT hq]
  ring

/-- At fixed positive width both displayed finite errors tend to zero. -/
theorem fixed_gap_error_sub_rvMPrimeProbe {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => (positiveGapMass T q - sineGapMass q) -
      (sampledRvMError T q + primeProbeEnergy T q)) atTop (𝓝 0) := by
  have hD : Tendsto unfoldedCutoff atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const (by positivity)
  have hs : Tendsto (fun T : ℝ => q / unfoldedCutoff T) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hD).const_mul q
  have hm : Tendsto (fun T : ℝ => sampledHeightIncrement countMain T q) atTop (𝓝 q) := by
    have h := (sampled_main_increment_div_width_tendsto (R := fun _ => q)
      (Eventually.of_forall fun _ => hq) hs).mul_const q
    simpa only [div_mul_cancel₀ _ hq.ne', one_mul] using h
  have h := (hm.sub_const q).sub ((primeProbeEnergy_tendsto hq.le).sub_const (q - sineGapMass q))
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact (positiveGap_discrepancy_sub_rvMPrimeProbe hT hq).symm

/-- Fixed-width sine two-point convergence is exactly cancellation of the
sampled count error against the arithmetic prime energy at that width. -/
theorem positiveGap_limit_iff_rvMPrimeProbe {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => positiveGapMass T q) atTop (𝓝 (sineGapMass q)) ↔
      Tendsto (fun T : ℝ => sampledRvMError T q + primeProbeEnergy T q) atTop (𝓝 0) := by
  have hd := fixed_gap_error_sub_rvMPrimeProbe hq
  constructor
  · intro hp
    have h := (hp.sub_const (sineGapMass q)).sub hd
    simpa only [sub_self, sub_sub_cancel] using h
  · intro hs
    have h := (hd.add hs).add_const (sineGapMass q)
    simpa only [sub_add_cancel, zero_add] using h

/-- The positive rational widths determine the positive-gap law. -/
theorem positiveGapPCC_iff_rvMPrimeProbe :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ =>
      sampledRvMError T q + primeProbeEnergy T q) atTop (𝓝 0) := by
  rw [positiveGapPCC_iff_rationalWidthLimits]
  constructor <;> intro h q hq
  · exact (positiveGap_limit_iff_rvMPrimeProbe (by exact_mod_cast hq)).mp (h q hq)
  · exact (positiveGap_limit_iff_rvMPrimeProbe (by exact_mod_cast hq)).mpr (h q hq)

#print axioms positiveGap_discrepancy_sub_rvMPrimeProbe
#print axioms fixed_gap_error_sub_rvMPrimeProbe
#print axioms positiveGap_limit_iff_rvMPrimeProbe
#print axioms positiveGapPCC_iff_rvMPrimeProbe

end RiemannResearch.Analysis.MontgomeryPrimeTrace
