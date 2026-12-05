import RiemannResearch.Analysis.MontgomerySignedCesaroTrace
import RiemannResearch.Analysis.MontgomeryFejerCertificate

/-! # Absolute signed Cesàro tests for criticality

This identity uses the exact normalization at the actual positive cutoff.
The analytic diagonal keeps every repeated zero on the critical line.
-/

noncomputable section

namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open Zeta23 ActualZeroOrdinate ActualZeroCollisionCertificate MontgomeryPositiveGap

/-- The full signed trace and its three corrections reconstruct the absolute
excess of ordered pairs belonging to distinct zeros at the same ordinate. -/
theorem signed_cesaro_distinct_excess_eq {T R : ℝ} (hT : 1 < T) (hR : 0 < R) :
    (T * Real.log T / (2 * Real.pi)) *
      (primeProbeCesaroEnergy T R + shortWindowMomentDeficit T R + cesaroSmoothDrift T R -
        cesaroSignedTrace T R) - (analyticPairCount T : ℝ) =
      (distinctZeroCollision T : ℝ) := by
  have he := cesaroSignedTrace_add_collision_eq hT hR
  have hD : 0 < T * Real.log T / (2 * Real.pi) := by
    exact div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  rw [← he, add_sub_cancel_left, mul_comm _ (normalizedOrdinateCollision T),
    normalizedOrdinateCollision, div_mul_cancel₀ _ hD.ne',
    collision_eq_analytic_add_distinctZeroCollision, Nat.cast_add]
  ring

/-- At any prescribed positive width, a strict test in absolute count units
along cofinal heights is equivalent to pointwise RH. -/
theorem cofinal_signed_cesaro_strict_iff_RH {R : ℝ} (hR : 0 < R) :
    (∀ H : ℝ, ∃ T : ℝ, H ≤ T ∧ 1 < T ∧
      (T * Real.log T / (2 * Real.pi)) *
        (primeProbeCesaroEnergy T R + shortWindowMomentDeficit T R + cesaroSmoothDrift T R -
          cesaroSignedTrace T R) - (analyticPairCount T : ℝ) < 2) ↔ RiemannHypothesis := by
  rw [← MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH,
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff]
  constructor
  · intro h H ρ hρ
    obtain ⟨T, hHT, hT, hs⟩ := h H
    rw [signed_cesaro_distinct_excess_eq hT hR] at hs
    have hsmall : distinctZeroCollision T < 2 := by exact_mod_cast hs
    by_contra hoff
    obtain ⟨hz, hi, hγ⟩ := mem_cutoff.mp hρ
    exact (Nat.not_le_of_gt hsmall)
      (two_le_distinctZeroCollision_of_off_line (mem_cutoff.mpr ⟨hz, hi, hγ.trans hHT⟩) hoff)
  · intro hall H
    let T := max H 2
    have hT : 1 < T := lt_of_lt_of_le (by norm_num) (le_max_right H 2)
    refine ⟨T, le_max_left H 2, hT, ?_⟩
    rw [signed_cesaro_distinct_excess_eq hT hR]
    have he := (collision_eq_analyticPairCount_iff T).mpr (hall T)
    have hid := collision_eq_analytic_add_distinctZeroCollision T
    have hzero : distinctZeroCollision T = 0 := by omega
    norm_num [hzero]

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.cofinal_signed_cesaro_strict_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cofinal_signed_cesaro_strict_iff_RH

end RiemannResearch.Analysis.MontgomeryPrimeTrace
