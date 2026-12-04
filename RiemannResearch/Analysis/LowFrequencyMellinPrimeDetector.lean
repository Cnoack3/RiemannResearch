import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.ActualZeroCoshMass
import RiemannResearch.Analysis.MontgomeryFejerCertificate

/-!
# A low-frequency signed prime contour for horizontal displacement

The full Landau rectangle and its zero-frequency prefix supply both arithmetic
inputs. The inverse prefix retains every occurrence, including tied heights.
For a positive Mellin parameter with u T ≤ 1, the real part preserves a
uniform fraction of the horizontal quadratic energy. The reciprocal-height
criterion states the remaining signed arithmetic estimate explicitly.

Source: the supplied Tracy–Widom / Mellin rigidity research agenda,
priority 3, motivates this signed-prime reconstruction.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
open ActualZeroOrdinate PrimeCountingWindow ZeroOrdinate

/-- The unmarked phase sum decoded from the signed contour prefix. -/
def decodedPhaseSum (A T u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range ⌊primePrefix A T⌋₊, phase u (primeLabelHeight A T j)

/-- Real signed discrepancy between the raw rectangle and its unmarked labels. -/
def contourResidual (A T u : ℝ) : ℝ :=
  (primeRectangleAmplitude A T u - decodedPhaseSum A T u).re

theorem decodedPhaseSum_eq {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) (T u : ℝ) :
    decodedPhaseSum A T u = ordinateSum T u := by
  classical
  rw [decodedPhaseSum, primePrefix_eq_count hA hb, Nat.floor_natCast, ordinateSum, sum_eq_copies]
  calc
    _ = ∑ j ∈ Finset.range (Ncount 0 T), phase u (cutoffOrdinate T j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [primeLabelHeight_eq_cutoffOrdinate hA hb (Finset.mem_range.mp hj)]
    _ = _ := cutoffOrdinate_sum T (phase u)

/-- Exact finite signed identity. The vertical phase persists on every mark. -/
theorem contourResidual_eq {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hb : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (u : ℝ) :
    contourResidual A T u = realSum T (fun ρ =>
      Real.cos (u * ρ.im) * (Real.cosh (u * (ρ.re - 1 / 2)) - 1)) := by
  classical
  rw [contourResidual, decodedPhaseSum_eq hA hb, primeRectangleAmplitude_eq_raw hA hAT hb hreg,
    exact_signed_correction, sub_sub_cancel, coshCorrection, sum_eq_copies, realSum_eq_copies,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,
    Complex.sub_im, Complex.ofReal_im, Complex.one_im, sub_self, mul_zero, sub_zero]
  simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- Every mark remains visible throughout the short positive frequency window. -/
theorem horizontalEnergy_mul_le {A T u : ℝ} (hA : 0 < A) (hAT : A ≤ T) (hb : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (hu : 0 ≤ u) (huT : u * T ≤ 1) :
    horizontalEnergy T * (u ^ 2 / 4) ≤ contourResidual A T u := by
  rw [contourResidual_eq hA hAT hb hreg, horizontalEnergy, ← realSum_mul_const]
  apply realSum_mono
  intro ρ hρ
  obtain ⟨_, hpos, hle⟩ := mem_cutoff.mp hρ
  have hc : 1 / 2 ≤ Real.cos (u * ρ.im) := by
    rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hu hpos.le) (by linarith [Real.pi_pos])
    exact (mul_le_mul_of_nonneg_left hle hu).trans (huT.trans (by linarith [Real.pi_gt_three]))
  have hm := Real.sq_div_two_le_cosh_sub_one (u * (ρ.re - 1 / 2))
  have hp := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (Real.one_le_cosh (u * (ρ.re - 1 / 2))))
  nlinarith only [hm, hp]

/-- Only the right vertical prime series is truncated. The other three sides
and the exact unmarked contour-prefix observable are retained. -/
theorem horizontalEnergy_mul_le_truncated {A T u : ℝ} (hA : 0 < A) (hAT : A ≤ T)
    (hb : cutoff A = ∅) (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T)
    (hu : 0 ≤ u) (huT : u * T ≤ 1) {X : ℕ} (hX : 2 ≤ X) :
    horizontalEnergy T * (u ^ 2 / 4) ≤
      (truncatedPrimeRectangle X A T u - decodedPhaseSum A T u).re +
        (T - A) / (2 * Real.pi) * ((1 + Real.log X) / X) * Real.exp (3 * u / 2) := by
  have h := horizontalEnergy_mul_le hA hAT hb hreg hu huT
  have herr := (Complex.re_le_norm (primeRectangleAmplitude A T u -
    truncatedPrimeRectangle X A T u)).trans (norm_primeRectangle_sub_truncated_le hAT hX u)
  simp only [contourResidual, Complex.sub_re] at h herr ⊢
  linarith

private theorem frequently_regular :
    ∃ᶠ T : ℝ in atTop, ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T := by
  obtain ⟨_, _, R, hR⟩ := WeilEF.good_heights_full_landau_strip
  rw [frequently_atTop]
  intro H
  obtain ⟨j, hj⟩ := exists_nat_gt H
  refine ⟨R j, by linarith [(hR j).1], ?_⟩
  intro ρ hz hi
  exact ((hR j).2.2 ρ (Or.inl hi) (by linarith [hz.2.1]) (by linarith [hz.2.2])).1 hz.1

/-- An absolute cofinal test at u = 1/T. An off-line zero contributes a
persistent positive term after multiplication by T². -/
theorem cofinal_reciprocal_residual_iff_RH {A : ℝ} (hA : 0 < A) (hb : cutoff A = ∅) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ T : ℝ, B ≤ T ∧ A ≤ T ∧
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) ∧ T ^ 2 * contourResidual A T T⁻¹ < ε) ↔
      RiemannHypothesis := by
  classical
  have hall : (∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  rw [← hall]
  constructor
  · intro h H ρ hρ
    by_contra hne
    have hε : 0 < (zeroMult ρ : ℝ) * (ρ.re - 1 / 2) ^ 2 / 4 :=
      div_pos (mul_pos (Nat.cast_pos.mpr (multiplicity_pos hρ))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (by norm_num)
    obtain ⟨T, hHT, hAT, hreg, hs⟩ := h _ hε H
    have hT := lt_of_lt_of_le hA hAT
    have hρT := ActualZeroCoshMass.cutoff_subset_of_le hHT hρ
    have hone : (zeroMult ρ : ℝ) * (ρ.re - 1 / 2) ^ 2 ≤ horizontalEnergy T :=
      Finset.single_le_sum (fun σ _ => mul_nonneg (Nat.cast_nonneg (zeroMult σ))
        (sq_nonneg (σ.re - 1 / 2))) hρT
    have hwin := horizontalEnergy_mul_le hA hAT hb hreg (inv_nonneg.mpr hT.le)
      (show T⁻¹ * T ≤ 1 by simp [hT.ne'])
    have hscale := mul_le_mul_of_nonneg_left hwin (sq_nonneg T)
    have hcancel : T ^ 2 * (horizontalEnergy T * (T⁻¹ ^ 2 / 4)) = horizontalEnergy T / 4 := by
      field_simp [hT.ne']
    rw [hcancel] at hscale
    linarith
  · intro h ε hε B
    obtain ⟨T, hT, hreg⟩ := frequently_atTop.mp frequently_regular (max B A)
    have hAT := (le_max_right B A).trans hT
    refine ⟨T, (le_max_left B A).trans hT, hAT, hreg, ?_⟩
    have hz : contourResidual A T T⁻¹ = 0 := by
      rw [contourResidual_eq hA hAT hb hreg, realSum]
      apply Finset.sum_eq_zero
      intro ρ hρ
      simp [h T ρ hρ]
    simpa [hz] using hε

#print axioms contourResidual_eq
#print axioms horizontalEnergy_mul_le_truncated
#print axioms cofinal_reciprocal_residual_iff_RH

end RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
