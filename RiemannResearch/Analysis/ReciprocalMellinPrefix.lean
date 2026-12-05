import RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-prefix bounds for the reciprocal signed contour

At a regular height T the detector is a sum of nonnegative terms at frequency
1/T. Keeping the actual zeros up to H gives a lower bound whose multiplicative
factor tends to 1/2 for each fixed H. The estimate is absolute and retains
the analytic orders in the prefix.

Source: the signed prime contour identity in LowFrequencyMellinPrimeDetector.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
open ActualZeroOrdinate

/-- A fixed prefix keeps the sharper cosine for its own ordinates. -/
theorem fixedPrefix_le_scaled_contourResidual {A H T : ℝ} (hA : 0 < A)
    (hAT : A ≤ T) (hb : cutoff A = ∅)
    (hreg : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) (hHT : H ≤ T) :
    Real.cos (T⁻¹ * H) * horizontalEnergy H / 2 ≤ T ^ 2 * contourResidual A T T⁻¹ := by
  classical
  have hT := hA.trans_le hAT
  have hi := (inv_pos.mpr hT).le
  let f (ρ : ℂ) := Real.cos (T⁻¹ * ρ.im) * (Real.cosh (T⁻¹ * (ρ.re - 1 / 2)) - 1)
  have harg {s : ℝ} (hs : s ≤ T) : T⁻¹ * s ≤ 1 := by
    simpa [hT.ne'] using mul_le_mul_of_nonneg_left hs hi
  have hc {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ T) : 0 ≤ Real.cos (T⁻¹ * s) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [mul_nonneg hi hs, Real.pi_pos]
    · linarith [harg hst, Real.pi_gt_three]
  have hpre : realSum H f ≤ realSum T f := by
    unfold realSum
    apply Finset.sum_le_sum_of_subset_of_nonneg (ActualZeroCoshMass.cutoff_subset_of_le hHT)
    intro ρ hρ _
    obtain ⟨_, hp, ht⟩ := mem_cutoff.mp hρ
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hc hp.le ht)
      (sub_nonneg.mpr (Real.one_le_cosh _)))
  have hsmall : horizontalEnergy H * (Real.cos (T⁻¹ * H) * (T⁻¹)^2 / 2) ≤ realSum H f := by
    rw [horizontalEnergy, ← realSum_mul_const]
    apply realSum_mono
    intro ρ hρ
    obtain ⟨_, hp, hρH⟩ := mem_cutoff.mp hρ
    have hcos : Real.cos (T⁻¹ * H) ≤ Real.cos (T⁻¹ * ρ.im) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hi hp.le)
        (by linarith [harg hHT, Real.pi_gt_three]) (mul_le_mul_of_nonneg_left hρH hi)
    have hmul := mul_le_mul hcos (Real.sq_div_two_le_cosh_sub_one (T⁻¹ * (ρ.re - 1 / 2)))
      (by positivity) (hc hp.le (hρH.trans hHT))
    dsimp [f]
    nlinarith only [hmul]
  have h := mul_le_mul_of_nonneg_left (hsmall.trans hpre) (sq_nonneg T)
  rw [contourResidual_eq hA hAT hb hreg]
  calc
    _ = T ^ 2 * (horizontalEnergy H * (Real.cos (T⁻¹ * H) * (T⁻¹)^2 / 2)) := by
      field_simp [hT.ne']
    _ ≤ _ := h

/-- Every strict lower witness for half the prefix energy persists at all
sufficiently large regular heights. No density normalization enters. -/
theorem eventually_prefixWitness_lt_scaled_contourResidual {A H b : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hw : b < horizontalEnergy H / 2) :
    ∀ᶠ T : ℝ in atTop, (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) →
      b < T ^ 2 * contourResidual A T T⁻¹ := by
  have hinv : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hcos : Tendsto (fun T : ℝ => Real.cos (T⁻¹ * H)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp (hinv.mul_const H)
  have hl : Tendsto (fun T : ℝ => Real.cos (T⁻¹ * H) * horizontalEnergy H / 2)
      atTop (𝓝 (horizontalEnergy H / 2)) := by
    simpa using (hcos.mul_const (horizontalEnergy H)).div_const 2
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop H, hl.eventually (lt_mem_nhds hw)]
    with T hAT hHT hlt hreg
  exact hlt.trans_le (fixedPrefix_le_scaled_contourResidual hA hAT hb hreg hHT)

#print axioms eventually_prefixWitness_lt_scaled_contourResidual

end RiemannResearch.Analysis.LowFrequencyMellinPrimeDetector
