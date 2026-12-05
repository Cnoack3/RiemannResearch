import RiemannResearch.Analysis.IntegratedThetaTraceHolder
import RiemannResearch.Analysis.ReflectedPassageGrowth

/-! # The maximal displacement for the two-sided integrated zero series -/

noncomputable section
open Zeta23
namespace RiemannResearch.Analysis.IntegratedThetaHeatTrace
open PrimePhasePassage.SharedArray

/-- The upper-half-plane cutoff used to define maximalDisplacement also
controls all the negative-ordinate modes in the integrated explicit formula. -/
theorem actual_displacement_le (ρ : ActualZero) : displacement ρ ≤ maximalDisplacement := by
  by_cases h : 0 < (ρ:ℂ).im
  · exact (le_abs_self _).trans (displacement_le_maximal
      (ActualZeroOrdinate.mem_cutoff.mpr ⟨ρ.property, h, le_refl _⟩))
  · have hne : (ρ:ℂ).im ≠ 0 := by
      intro hz
      have h20 := ActualZeroReciprocalConstant.twenty_lt_ordinate_sq ρ
      rw [hz] at h20
      norm_num at h20
    let z := starRingEnd ℂ (ρ:ℂ)
    have hz : IsNontrivialZero z := by
      refine ⟨?_, ?_, ?_⟩
      · simp [z, _root_.riemannZeta_conj, ρ.property.1]
      · simpa [z] using ρ.property.2.1
      · simpa [z] using ρ.property.2.2
    have himneg : (ρ : ℂ).im < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
    have hzpos : 0 < z.im := by simpa [z] using himneg
    have hd := displacement_le_maximal
      (ActualZeroOrdinate.mem_cutoff.mpr ⟨hz, hzpos, le_refl _⟩)
    have h' : |displacement ρ| ≤ maximalDisplacement := by simpa [z, displacement] using hd
    exact (le_abs_self _).trans h'

/-- Any smaller nonnegative exponent is exceeded by a right-half-strip zero.
Reflection removes the absolute value in the positive-height supremum. -/
theorem exists_right_displacement {q : ℝ} (hq : 0 ≤ q) (hd : q < maximalDisplacement) :
    ∃ ρ : ActualZero, q < displacement ρ := by
  by_contra! h
  apply hd.not_ge
  apply csSup_le (show positiveDisplacements.Nonempty from ⟨0, Or.inl rfl⟩)
  rintro _ (rfl | ⟨T,z,hz,rfl⟩)
  · exact hq
  · have hzero := (ActualZeroOrdinate.mem_cutoff.mp hz).1
    have hi := h (⟨z, hzero⟩ : ActualZero)
    have hj := h (⟨reflect z, zetaSeam.reflect_zero z hzero⟩ : ActualZero)
    change z.re - 1/2 ≤ q at hi
    change (reflect z).re-1/2 ≤ q at hj
    rw [reflect_re] at hj
    exact abs_le.mpr ⟨by linarith, hi⟩

/-- The upper growth rate of the two-sided unsmoothed spectrum uses the actual
zero supremum. This sharper rate is needed for transfer to short intervals. -/
theorem trace_zero_abs_le_displacement {u : ℝ} (hu : 0 ≤ u) :
    |trace 0 u| ≤ (∑' ρ : ActualZero, coeffRe ρ) * (2*Real.exp (maximalDisplacement*u)) := by
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded (coeffRe_summable.hasSum.mul_right _)
  intro ρ
  have h := mul_le_mul (phase_abs_le ρ (freq 0 ρ * u))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (actual_displacement_le ρ) hu))
    (Real.exp_pos _).le (mul_nonneg (by norm_num) (coeffRe_pos ρ).le)
  simp only [term, rate, zero_mul, add_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  linarith

end RiemannResearch.Analysis.IntegratedThetaHeatTrace
