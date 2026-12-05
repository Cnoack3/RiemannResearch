import RiemannResearch.Analysis.ReciprocalMellinLeftTopAbel
import RiemannResearch.Analysis.ActualLandauLeftLine

/-!
# Reflection of the downward left edge in the reciprocal Mellin contour

The functional equation extracts a second copy of the Euler reading with the
frequency reversed. The complementary reading retains the vertical integral
of the logarithmic derivative of the reflection factor and the moving top.
-/

noncomputable section
open Complex MeasureTheory Filter Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ReciprocalMellinSides
open ActualZeroOrdinate ZeroOrdinate

def chiLine (A T u : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ((Real.exp (-3 * u / 2) : ℂ) *
    ∫ t in A..T, Complex.exp (((u : ℂ) * I) * (t : ℂ)) *
      logDeriv Zeta23.XiPrime.chiFE ((-1 : ℂ) + t * I))

theorem downwardLeft_re_reflection {A T : ℝ} (hA : 0 < A) (hAT : A ≤ T) (u : ℝ) :
    -(leftLandauLine A T u).re = (rightLandauLine A T (-u)).re - (chiLine A T u).re := by
  let S : ℂ := ∑' n : ℕ, (mangoldtSquareCoeff n : ℂ) * finitePhaseKernel A T (u + Real.log n)
  have hp : (∫ t in A..T, Complex.exp (((u : ℂ) * I) * (t : ℂ)) *
      logDeriv riemannZeta ((2 : ℂ) - t * I)) = -S := by
    have hn := integral_phase_mul_reflected_two_neg_logDeriv_eq A T u
    simp only [mul_neg, intervalIntegral.integral_neg] at hn
    dsimp only [S]
    rw [← hn, neg_neg]
  have hr : S.re = ∑' n, cosineTerm A T (-u) n := by
    have h := Complex.reCLM.hasSum (summable_mangoldtKernel A T (fun n => u + Real.log n)).hasSum
    change HasSum (fun n : ℕ => ((mangoldtSquareCoeff n : ℂ) *
      finitePhaseKernel A T (u + Real.log n)).re) S.re at h
    have he : (fun n : ℕ => ((mangoldtSquareCoeff n : ℂ) *
      finitePhaseKernel A T (u + Real.log n)).re) = cosineTerm A T (-u) := by
      funext n
      simp only [cosineTerm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, show -u - Real.log n = -(u + Real.log n) by ring,
        finitePhaseKernel_re_eq, cosinePrimitive_neg]
    rw [he] at h
    exact h.tsum_eq.symm
  rw [leftLandauLine, integral_centered_left_logDeriv_split A T u hA hAT, hp,
    mul_neg, sub_neg_eq_add, mul_add, Complex.add_re, rightLandauLine_re_eq]
  unfold chiLine
  rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast <;> rfl]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hr, show 3 * -u / 2 = -3 * u / 2 by ring]
  ring

end RiemannResearch.Analysis.ReciprocalMellinSides

namespace RiemannResearch.Analysis.DyadicReciprocalMellin
open ActualZeroOrdinate ZeroOrdinate ReciprocalMellinSides

/-- Downward reflection-factor vertical plus downward upper horizontal. -/
def gammaTopReading (T u : ℝ) : ℝ := -(chiLine 1 T u + horizontalReading T u).re

theorem leftTopReading_split {T : ℝ} (hT : 1 ≤ T) (u : ℝ) :
    leftTopReading T u = (rightLandauLine 1 T (-u)).re + gammaTopReading T u := by
  have h := downwardLeft_re_reflection (by norm_num : (0 : ℝ) < 1) hT u
  simp only [leftTopReading, gammaTopReading, Complex.add_re]
  linarith only [h]

/-- The symmetrized physical reading with its own zero-frequency Abel history. -/
def gammaTopScore (T : ℝ) : ℝ :=
  T ^ 2 * ((gammaTopReading T T⁻¹ + gammaTopReading T (-T⁻¹)) / 2 -
    (gammaTopReading T 0 * Real.cos (T⁻¹ * T) +
      ∫ t in (1 : ℝ)..T, gammaTopReading t 0 * (T⁻¹ * Real.sin (T⁻¹ * t))))

theorem gammaTopScore_eq_sub {T : ℝ} (hT : 1 ≤ T)
    (hr : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) :
    gammaTopScore T = leftTopScore T - rightScore T := by
  let k := fun t : ℝ => T⁻¹ * Real.sin (T⁻¹ * t)
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hI : (∫ t in (1 : ℝ)..T, gammaTopReading t 0 * k t) =
      (∫ t in (1 : ℝ)..T, leftTopReading t 0 * k t) -
      (∫ t in (1 : ℝ)..T, (rightLandauLine 1 t 0).re * k t) := by
    have hR : IntervalIntegrable (fun t => (rightLandauLine 1 t 0).re * k t) volume 1 T :=
      (rightLandau_zero_continuous.mul hk).intervalIntegrable _ _
    calc
      _ = ∫ t in (1 : ℝ)..T, (leftTopReading t 0 * k t - (rightLandauLine 1 t 0).re * k t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hT] at ht
        change gammaTopReading t 0 * k t = leftTopReading t 0 * k t - (rightLandauLine 1 t 0).re * k t
        rw [leftTopReading_split ht.1 0, neg_zero]
        ring
      _ = _ := intervalIntegral.integral_sub (leftTop_zero_intervalIntegrable hT T⁻¹) hR
  unfold gammaTopScore
  rw [leftTopScore_eq_abel hT hr, rightScore, rightDefect, rightCountCosine_eq_abel]
  rw [leftTopReading_split hT T⁻¹, leftTopReading_split hT (-T⁻¹),
      leftTopReading_split hT 0, neg_neg, neg_zero]
  dsimp only [k] at hI
  rw [hI]
  ring

theorem average_gammaTop_eq {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 1 ≤ Y) :
    average w gammaTopScore Y = average w leftTopScore Y - average w rightScore Y := by
  have hy : 0 < Y := by linarith
  have hi : IntervalIntegrable (fun s => w s * leftTopScore (Y*s)) volume 1 2 := by
    simpa only [leftTopScore, mul_sub] using
      (boundaryScore_integrable hw hY).sub (bottomScore_integrable hw hy)
  unfold average
  rw [← intervalIntegral.integral_sub hi (rightScore_integrable hw hy)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [regular_ae hy] with s hreg hs
  have hs' : s ∈ Ioc (1 : ℝ) 2 := by simpa [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs
  have hT : 1 ≤ Y * s := by nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hs'.1.le)]
  rw [gammaTopScore_eq_sub hT (hreg ⟨hs'.1.le, hs'.2⟩)]
  ring

theorem average_gammaTop_tendsto_of_isLUB {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) {L : ℝ} (hL : IsLUB (Set.range horizontalEnergy) L) :
    Tendsto (average w gammaTopScore) atTop (𝓝 (L / 2 - 2*rightConstant - bottomConstant)) := by
  rw [show L / 2 - 2*rightConstant - bottomConstant =
    (L / 2 - rightConstant - bottomConstant) - rightConstant by ring]
  apply ((average_leftTop_tendsto_of_isLUB hw hl hr hn hu hL).sub
    (average_rightScore_tendsto hw hl hr hu)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  exact (average_gammaTop_eq hw.continuous hY).symm

theorem average_gammaTop_tendsto_of_unbounded {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) (hU : ¬ BddAbove (Set.range horizontalEnergy)) :
    Tendsto (average w gammaTopScore) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hb := (average_leftTop_tendsto_of_unbounded hw hl hr hn hu hU).eventually
    (eventually_ge_atTop (b + rightConstant + 1))
  have hd := (average_rightScore_tendsto hw hl hr hu).eventually
    (gt_mem_nhds (show rightConstant < rightConstant + 1 by linarith))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hb, hd] with Y hY hbound hright
  rw [average_gammaTop_eq hw.continuous hY]
  linarith only [hbound, hright]

/-- The missing one-sided arithmetic comparison on the two physical integrals. -/
theorem cofinal_gammaTop_iff_RH {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hl : w 1 = 0) (hr : w 2 = 0) (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s)
    (hu : (∫ s in (1 : ℝ)..2, w s) = 1) :
    (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ Y : ℝ, B ≤ Y ∧ 1 ≤ Y ∧
      average w gammaTopScore Y < -2*rightConstant - bottomConstant + ε) ↔ RiemannHypothesis := by
  rw [← cofinal_leftTop_iff_RH hw hl hr hn hu]
  have hlim := average_rightScore_tendsto hw hl hr hu
  constructor
  · intro h ε hε B
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim.eventually
      (gt_mem_nhds (by linarith : rightConstant < rightConstant + ε / 2)))
    obtain ⟨Y, hY, hY1, hbound⟩ := h (ε / 2) (half_pos hε) (max B b)
    refine ⟨Y, (le_max_left _ _).trans hY, hY1, ?_⟩
    rw [average_gammaTop_eq hw.continuous hY1] at hbound
    linarith only [hb Y ((le_max_right _ _).trans hY), hbound]
  · intro h ε hε B
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim.eventually
      (lt_mem_nhds (by linarith : rightConstant - ε / 2 < rightConstant)))
    obtain ⟨Y, hY, hY1, hbound⟩ := h (ε / 2) (half_pos hε) (max B b)
    refine ⟨Y, (le_max_left _ _).trans hY, hY1, ?_⟩
    rw [average_gammaTop_eq hw.continuous hY1]
    linarith only [hb Y ((le_max_right _ _).trans hY), hbound]

#print axioms downwardLeft_re_reflection
#print axioms gammaTopScore_eq_sub
#print axioms average_gammaTop_eq
#print axioms average_gammaTop_tendsto_of_isLUB
#print axioms average_gammaTop_tendsto_of_unbounded
#print axioms cofinal_gammaTop_iff_RH
end RiemannResearch.Analysis.DyadicReciprocalMellin
