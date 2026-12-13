import RiemannResearch.Analysis.RunMovingBoundary
import RiemannResearch.Analysis.RunGaussianTrace
import RiemannResearch.Analysis.RunHeatTrace
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunSpectrum
import RiemannResearch.Analysis.HeatPrimeInversion
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.RunRectangle
import RiemannResearch.Analysis.RunRightTail
import RiemannResearch.Analysis.ComplexLittlewoodBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian explicit formula on the full vertical lines

Source: HeatPrimeTest.md §3. For each fixed positive integral slope j and
real center h ≥ j we take the zero-free heights from the Landau estimates.
Only after taking this limit do we vary either parameter. All residues,
including the simple pole, appear with their signs.
-/

noncomputable section
open Filter MeasureTheory Complex Zeta23
open scoped Topology ComplexConjugate
namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest ActualZeroOrdinate

theorem heatPair_residue (j : ℕ) (h : ℝ) (z : ℂ) :
    runScale j h * heatPair j h z =
      2 * ((zeroMult z : ℝ) * (heatTransform h (h / j) z).re) := by
  rw [runHeat_re, heatPair, wave]
  ring

private theorem movingRectangle {j : ℕ} {h T : ℝ} (hT : 0 < T)
    (hr : ∀ z, IsNontrivialZero z → z.im ≠ T) :
    ((runHorizontal j h (-T)).im - (runHorizontal j h T).im +
      (∫ t in -T..T, runKernel j h (2 + t * I)).re -
      (∫ t in -T..T, runKernel j h (heatLeftPoint t)).re) / (2 * Real.pi) =
      runMain j h - runScale j h * ∑ z ∈ cutoff T, heatPair j h z := by
  have he := runRectangle_identity (a := -(1 / 2)) le_rfl (by norm_num) hT hr
    (heatTransform h (h / j)) (by unfold heatTransform; fun_prop) (runHeat_conj j h)
  rw [heatTransform_one, Complex.ofReal_re, Finset.mul_sum,
    rectangleIntegral'_re_eq_im_div] at he
  rw [Finset.mul_sum]
  simp only [heatPair_residue]
  simpa [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul, runHorizontal,
    runKernel, heatLeftPoint, runMain] using he

/-- The full signed contour identity for the von Mangoldt integral. -/
theorem runRight_shift {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    runRight h (h / j) - runLeft j h =
      runMain j h - runScale j h * fullRunTrace j h := by
  obtain ⟨R, ht, hr, htTop, htBot⟩ := runHorizontal_vanish hj hh
  have hl := tendsto_neg_atTop_atBot.comp ht
  have h₀ : 0 < h := (show (0 : ℝ) < j by exact_mod_cast hj).trans_le hh
  have h₁ := intervalIntegral_tendsto_integral (runKernel_right_integrable hj h₀) hl ht
  have h₂ := intervalIntegral_tendsto_integral (runKernel_left_integrable hj hh) hl ht
  have hb := (Complex.continuous_im.tendsto _).comp htBot
  have hu := (Complex.continuous_im.tendsto _).comp htTop
  have hv := (Complex.continuous_re.tendsto _).comp h₁
  have hw := (Complex.continuous_re.tendsto _).comp h₂
  have hbdy := ((((hb.sub hu).add hv).sub hw).div_const (2 * Real.pi))
  have hz := (tendsto_const_nhds (x := runMain j h)).sub
    ((fullRunTrace_limit hj hh ht).const_mul (runScale j h))
  rw [runRight_integral, runLeft, ← sub_div]
  simp only [Complex.zero_im, sub_zero, zero_add] at hbdy
  exact tendsto_nhds_unique (hbdy.congr fun i =>
    movingRectangle (j := j) (h := h) (hr i).1 (hr i).2) hz

theorem runContourError_full {j : ℕ} (hj : 0 < j) {h : ℝ} (hh : (j : ℝ) ≤ h) :
    runContourError j h (fullRunTrace j h) = -(runLeft j h / runScale j h) := by
  have he := runRight_shift hj hh
  rw [runContourError, sub_eq_iff_eq_add.mp he]
  have hp := runScale_pos j h
  field_simp
  ring

#print axioms runRight_shift
#print axioms runContourError_full

end RiemannResearch.Analysis.PrimeRuns
