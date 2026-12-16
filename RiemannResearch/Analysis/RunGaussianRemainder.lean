/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunSquare
import RiemannResearch.Analysis.RunOddSupport
import RiemannResearch.Analysis.RunOddSummable
import RiemannResearch.Analysis.RunGaussianTrace
import RiemannResearch.Analysis.RunMovingBoundary
import RiemannResearch.Analysis.RunMovingContour
import RiemannResearch.Analysis.HeatPrimeInversion
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exponential remainder for two signed Gaussian zero sums

Source: the Gaussian prime cancellation question, the doubled-slope
identity in RunSquare and the tilt of RunOddLimit. Keep both traces
and both left integrals. No restriction on the horizontal displacements
of nontrivial zeros is needed here.
-/

noncomputable section
open scoped ArithmeticFunction BigOperators

namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

/-- Coefficient of the normalized trace at half the center. -/
def squareTraceFactor (j : ℕ) (h : ℝ) : ℝ :=
  (Real.exp (-(3 * (h / j) / 64)) / 2) * Real.exp (-(h / 2 * (1 / 2)))

theorem squareTraceFactor_bounds {j : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ squareTraceFactor j h ∧ squareTraceFactor j h ≤ Real.exp (-(h/4)) := by
  unfold squareTraceFactor
  refine ⟨by positivity, ?_⟩
  rw [show h/2*(1/2) = h/4 by ring]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  have ha : 0 ≤ h / (j : ℝ) := by positivity
  linarith only [Real.exp_le_one_iff.mpr (by linarith : -(3*(h/j)/64) ≤ 0)]

/-- Both signs of each conjugate pair are included in fullRunTrace. -/
def twoScaleTrace (j : ℕ) (h : ℝ) : ℝ :=
  fullRunTrace j h - squareTraceFactor j h * fullRunTrace (2*j) (h/2)

theorem twoScaleTrace_identity {j : ℕ} {h : ℝ} (hj : 4 ≤ j)
    (hw : 4 ≤ h / (j : ℝ)) :
    runReading j h - 1/2 - twoScaleTrace j h =
      -(runLeft j h / runScale j h) +
      squareTraceFactor j h * (runLeft (2*j) (h/2) / runScale (2*j) (h/2)) +
      runPowerError j h + runPrimeTail j h / runScale j h := by
  have hjp : 0 < j := by omega
  have hp : 0 < (j : ℝ) := by positivity
  have hl := (le_div_iff₀ hp).mp hw
  have hd : ((2*j : ℕ) : ℝ) ≤ h/2 := by push_cast; linarith
  have he := runReading_remainder hjp (by linarith : 0 < h) (fullRunTrace j h)
  rw [runContourError_full hjp (by linarith : (j : ℝ) ≤ h),
    runSquareError_identity hj h (fullRunTrace (2*j) (h/2)),
    runContourError_full (by omega) hd] at he
  unfold twoScaleTrace squareTraceFactor
  linarith only [he]

/-- The unnormalized odd powers have tilt 2/5. Retaining its full
gain gives a positive saving proportional to the center h. -/
private theorem tilted_odd {w : ℝ} (hw : 4 ≤ w) (h : ℝ) (n : ℕ) :
    oddWeight h w n ≤ oddCost n * Real.exp (2*h/5 + w/25) := by
  classical
  have hp : 0 < w := by linarith
  have hb : 1 ≤ Real.sqrt (Real.pi*w) := by
    apply Real.one_le_sqrt.mpr
    nlinarith only [Real.pi_gt_three, hw]
  by_cases hn : oddSupport n
  · have he : -((Real.log n - h)^2) / w ≤
        -(2/5 * Real.log n) + (2*h/5 + w/25) := by
      rw [div_le_iff₀ hp]
      nlinarith only [sq_nonneg (Real.log n - h - w/5)]
    rw [oddWeight, if_pos hn, oddCost, if_pos hn, heatWeight, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      ((div_le_self (Real.exp_pos _).le hb).trans (Real.exp_le_exp.mpr he))
      ArithmeticFunction.vonMangoldt_nonneg
  · simp [oddWeight, oddCost, hn]

theorem runPowerError_exponential {j : ℕ} {h : ℝ} (hj : 4 ≤ j)
    (hw : 4 ≤ h / (j : ℝ)) :
    0 ≤ runPowerError j h ∧ runPowerError j h ≤
      (∑' n : ℕ, oddCost n) * Real.exp (-h/10 - 9*(h/j)/400) := by
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hh : 0 < h := by linarith [(le_div_iff₀ hjp).mp hw]
  have ht := summable_oddWeight h (by positivity : 0 < h / (j : ℝ))
  have hb := ht.tsum_le_tsum (tilted_odd hw h) (summable_oddCost.mul_right _)
  rw [tsum_mul_right] at hb
  rw [runPowerError_eq hj hh]
  refine ⟨div_nonneg (tsum_nonneg (oddWeight_nonneg _ _)) (runScale_pos _ _).le, ?_⟩
  rw [div_le_iff₀ (runScale_pos _ _), runScale, mul_assoc, ← Real.exp_add,
    show -h/10 - 9*(h/j)/400 + (h/2 + h/j/16) = 2*h/5 + h/j/25 by ring]
  exact hb

/-- An absolute cost independent of the slope and center. -/
def twoScaleCost : ℝ :=
  2*heatLeftCost + (∑' n : ℕ, oddCost n) + ∑' n : ℕ, runMajorant n

theorem twoScaleCost_nonneg : 0 ≤ twoScaleCost :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) heatLeftCost_nonneg)
    (tsum_nonneg oddCost_nonneg)) (tsum_nonneg fun _ => norm_nonneg _)

theorem twoScaleTrace_exponential {j : ℕ} {h : ℝ} (hj : 4 ≤ j)
    (hw : 4 ≤ h / (j : ℝ)) :
    |runReading j h - 1/2 - twoScaleTrace j h| ≤
      twoScaleCost * Real.exp (-h/10 - 9*(h/j)/400) := by
  have hjp : 0 < j := by omega
  have hp : 0 < (j : ℝ) := by positivity
  have hl := (le_div_iff₀ hp).mp hw
  have hh : 0 < h := by linarith
  have hd : ((2*j : ℕ) : ℝ) ≤ h/2 := by push_cast; linarith
  have hwh : h / (j : ℝ) ≤ h := div_le_self hh.le
    (by exact_mod_cast (show 1 ≤ j by omega))
  let u := -h/10 - 9*(h/j)/400
  have hb₁ : |runLeft j h / runScale j h| ≤ heatLeftCost * Real.exp u :=
    (runLeft_bound hjp (by linarith : (j : ℝ) ≤ h)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold u; linarith))
        heatLeftCost_nonneg)
  have hc := squareTraceFactor_bounds (j := j) hh.le
  have hcl := hc.2.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hb₂ : |squareTraceFactor j h *
      (runLeft (2*j) (h/2) / runScale (2*j) (h/2))| ≤ heatLeftCost * Real.exp u := by
    rw [abs_mul, abs_of_nonneg hc.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hcl).trans
      ((runLeft_bound (by omega) hd).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold u; linarith))
      heatLeftCost_nonneg
  have hb₃ := runPowerError_exponential hj hw
  have ht := runPrimeTail_bound hj hh
  have hmaj : 0 ≤ ∑' p : ℕ, runMajorant p := tsum_nonneg fun _ => norm_nonneg _
  have hs : 1 ≤ Real.sqrt (Real.pi * (h / j)) := by
    apply Real.one_le_sqrt.mpr
    nlinarith only [Real.pi_gt_three, hw]
  have hb₄ : |runPrimeTail j h / runScale j h| ≤
      (∑' n : ℕ, runMajorant n) * Real.exp u := by
    rw [abs_of_nonneg (div_nonneg ht.1 (runScale_pos _ _).le),
      div_le_iff₀ (runScale_pos _ _), runScale, mul_assoc, ← Real.exp_add]
    refine (ht.2.trans (div_le_self hmaj hs)).trans ?_
    exact le_mul_of_one_le_right hmaj (Real.one_le_exp_iff.mpr (by unfold u; linarith))
  rw [twoScaleTrace_identity hj hw]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_neg _).le.trans hb₁) hb₂))
    ((abs_of_nonneg hb₃.1).le.trans hb₃.2))) hb₄).trans ?_
  unfold twoScaleCost u
  exact le_of_eq (by ring)

#print axioms twoScaleTrace_identity
#print axioms twoScaleTrace_exponential

end RiemannResearch.Analysis.PrimeRuns
