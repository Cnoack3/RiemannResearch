import RiemannResearch.Analysis.RunOddSummable
import RiemannResearch.Analysis.RunSquare
import RiemannResearch.Analysis.RunTransfer

/-!
# Removing every higher power with a fixed summable cost

The tilt 2/5 lies strictly between 1/3 and 1/2. The first inequality
makes the cost summable. The second lets us absorb the tilted Gaussian
into the square scale even before using its square-root denominator.
-/

noncomputable section
open Filter
open scoped Topology ArithmeticFunction

namespace RiemannResearch.Analysis.PrimeRuns
open GaussianPrimePowerTest

private theorem odd_weight_bound {j : ℕ} {h : ℝ} (hj : 4 ≤ j) (hh : 0 < h)
    (n : ℕ) :
    oddWeight h (h / j) n ≤ oddCost n * ((Real.sqrt (Real.pi * (h / j)))⁻¹ * runScale j h) := by
  classical
  have hjp : 0 < j := by omega
  have ha : 0 < h / (j : ℝ) := by positivity
  by_cases hn : oddSupport n
  · have he (x a : ℝ) (hp : 0 < a) :
        -((x - h)^2) / a ≤ -(2/5 * x) + (h/2 + a/16) := by
      rw [div_le_iff₀ hp]
      nlinarith only [sq_nonneg (x - h - a/5), mul_pos hh hp, sq_nonneg a]
    rw [oddWeight, if_pos hn, oddCost, if_pos hn, heatWeight, runScale,
      div_eq_mul_inv (Real.exp _), mul_assoc (Λ n : ℝ), mul_comm _ (Real.exp (h / 2 + _)),
      ← mul_assoc (Real.exp _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (he _ _ ha)) (by positivity))
      ArithmeticFunction.vonMangoldt_nonneg
  · simp [oddWeight, oddCost, hn]

theorem runPowerError_bound {j : ℕ} {h : ℝ} (hj : 4 ≤ j) (hh : 0 < h) :
    0 ≤ runPowerError j h ∧ runPowerError j h ≤
      (∑' n : ℕ, oddCost n) / Real.sqrt (Real.pi * (h / j)) := by
  have hjp : 0 < j := by omega
  have ht := summable_oddWeight h (by positivity : 0 < h / (j : ℝ))
  rw [runPowerError_eq hj hh]
  refine ⟨div_nonneg (tsum_nonneg (oddWeight_nonneg _ _)) (runScale_pos _ _).le, ?_⟩
  rw [div_le_iff₀ (runScale_pos _ _), div_eq_mul_inv (∑' n : ℕ, oddCost n), mul_assoc, ← tsum_mul_right]
  exact ht.tsum_le_tsum (odd_weight_bound hj hh) (summable_oddCost.mul_right _)

/-- This part is uniform even when the slope changes with the center. -/
theorem runPowerError_vanishes {ι : Type*} {l : Filter ι} {j : ι → ℕ} {h : ι → ℝ}
    (hj : ∀ᶠ n in l, 4 ≤ j n) (hh : ∀ᶠ n in l, 0 < h n)
    (hw : Tendsto (fun n => h n / (j n : ℝ)) l atTop) :
    Tendsto (fun n => runPowerError (j n) (h n)) l (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (hw.const_mul_atTop Real.pi_pos)
  refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := ∑' n : ℕ, oddCost n)).div_atTop hs)
  · filter_upwards [hj, hh] with n h₁ h₂
    exact (runPowerError_bound h₁ h₂).1
  · filter_upwards [hj, hh] with n h₁ h₂
    exact (runPowerError_bound h₁ h₂).2

def FixedContour : Prop :=
  ∀ j : ℕ, 4 ≤ j → Tendsto (fun t => runContourError j t (runTrace j t)) atTop (𝓝 0)

theorem fixedComparison_of_contour (hc : FixedContour) : FixedComparison runReading := by
  refine runReading_comparison_of_contour_and_powers hc ?_
  intro j hj
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  apply runPowerError_vanishes (j := fun _ => j) (h := id)
    (Eventually.of_forall fun _ => hj) (eventually_gt_atTop 0)
  simp only [div_eq_mul_inv]
  exact tendsto_id.atTop_mul_const (inv_pos.mpr hjp)

#print axioms runPowerError_vanishes
#print axioms fixedComparison_of_contour

end RiemannResearch.Analysis.PrimeRuns
