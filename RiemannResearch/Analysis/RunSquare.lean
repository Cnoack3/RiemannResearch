import RiemannResearch.Analysis.RunPrimeReading
import RiemannResearch.Analysis.RunSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The square estimate follows from the contour estimate at twice the slope

At center h/2 and slope 2j the main term is exactly the original
normalization. The ratio of the two normalizations is
exp(-h/4 - 3(h/j)/64). Its first factor handles the entire doubled-slope
trace, even if zeros approach the right boundary of the critical strip.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open ActualZeroOrdinate MontgomeryFormFactor PrimePhasePassage.SharedArray

private theorem square_algebra (u a x y : ℝ) (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    (u / a - 1) / 2 = -(x / 2) * (y * ((a - u) / (x * y * a))) := by
  field_simp
  ring

/-- Exact identity for any proposed trace at the half center. -/
theorem runSquareError_identity {j : ℕ} (hj : 4 ≤ j) (h z : ℝ) :
    runSquareError j h =
      -(Real.exp (-(3 * (h / j) / 64)) / 2) *
        (Real.exp (-(h / 2 * (1 / 2))) * runContourError (2*j) (h / 2) z +
         Real.exp (-(h / 2 * (1 / 2))) * z) := by
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hw : h / 2 / ((2*j : ℕ) : ℝ) = h / (j : ℝ) / 4 := by
    push_cast
    field_simp
    <;> ring
  have hm : runMain (2*j) (h / 2) = runScale j h := by
    rw [runMain, runScale, hw]
    congr 1
    ring
  have hs : runScale (2*j) (h / 2) =
      Real.exp (-(3 * (h / j) / 64)) * Real.exp (-(h / 2 * (1 / 2))) * runScale j h := by
    unfold runScale
    rw [hw, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [runSquareError, ← mul_add, runContourError, sub_add_cancel, hm, hw, hs]
  exact square_algebra _ _ _ _ (runScale_pos _ _) (Real.exp_pos _) (Real.exp_pos _)

private theorem displacement_half : maximalDisplacement ≤ 1 / 2 := by
  apply csSup_le (show positiveDisplacements.Nonempty from ⟨0, Or.inl rfl⟩)
  rintro _ (rfl | ⟨T, z, hz, rfl⟩)
  · norm_num
  · obtain ⟨⟨_, hl, hr⟩, _, _⟩ := mem_cutoff.mp hz
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Only the doubled slope is required for a given j. No RH input or
uniformity in the slope is needed. -/
theorem runSquareError_of_double {j : ℕ} (hj : 4 ≤ j)
    (hc : Tendsto (fun t => runContourError (2*j) t (runTrace (2*j) t)) atTop (𝓝 0)) :
    Tendsto (runSquareError j) atTop (𝓝 0) := by
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have ht : Tendsto (fun h : ℝ => h / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hv : Tendsto (fun h : ℝ => h / (j : ℝ)) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_id.atTop_mul_const (inv_pos.mpr hjp)
  have hw : Tendsto (fun h : ℝ => 3 * (h / (j : ℝ)) / 64) atTop atTop := by
    simp only [div_eq_mul_inv] at hv ⊢
    exact (hv.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_mul_const
      (by norm_num : (0 : ℝ) < 64⁻¹)
  have hy := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
  have hx := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hw).div_const 2
  have hz := (runTrace_small (by omega : 4 ≤ 2*j) displacement_half).comp ht
  have hr := hx.neg.mul ((hy.mul (hc.comp ht)).add hz)
  simp only [zero_div, neg_zero, zero_mul, add_zero] at hr
  apply hr.congr'
  exact Eventually.of_forall fun h => (runSquareError_identity hj h (runTrace (2*j) (h/2))).symm

/-- Two analytic inputs suffice at all fixed slopes. The prime cutoff
and the square correction require no further hypotheses. -/
theorem runReading_comparison_of_contour_and_powers
    (hc : ∀ j : ℕ, 4 ≤ j →
      Tendsto (fun t => runContourError j t (runTrace j t)) atTop (𝓝 0))
    (hp : ∀ j : ℕ, 4 ≤ j → Tendsto (runPowerError j) atTop (𝓝 0))
    (j : ℕ) (hj : 4 ≤ j) :
    Tendsto (fun t => runReading j t - runTrace j t) atTop (𝓝 (1 / 2)) :=
  runReading_fixed_comparison hj (runTrace j) (hc j hj)
    (runSquareError_of_double hj (hc (2*j) (by omega))) (hp j hj)

#print axioms runSquareError_identity
#print axioms runSquareError_of_double
#print axioms runReading_comparison_of_contour_and_powers

end RiemannResearch.Analysis.PrimeRuns
