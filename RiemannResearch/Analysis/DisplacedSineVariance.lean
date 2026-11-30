import RiemannResearch.Analysis.SineFourthCumulative
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pair density and number variance after independent displacements of the sine process

Independent fair displacements by ±1/2 give ordered-pair displacement differences
0, 1, -1 with masses 1/2, 1/4, 1/4. We work with their deterministic pair
densities and finite-window variance integrals. This supplies a counterexample
to identifying the distinct-height sine law from its leading logarithmic
number-variance coefficient alone. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace RiemannResearch.Analysis.DisplacedSine

private def hole (x : ℝ) := Real.sinc (Real.pi * x) ^ 2
private def overlap (R x : ℝ) := max (R - |x|) 0

/-- Density of ordered pairs after independent, symmetric half-unit displacements. -/
def displacedPairDensity (x : ℝ) : ℝ :=
  1 - (1/2 * hole x + 1/4 * hole (x-1) + 1/4 * hole (x+1))

theorem continuous_displacedPairDensity : Continuous displacedPairDensity := by
  unfold displacedPairDensity hole
  fun_prop

theorem displacedPairDensity_zero : displacedPairDensity 0 = 1/2 := by
  have h : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  norm_num [displacedPairDensity, hole, Real.sinc_neg, h]

/-- On a whole neighborhood of zero the two pair densities differ strictly. -/
theorem eventually_sine_lt_displacedPairDensity :
    ∀ᶠ x : ℝ in 𝓝 0, 1 - Real.sinc (Real.pi*x)^2 < displacedPairDensity x := by
  have hc : Continuous (fun x : ℝ => 1 - Real.sinc (Real.pi*x)^2) := by fun_prop
  apply hc.continuousAt.eventually_lt continuous_displacedPairDensity.continuousAt
  norm_num [displacedPairDensity_zero]

/-- Count variance from the second factorial density in a window of length R. -/
def countVariance (g : ℝ → ℝ) (R : ℝ) : ℝ :=
  R - ∫ x : ℝ, overlap R x * (1 - g x)

private theorem shifted_hole_mass (s : ℝ) : (∫ x : ℝ, hole (x+s)) = 1 := by
  rw [integral_add_right_eq_self hole s]
  exact GaussianGapTests.full_sincSq_pi

private theorem shifted_hole_integrable (s : ℝ) : Integrable (fun x : ℝ => hole (x+s)) := by
  by_contra hn
  have h := integral_undef hn
  rw [shifted_hole_mass] at h
  norm_num at h

private theorem weighted_integrable {R : ℝ} (hR : 0 ≤ R) (s t : ℝ) :
    Integrable (fun x : ℝ => overlap R (x+s) * hole (x+t)) := by
  apply ((shifted_hole_integrable t).const_mul R).mono'
  · unfold overlap hole
    fun_prop
  · apply ae_of_all _
    intro x
    have ho : 0 ≤ overlap R (x+s) := le_max_right _ _
    have hf : 0 ≤ hole (x+t) := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ho hf)]
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (abs_nonneg _)) hR) hf

private theorem overlap_distance (R x s : ℝ) :
    |overlap R (x-s) - overlap R x| ≤ |s| := by
  have h := abs_abs_sub_abs_le_abs_sub (x-s) x
  rw [show x-s-x = -s by ring, abs_neg] at h
  have hh := abs_le.mp h
  unfold overlap
  rcases le_total (R - |x-s|) 0 with h₁|h₁ <;>
    rcases le_total (R - |x|) 0 with h₂|h₂
  · rw [max_eq_right h₁, max_eq_right h₂, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right h₁, max_eq_left h₂]
    exact abs_le.mpr ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩
  · rw [max_eq_left h₁, max_eq_right h₂]
    exact abs_le.mpr ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩
  · rw [max_eq_left h₁, max_eq_left h₂]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Integral of the shifted sine deficit against the interval overlap. -/
def shiftedHoleMass (R s : ℝ) := ∫ x : ℝ, overlap R x * hole (x+s)

private theorem mass_diff {R : ℝ} (hR : 0 ≤ R) (s : ℝ) :
    |shiftedHoleMass R s - shiftedHoleMass R 0| ≤ |s| := by
  have he : shiftedHoleMass R s = ∫ x : ℝ, overlap R (x-s) * hole x := by
    unfold shiftedHoleMass
    rw [← integral_add_right_eq_self (fun x : ℝ => overlap R (x-s) * hole x) s]
    simp
  rw [he]
  unfold shiftedHoleMass
  simp only [add_zero]
  have h₁ : Integrable (fun x : ℝ => overlap R (x-s) * hole x) := by
    simpa only [sub_eq_add_neg, add_zero] using weighted_integrable hR (-s) 0
  have h₂ : Integrable (fun x : ℝ => overlap R x * hole x) := by
    simpa only [add_zero] using weighted_integrable hR 0 0
  rw [← integral_sub h₁ h₂, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x : ℝ, |s| * hole x := by
      apply norm_integral_le_of_norm_le
      · simpa only [add_zero] using (shifted_hole_integrable 0).const_mul |s|
      · apply ae_of_all _
        intro x
        rw [← sub_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ hole x from sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (overlap_distance R x s) (sq_nonneg _)
    _ = |s| := by
      rw [integral_const_mul,
        show (∫ x : ℝ, hole x) = 1 from GaussianGapTests.full_sincSq_pi, mul_one]

/-- Exact finite-width correction to the variance of the unperturbed sine density. -/
theorem displaced_variance_difference {R : ℝ} (hR : 0 ≤ R) :
    countVariance displacedPairDensity R -
      countVariance (fun x => 1 - Real.sinc (Real.pi*x)^2) R =
      (1/4) * ((shiftedHoleMass R 0 - shiftedHoleMass R (-1)) +
        (shiftedHoleMass R 0 - shiftedHoleMass R 1)) := by
  have hI (s : ℝ) : Integrable (fun x : ℝ => overlap R x * hole (x+s)) := by
    simpa only [add_zero] using weighted_integrable hR 0 s
  have decomp (x : ℝ) : overlap R x * (1 - displacedPairDensity x) =
      1/2*(overlap R x * hole (x+0)) + 1/4*(overlap R x * hole (x+(-1))) +
      1/4*(overlap R x * hole (x+1)) := by
    simp only [displacedPairDensity, sub_eq_add_neg, add_zero]
    ring
  unfold countVariance shiftedHoleMass
  simp_rw [decomp]
  have hsum : Integrable (fun x : ℝ =>
      1/2 * (overlap R x * hole (x+0)) + 1/4 * (overlap R x * hole (x+(-1)))) :=
    ((hI 0).const_mul (1/2)).add ((hI (-1)).const_mul (1/4))
  rw [integral_add hsum ((hI 1).const_mul (1/4)),
    integral_add ((hI 0).const_mul (1/2)) ((hI (-1)).const_mul (1/4))]
  simp_rw [integral_const_mul, sub_sub_cancel]
  simp only [hole, add_zero]
  ring

/-- A uniform bounded variance change, for all window lengths. -/
theorem displaced_variance_distance {R : ℝ} (hR : 0 ≤ R) :
    |countVariance displacedPairDensity R -
      countVariance (fun x => 1 - Real.sinc (Real.pi*x)^2) R| ≤ 1 / 2 := by
  rw [displaced_variance_difference hR, abs_mul, abs_of_pos (by norm_num : 0 < (1/4:ℝ))]
  have h₁ := mass_diff hR (-1)
  have h₂ := mass_diff hR 1
  rw [abs_sub_comm, abs_neg, abs_one] at h₁
  rw [abs_sub_comm, abs_one] at h₂
  have h := abs_add_le (shiftedHoleMass R 0 - shiftedHoleMass R (-1))
    (shiftedHoleMass R 0 - shiftedHoleMass R 1)
  linarith

end RiemannResearch.Analysis.DisplacedSine
