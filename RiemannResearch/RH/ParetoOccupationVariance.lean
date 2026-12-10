import RiemannResearch.RH.ParetoOccupationCorrelations
import Mathlib.Probability.Moments.Variance

/-! # Count variance for the actual continuum Mellin occupation law

Both integrals are taken against the original angular measure on the
window. The formula holds for every summable occupation schedule, including
those with infinitely many occupied-mode probabilities strictly between zero and one.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RiemannResearch.RH.Pareto.OccupationLaw
open MellinFrequency RiemannResearch.Probability.FiniteSelection

def integratedCorrelation (b : Schedule) (B : Set ℝ) (k : ℕ) : ℝ :=
  (∫ x, densityAt b k x ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B)).re

theorem choose_integrable (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (k : ℕ) :
    Integrable (fun c => ((count B c).choose k : ℝ)) (continuum b) := by
  have hm := (measurable_of_countable (fun n : ℕ => (n.choose k : ℝ))).comp (measurable_count hB)
  apply (pgf_integrable b hB (2:ℂ)).norm.mono' hm.aestronglyMeasurable
  filter_upwards [] with c
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_pow]
  norm_num
  exact_mod_cast Nat.choose_le_two_pow (count B c) k

private theorem real_count_sq (n : ℕ) : (n:ℝ)^2 = n + 2 * (n.choose 2 : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 = 1+1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

theorem continuum_count_memLp_two (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) :
    MemLp (fun c => (count B c : ℝ)) 2 (continuum b) := by
  have hm := (measurable_of_countable ((↑) : ℕ → ℝ)).comp (measurable_count hB)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  have h₁ : Integrable (fun c => (count B c : ℝ)) (continuum b) := by
    simpa only [Nat.choose_one_right] using choose_integrable b hB 1
  change Integrable (fun c => ‖(count B c : ℝ)‖^2) (continuum b)
  simp_rw [Real.norm_eq_abs, sq_abs, real_count_sq]
  exact h₁.add ((choose_integrable b hB 2).const_mul 2)

theorem mean_choose_window (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) (k : ℕ) :
    (∫ c, ((count B c).choose k : ℝ) ∂continuum b) = integratedCorrelation b B k / k.factorial := by
  have he := congrArg Complex.re (factorial_window_kernel b hB k)
  have hI : (∫ c, ((count B c).choose k : ℂ) ∂continuum b) =
      Complex.ofReal (∫ c, ((count B c).choose k : ℝ) ∂continuum b) := by
    calc
      _ = ∫ c, Complex.ofReal (((count B c).choose k : ℝ)) ∂continuum b := by
        apply integral_congr_ae
        exact ae_of_all _ fun c => (Complex.ofReal_natCast ((count B c).choose k)).symm
      _ = _ := integral_ofReal
  calc
    _ = (∫ c, ((count B c).choose k : ℂ) ∂continuum b).re := by rw [hI,Complex.ofReal_re]
    _ = ((∫ x, densityAt b k x ∂(Measure.pi fun _ : Fin k => frequencyMeasure.restrict B)) /
          (k.factorial : ℂ)).re := he
    _ = _ := by
      change ((_ : ℂ) / ((k.factorial : ℝ) : ℂ)).re = _
      rw [Complex.div_ofReal_re]
      rfl

/-- First intensity plus the integrated second determinant, less squared
first intensity, is the variance of the count under the constructed law. -/
theorem count_variance_correlations (b : Schedule) {B : Set ℝ} (hB : MeasurableSet B) :
    variance (fun c => (count B c : ℝ)) (continuum b) =
      integratedCorrelation b B 1 + integratedCorrelation b B 2 - (integratedCorrelation b B 1)^2 := by
  have h₁ : Integrable (fun c => (count B c : ℝ)) (continuum b) := by
    simpa only [Nat.choose_one_right] using choose_integrable b hB 1
  have e₁ := mean_choose_window b hB 1
  have e₂ := mean_choose_window b hB 2
  norm_num at e₁ e₂
  rw [variance_eq_sub (continuum_count_memLp_two b hB)]
  change (∫ c, (count B c : ℝ)^2 ∂continuum b) - (∫ c, (count B c : ℝ) ∂continuum b)^2 = _
  simp_rw [real_count_sq]
  rw [integral_add h₁ ((choose_integrable b hB 2).const_mul 2), integral_const_mul, e₁, e₂]
  ring

end RiemannResearch.RH.Pareto.OccupationLaw
