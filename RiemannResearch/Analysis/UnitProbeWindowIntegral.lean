import RiemannResearch.Analysis.UnitProbeVoidAverage
import RiemannResearch.Analysis.SineWindowClustering
import RiemannResearch.Probability.SinePalmWindowLaw
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Ring

/-!
# Removing the normalization in finite sine void averages

Use the total mass identity for the normalization of a finite measure.
This avoids dividing by the length of an empty union of cells. The product
measure identity includes order zero, where the empty product is one.

Source: user-provided argument for the unit sine Fredholm target.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace RiemannResearch.Analysis.UnitProbe.VoidAverage
open RiemannResearch.Probability.OrderedPalm
open RiemannResearch.Analysis.DysonFourPoint

theorem window_isFinite (W : Window) : IsFiniteMeasure (volume.restrict W.carrier) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  obtain ⟨l, u, hw⟩ := W.bounded
  exact (measure_mono hw).trans_lt (measure_Icc_lt_top (μ := volume))

theorem window_mass_apply (W : Window) (s : Set ℝ) :
    (volume.restrict W.carrier) s = volume W.carrier * (W.uniform : Measure ℝ) s := by
  let μ : FiniteMeasure ℝ := ⟨volume.restrict W.carrier, window_isFinite W⟩
  have h := congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) (μ.self_eq_mass_mul_normalize s)
  simp only [ENNReal.coe_mul, FiniteMeasure.ennreal_mass,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h
  change (volume.restrict W.carrier) s =
    (volume.restrict W.carrier) univ * (W.uniform : Measure ℝ) s at h
  rwa [Measure.restrict_apply_univ] at h

theorem window_product_measure (W : Window) (k : ℕ) :
    Measure.pi (fun _ : Fin k => volume.restrict W.carrier) =
      (volume W.carrier) ^ k • Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ)) := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [window_mass_apply W, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The signed Fredholm term with unnormalized Lebesgue measure. -/
def windowTerm (W : Window) (k : ℕ) : ℝ :=
  ((-1 : ℝ)^k / k.factorial) *
    ∫ z, (sineGram z).det ∂Measure.pi (fun _ : Fin k => volume.restrict W.carrier)

theorem windowTerm_eq (W : Window) (k : ℕ) :
    windowTerm W k = (-W.length)^k / k.factorial * windowMean W.uniform k := by
  rw [windowTerm, window_product_measure, integral_smul_measure,
    ENNReal.toReal_pow, smul_eq_mul, windowMean]
  change (-1 : ℝ)^k / k.factorial * (W.length ^ k * _) = _
  rw [← neg_one_mul W.length, mul_pow]
  ring

theorem windowTerm_norm_le (W : Window) (k : ℕ) :
    ‖windowTerm W k‖ ≤ |W.length|^k / k.factorial := by
  have h : ‖windowMean W.uniform k‖ ≤ 1 := by
    let P := Measure.pi (fun _ : Fin k => (W.uniform : Measure ℝ))
    simpa [windowMean, P] using (norm_integral_le_of_norm_le (μ := P)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun z => norm_sineGram_det_le_one z))
  rw [windowTerm_eq, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) h).trans_eq ?_
  simp [Real.norm_eq_abs]

theorem windowTerm_summable_norm (W : Window) :
    Summable (fun k => ‖windowTerm W k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (windowTerm_norm_le W)
    (Real.summable_pow_div_factorial |W.length|)

theorem windowTerm_summable (W : Window) : Summable (windowTerm W) :=
  (windowTerm_summable_norm W).of_norm

theorem windowTerm_hasSum (W : Window) :
    HasSum (windowTerm W) (windowSeries W.uniform W.length) := by
  change HasSum (windowTerm W)
    (∑' k : ℕ, (-W.length)^k / k.factorial * windowMean W.uniform k)
  simp_rw [← windowTerm_eq]
  exact (windowTerm_summable W).hasSum

theorem windowSeries_eq (W : Window) :
    windowSeries W.uniform W.length = ∑' k, windowTerm W k :=
  (windowTerm_hasSum W).tsum_eq.symm

/-- On a common tuple space the dependence on the selected cells is
entirely in the indicator. -/
def windowMask (W : Window) (k : ℕ) : (Fin k → ℝ) → ℝ :=
  (univ.pi (fun _ : Fin k => W.carrier)).indicator (fun z => (sineGram z).det)

theorem windowMask_integrable (W : Window) (k : ℕ) :
    Integrable (windowMask W k) := by
  have h : Continuous (fun z : Fin k → ℝ => (sineGram z).det) := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Real.continuous_sinc.comp
      (continuous_const.mul ((continuous_apply i).sub (continuous_apply j)))
  have := window_isFinite W
  unfold windowMask
  rw [integrable_indicator_iff (MeasurableSet.univ_pi (fun _ => W.measurable))]
  unfold IntegrableOn
  change Integrable _ ((Measure.pi (fun _ : Fin k => (volume : Measure ℝ))).restrict _)
  rw [Measure.restrict_pi_pi]
  exact (integrable_const (1 : ℝ)).mono' h.aestronglyMeasurable
    (ae_of_all _ fun z => norm_sineGram_det_le_one z)

theorem windowTerm_indicator (W : Window) (k : ℕ) :
    windowTerm W k = ((-1 : ℝ)^k / k.factorial) * ∫ z, windowMask W k z := by
  unfold windowTerm windowMask
  rw [integral_indicator (MeasurableSet.univ_pi (fun _ => W.measurable)),
    ← Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure ℝ))
      (fun _ => W.carrier)]
  rfl

end RiemannResearch.Analysis.UnitProbe.VoidAverage

end
