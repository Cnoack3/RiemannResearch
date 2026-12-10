import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.MontgomeryScaledHeightTests
import RiemannResearch.RH.SparseParetoMellinFredholm
import RiemannResearch.RH.MellinFrequencyRegularization
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix

/-!
# Sparse Mellin Fredholm quadrature on actual zeta occurrences

Give each analytic occurrence with positive ordinate at most `T` equal weight
and use the macroscopic coordinate `im ρ / T` on `(0,1]`. The real and
imaginary parts of each Gram entry are continuous height tests. Their limits
therefore follow from the actual Riemann--von Mangoldt normalization. The
signed determinant at parameter `w` tests the count generating function at
`z = 1 + w` on the operator side.

For the determinant quadrature method see F. Bornemann, Math. Comp. 79
(2010), Section 6, https://arxiv.org/abs/0804.2543. The occurrence measure
and the sparse Mellin features here are those of this project.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators ComplexConjugate

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
open RiemannResearch.Analysis.ActualZeroOrdinate
open RiemannResearch.Analysis.MontgomeryPositiveGap
open MellinFrequency
open ProbabilityTheory.ContinuousProjectionDPP (windowCompression)

/-- Normalized angular-frequency quadrature of one complex height test. -/
def quadrature (T : ℝ) (f : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ((Ncount 0 T : ℝ)⁻¹ •
    ∑ i : Copies T, f (copyOrdinate T i / T))

private theorem real_mean_tendsto (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun T : ℝ => (∑ i : Copies T, g (copyOrdinate T i / T)) / (Ncount 0 T : ℝ))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  have hD : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / unfoldedCutoff T) atTop (𝓝 1) :=
    tendsto_count_div_mainTerm
  have h := (scaledHeightTest_tendsto g hg).div hD one_ne_zero
  simp only [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hn
  have hU : unfoldedCutoff T ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (zero_lt_one.trans hT).ne' (Real.log_pos hT).ne')
      (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hnR : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [Pi.div_apply]
  field_simp [hU, hnR]

theorem quadrature_tendsto (f : ℝ → ℂ) (hf : Continuous f) :
    Tendsto (fun T => quadrature T f) atTop
      (𝓝 (∫ x in Ioc (0 : ℝ) 1, f x ∂frequencyMeasure)) := by
  have hr := real_mean_tendsto (fun x => (f x).re) (Complex.continuous_re.comp hf).continuousOn
  have hi := real_mean_tendsto (fun x => (f x).im) (Complex.continuous_im.comp hf).continuousOn
  have hfI : IntegrableOn f (Ioc (0 : ℝ) 1) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hmean : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ)⁻¹ •
      ∑ i : Copies T, f (copyOrdinate T i / T)) atTop
      (𝓝 (∫ x in Ioc (0 : ℝ) 1, f x)) := by
    let g (T : ℝ) := (Ncount 0 T : ℝ)⁻¹ • ∑ i : Copies T, f (copyOrdinate T i / T)
    let v := ∫ x in Ioc (0 : ℝ) 1, f x
    have hre : Tendsto (fun T => (g T).re) atTop (𝓝 v.re) := by
      have he : (∫ x in Ioc (0 : ℝ) 1, (f x).re) = v.re := integral_re hfI
      simpa only [g, Complex.smul_re, smul_eq_mul, Complex.re_sum, div_eq_inv_mul,
        intervalIntegral.integral_of_le zero_le_one, he] using hr
    have him : Tendsto (fun T => (g T).im) atTop (𝓝 v.im) := by
      have he : (∫ x in Ioc (0 : ℝ) 1, (f x).im) = v.im := integral_im hfI
      simpa only [g, Complex.smul_im, smul_eq_mul, Complex.im_sum, div_eq_inv_mul,
        intervalIntegral.integral_of_le zero_le_one, he] using hi
    have h := ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
    simpa only [Function.comp_def, Complex.re_add_im] using h
  rw [frequencyMeasure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  exact tendsto_const_nhds.smul hmean

/-- Empirical restricted Gram matrix. A weight of one counts all occurrences. -/
def occurrenceGram (N : ℕ) (T : ℝ) (a : ℂ → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (1 / (2 * Real.pi) : ℝ) • ((Ncount 0 T : ℝ)⁻¹ •
    ∑ c : Copies T, (a c.1.val : ℂ) *
      (conj (feature i.val (copyOrdinate T c / T)) * feature j.val (copyOrdinate T c / T)))

/-- The signed zero statistic at `w = -1` uses the determinant of one minus
the empirical Gram matrix. Every complex parameter uses the same sampling. -/
def occurrenceDet (N : ℕ) (T : ℝ) (w : ℂ) (a : ℂ → ℝ) : ℂ :=
  (1 + w • occurrenceGram N T a).det

theorem occurrenceGram_tendsto (N : ℕ) :
    Tendsto (fun T : ℝ => occurrenceGram N T 1) atTop
      (𝓝 (windowCompression frequencyMeasure (features N) (Ioc 0 1))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hc (k : ℕ) : Continuous (feature k) := modeFeature_continuous (index k)
  simpa only [occurrenceGram, Pi.one_apply, Complex.ofReal_one, one_mul,
    quadrature, features, windowCompression] using
    quadrature_tendsto (fun t => conj (feature i.val t) * feature j.val t)
      ((Complex.continuous_conj.comp (hc i.val)).mul (hc j.val))

theorem occurrenceDet_tendsto_prefix (N : ℕ) (w : ℂ) :
    Tendsto (fun T => occurrenceDet N T w 1) atTop
      (𝓝 (prefixPolynomial (Ioc 0 1) w N)) := by
  rw [← det_eq_prefixPolynomial]
  apply (continuous_id.matrix_det.tendsto _).comp
  exact
    (tendsto_const_nhds.add (tendsto_const_nhds.smul (occurrenceGram_tendsto N)))

theorem unitWindow_subset_box : Ioc (0 : ℝ) 1 ⊆ box 1 := by
  intro x hx
  change -((1 : ℕ) : ℝ) ≤ x ∧ x ≤ ((1 : ℕ) : ℝ)
  exact ⟨(by norm_num : -((1 : ℕ) : ℝ) ≤ 0).trans hx.1.le, by simpa using hx.2⟩

end RiemannResearch.RH.Pareto.SparseMellin.ZeroQuadrature
