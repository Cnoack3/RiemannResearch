import RiemannResearch.RH.SparseParetoArithmeticCore
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.ENNReal.BigOperators

/-! # Factorial correlation measures of the weighted Pareto kernel

Source: the arithmetic-core paper, Section 3. Each row and column contributes
one envelope factor. The finite product of squared norms is precisely the
change of measure on tuples, including tuples with repeated coordinates.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators

namespace RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
open MellinFrequency

private theorem lintegral_weight_prod (n : ℕ) (m : Fin n → Measure ℝ) [∀ i, SigmaFinite (m i)] :
    (∫⁻ x : Fin n → ℝ, ∏ i, weight (x i) ∂(Measure.pi m)) = ∏ i, ∫⁻ t, weight t ∂(m i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ∫⁻ x : ℝ × (Fin n → ℝ), weight x.1 * ∏ i, weight (x.2 i)
          ∂((m 0).prod (Measure.pi (fun i => m i.succ))) := by
        rw [← ((measurePreserving_piFinSuccAbove m 0).symm).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _)]
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ t, weight t ∂m 0) * ∏ i : Fin n, ∫⁻ t, weight t ∂m i.succ := by
        rw [← ih (fun i => m i.succ)]
        apply lintegral_prod_mul (μ := m 0) (ν := Measure.pi (fun i => m i.succ))
          (g := fun y : Fin n → ℝ => ∏ i, weight (y i)) measurable_weight.aemeasurable
        exact (Finset.measurable_prod _ fun i _ =>
          measurable_weight.comp (measurable_pi_apply i)).aemeasurable
      _ = _ := (Fin.prod_univ_succ (fun i => ∫⁻ t, weight t ∂m i)).symm

def tupleWeight {q : ℕ} (x : Fin q → ℝ) : ℝ≥0∞ := ∏ i, weight (x i)

theorem measurable_tupleWeight (q : ℕ) : Measurable (@tupleWeight q) :=
  Finset.measurable_prod _ fun i _ => measurable_weight.comp (measurable_pi_apply i)

theorem core_product_measure (q : ℕ) : Measure.pi (fun _ : Fin q => coreMeasure) =
    (Measure.pi (fun _ : Fin q => frequencyMeasure)).withDensity tupleWeight := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  change (∫⁻ x, ∏ i, weight (x i) ∂Measure.pi (fun i => frequencyMeasure.restrict (s i))) = _
  rw [lintegral_weight_prod]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply weight (hs i)).symm

private def density {q : ℕ} (K : ℝ → ℝ → ℂ) (x : Fin q → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Matrix.of (fun i j => K (x i) (x j))).det.re)

private theorem density_eq {q : ℕ} (x : Fin q → ℝ) (hx : ∀ i, CoreGood (x i)) :
    density sparseKernel x = tupleWeight x * density coreKernel x := by
  have he : (∏ i, zetaEnvelope (x i)) * (∏ i, star (zetaEnvelope (x i))) =
      ((∏ i, ‖zetaEnvelope (x i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [Complex.ofReal_pow]
    exact Complex.mul_conj' _
  have hp : 0 ≤ ∏ i, ‖zetaEnvelope (x i)‖ ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
  unfold density
  rw [tuple_det_factor q x hx, he, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ENNReal.ofReal_mul hp,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _), tupleWeight, weight]

/-- Equality of the determinant-density measures on the full tuple space. -/
theorem correlationMeasures : CorrelationMeasureTarget := by
  intro q
  let m := Measure.pi (fun _ : Fin q => frequencyMeasure)
  have hall : ∀ᵐ x ∂m, ∀ i, CoreGood (x i) := by
    apply ae_all_iff.2
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin q => frequencyMeasure)
      (i := i)).eventually coreGood_ae_base
  have hfinite : ∀ x : Fin q → ℝ, tupleWeight x < ⊤ := by
    intro x
    exact ENNReal.prod_lt_top fun i _ => ENNReal.ofReal_lt_top
  change (Measure.pi (fun _ : Fin q => coreMeasure)).withDensity (density coreKernel) =
    m.withDensity (density sparseKernel)
  rw [core_product_measure]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable m (measurable_tupleWeight q)
      _ hs (Eventually.of_forall hfinite)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hall] with x hx
  exact (density_eq x hx).symm

end RiemannResearch.RH.Pareto.SparseMellin.ArithmeticCore
