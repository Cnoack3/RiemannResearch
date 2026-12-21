import RiemannResearch.Analysis.PrimeDeterminantDilation
import RiemannResearch.Analysis.PrimeGramCurvature
import RiemannResearch.Analysis.PrimeOnlySineKernel
import RiemannResearch.Analysis.PalmDilation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean absolute determinant error integrated over every dilation

Source: the user's first-gap question. We allow any nonnegative integrable
gap law, depending on the prime cutoff and possibly charging zero. The first
moment is the only cost of averaging.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.PrimeDeterminantDilation
open PrimeGramCurvature MontgomeryPrimeTrace PalmDilation

/-- Signed error before expectation, with the inverse-square dilation weight. -/
def residual (T y q : ℝ) := rawDet T (y*q) / q^2 - defect y q

/-- Weighted mean determinant with its true diagonal. -/
def primeProfile (T : ℝ) (μ : Measure ℝ) (q : ℝ) :=
  (∫ y, rawDet T (y*q) ∂μ) / q^2

private theorem residual_measurable (T : ℝ) : Measurable (Function.uncurry (residual T)) := by
  have hc : Continuous (rawDet T) := by
    unfold rawDet diagSq primeOnlyKernel centeredLogPhase
    fun_prop
  unfold Function.uncurry residual defect sample
  fun_prop

private theorem residual_estimate {T A B : ℝ} (_hl : 0 < Real.log T)
    (hb : ∀ h : ℝ, 0 ≤ h → |rawDet T h - shape h| ≤
      A / Real.log T * shape h + B * shape (h / Real.log T))
    {y : ℝ} (hy : 0 ≤ y) {q : ℝ} (hq : 0 < q) :
    ‖residual T y q‖ ≤ A / Real.log T * defect y q + B * defect (y / Real.log T) q := by
  rw [Real.norm_eq_abs, residual, defect, defect, ← sub_div, abs_div,
    abs_of_nonneg (sq_nonneg q), ← mul_div_assoc, ← mul_div_assoc B, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h := hb (y*q) (mul_nonneg hy hq.le)
  rw [show y*q / Real.log T = y / Real.log T * q by ring] at h
  exact h

private theorem row_mass {y : ℝ} (hy : 0 ≤ y) :
    (Real.pi^2/3) * y = ∫ q in Ioi (0:ℝ), ‖defect y q‖ := by
  rw [← defect_mass hy]
  apply integral_congr_ae
  exact ae_of_all _ fun q => (Real.norm_of_nonneg (defect_nonneg y q)).symm

private theorem lift_rows {μ : Measure ℝ} (K : ℝ → ℝ → ℝ)
    (hc : Measurable (Function.uncurry K)) (m : ℝ → ℝ) (hi : Integrable m μ)
    (hk : ∀ᵐ y ∂μ, Integrable (K y) (volume.restrict (Ioi 0)))
    (he : ∀ᵐ y ∂μ, m y = ∫ q in Ioi (0:ℝ), ‖K y q‖) :
    Integrable (Function.uncurry K) (μ.prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  exact ⟨hk, hi.congr he⟩

private theorem compose_integrable {μ : Measure ℝ} (f : ℝ → ℝ)
    (hf : Measurable f) (hp : ∀ᵐ y ∂μ, 0 ≤ f y) (hi : Integrable f μ) :
    Integrable (Function.uncurry (fun y => defect (f y)))
      (μ.prod (volume.restrict (Ioi 0))) := by
  have hc : Measurable (Function.uncurry (fun y => defect (f y))) := by
    unfold Function.uncurry defect sample
    fun_prop
  have hk : ∀ᵐ y ∂μ, Integrable (defect (f y)) (volume.restrict (Ioi 0)) :=
    hp.mono fun y hy => defect_integrable (y := f y) hy
  exact lift_rows (fun y => defect (f y)) hc (fun y => Real.pi^2/3 * f y)
    (hi.const_mul (Real.pi^2/3)) hk (hp.mono fun y hy => row_mass (y := f y) hy)

private theorem residual_integral {T A B : ℝ} (hl : 0 < Real.log T)
    (hb : ∀ h : ℝ, 0 ≤ h → |rawDet T h - shape h| ≤
      A / Real.log T * shape h + B * shape (h / Real.log T))
    {μ : ProbabilityMeasure ℝ} (hm : Valid μ) :
    Integrable (Function.uncurry (residual T))
      ((μ : Measure ℝ).prod (volume.restrict (Ioi 0))) ∧
    (∫ q in Ioi (0:ℝ), ∫ y : ℝ, ‖residual T y q‖ ∂μ) ≤
      ((A+B)*(Real.pi^2/3)) / Real.log T * ∫ y : ℝ, y ∂μ := by
  have hi := compose_integrable (μ := (μ : Measure ℝ)) id measurable_id hm.1 hm.2
  have hi' := compose_integrable (μ := (μ : Measure ℝ)) (fun y => y / Real.log T)
    (by fun_prop) (hm.1.mono fun y hy => div_nonneg hy hl.le) (hm.2.div_const _)
  have hprod : Integrable (Function.uncurry (residual T))
      ((μ : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    apply ((hi.const_mul (A / Real.log T)).add
      (hi'.const_mul B)).mono' (residual_measurable T).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm.1,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi))] with p hp hq
    exact residual_estimate hl hb (y := p.1) hp (q := p.2) hq
  refine ⟨hprod, ?_⟩
  rw [← integral_integral_swap (f := fun y q => ‖residual T y q‖) hprod.norm, ← integral_const_mul]
  apply integral_mono_ae hprod.integral_norm_prod_left (hm.2.const_mul _)
  filter_upwards [hm.1, hprod.prod_right_ae] with y hy hi'
  have hi₁ := (defect_integrable hy).const_mul (A / Real.log T)
  have hi₂ := (defect_integrable (div_nonneg hy hl.le)).const_mul B
  apply (integral_mono_ae hi'.norm (hi₁.add hi₂) ?_).trans
  · simp only [Pi.add_apply, id_eq]
    rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul,
      defect_mass hy, defect_mass (div_nonneg hy hl.le)]
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with q hq
    exact residual_estimate hl hb hy hq

/-- The same rate even with the absolute value inside the expectation. -/
theorem integrated_absolute_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ μ : ProbabilityMeasure ℝ, Valid μ →
      Integrable (Function.uncurry (residual T))
        ((μ : Measure ℝ).prod (volume.restrict (Ioi 0))) ∧
      (∫ q in Ioi (0:ℝ), ∫ y : ℝ, ‖residual T y q‖ ∂μ) ≤
        C / Real.log T * ∫ y : ℝ, y ∂μ := by
  obtain ⟨A,B,hA,hB,h⟩ := two_scale_bound
  refine ⟨(A+B)*(Real.pi^2/3), by positivity, ?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T hb ht μ hm
  exact residual_integral (Real.log_pos ht) hb hm

/-- All positive dilations at once. The bound is uniform in the entire law
and uses no second moment, gap lower bound or hypothesis about zeros. -/
theorem integrated_error :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ μ : ProbabilityMeasure ℝ, Valid μ →
      IntegrableOn (primeProfile T μ) (Ioi 0) ∧
      (∫ q in Ioi (0:ℝ), |primeProfile T μ q - weighted μ q|) ≤
        C / Real.log T * ∫ y : ℝ, y ∂μ := by
  obtain ⟨C,hC,h⟩ := integrated_absolute_error
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T ht μ hm
  obtain ⟨hi,hb'⟩ := ht μ hm
  have heq : (fun q => ∫ y : ℝ, residual T y q ∂μ) =ᵐ[volume.restrict (Ioi 0)]
      (fun q => primeProfile T μ q - weighted μ q) := by
    filter_upwards [hi.prod_left_ae] with q hq
    have hd : Integrable (fun y => defect y q) (μ : Measure ℝ) :=
      ((integrable_const (1:ℝ)).sub (sample_integrable q)).div_const _
    have ha : Integrable (fun y => rawDet T (y*q) / q^2) (μ : Measure ℝ) := by
      apply (hq.add hd).congr
      filter_upwards with y
      exact sub_add_cancel _ _
    change (∫ y, rawDet T (y*q)/q^2 - defect y q ∂μ) = _
    rw [integral_sub ha hd, integral_div, primeProfile, weighted_eq]
  have he : Integrable (fun q => primeProfile T μ q - weighted μ q)
      (volume.restrict (Ioi 0)) := hi.integral_prod_right.congr heq
  have hp : Integrable (primeProfile T μ) (volume.restrict (Ioi 0)) := by
    apply (he.add (weighted_integrable hm.1 hm.2)).congr
    exact ae_of_all _ fun _ => sub_add_cancel _ _
  refine ⟨hp, le_trans ?_ hb'⟩
  apply integral_mono_ae he.abs hi.integral_norm_prod_right
  filter_upwards [heq] with q hq
  change |primeProfile T μ q - weighted μ q| ≤ _
  change (∫ y : ℝ, residual T y q ∂μ) = primeProfile T μ q - weighted μ q at hq
  rw [← hq, ← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

open Lean in
run_cmd do
  for decl in [``integrated_absolute_error, ``integrated_error] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.PrimeDeterminantDilation
