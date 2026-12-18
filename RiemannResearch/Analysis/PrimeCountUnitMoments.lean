import RiemannResearch.Analysis.PrimeCountEndpoint
import RiemannResearch.Analysis.PrimeCountRounding
import RiemannResearch.Analysis.CountingTail
import RiemannResearch.Analysis.PrimeCountSignedTest
import RiemannResearch.Analysis.MontgomeryTransitionFrequency
import RiemannResearch.Analysis.MontgomerySharpWeilSeparator
import RiemannResearch.Analysis.MontgomeryGaussianSmoothing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The two unit moments from the positive-cutoff estimate

The only form-factor input is the existing BGSTBPositiveCutoffEstimate
(arXiv:2501.14545, §3). Under RH the complex and real energies coincide.
We retain the shrinking exponential spike when integrating both tests.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.CountRounding
open CountingTail MontgomeryFormFactor MontgomeryHorizontalTransfer
  MontgomeryHorizontalBessel MontgomeryGaussianSmoothing

private def model (l x : ℝ) := Real.exp (-2*l*x)*l+x

private theorem exp_deriv (l x : ℝ) :
    HasDerivAt (fun y => Real.exp (-2*l*y)) (Real.exp (-2*l*x)*(-2*l)) x := by
  have h : HasDerivAt (fun y => -2*l*y) (-2*l) x := by
    simpa using (hasDerivAt_id x).const_mul (-2*l)
  exact h.exp

private theorem first_model {l : ℝ} (hl : 0 < l) :
    (∫ x in (0:ℝ)..1, x * model l x) =
      1/3 - Real.exp (-2*l)/2 + (1-Real.exp (-2*l))/(4*l) := by
  let f := fun x : ℝ => x^3/3 - (x/2+1/(4*l))*Real.exp (-2*l*x)
  have h (x : ℝ) : HasDerivAt f (x * model l x) x := by
    have h1 := hasDerivAt_id x
    have hh := ((h1.pow 3).div_const 3).sub
      (((h1.div_const 2).add_const (1/(4*l))).mul (exp_deriv l x))
    unfold model f
    convert hh using 1 <;> first | rfl | (simp only [id_eq]; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f) (fun x _ => h x)
      (Continuous.intervalIntegrable (by unfold model; fun_prop) _ _)]
  simp only [f, mul_zero, mul_one, Real.exp_zero]
  ring

private theorem total_model (l : ℝ) :
    (∫ x in (0:ℝ)..1, model l x) = 1 - Real.exp (-2*l)/2 := by
  let f := fun x : ℝ => x^2/2 - Real.exp (-2*l*x)/2
  have h (x : ℝ) : HasDerivAt f (model l x) x := by
    have hh := (((hasDerivAt_id x).pow 2).div_const 2).sub ((exp_deriv l x).div_const 2)
    unfold model f
    convert hh using 1 <;> first | rfl | (simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f) (fun x _ => h x)
      (Continuous.intervalIntegrable (by unfold model; fun_prop) _ _)]
  simp only [f, mul_zero, mul_one, Real.exp_zero]
  ring

private theorem model_deviation (hrh : RiemannHypothesis)
    (hp : BGSTBPositiveCutoffEstimate)
    (w : ℝ → ℝ) (hw : Continuous w) (hw' : ∀ x ∈ Icc (0:ℝ) 1, |w x| ≤ 1) :
    Tendsto (fun T =>
      (∫ x in (0:ℝ)..1, w x * formFactor T x) -
      (∫ x in (0:ℝ)..1, w x * model (Real.log T) x)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := sharpFormFactor_bound_of_bgstb hp
  have hz : Tendsto (fun T => C * (1/(2*Real.log T) + 1/Real.sqrt (Real.log T)))
      atTop (𝓝 0) := by
    have ha := tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop
      (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
    have hb := tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    simpa only [zero_add, mul_zero, Function.comp_def] using (ha.add hb).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T hh ht
  let l := Real.log T
  have hl : 0 < l := Real.log_pos ht
  let e (x : ℝ) := Real.exp (-2*l*x)
  have he : Continuous e := by unfold e; fun_prop
  have hei : (∫ x in (0:ℝ)..1, e x) ≤ 1/(2*l) := by
    have hd (x : ℝ) : HasDerivAt (fun y => -e y/(2*l)) (e x) x := by
      unfold e
      convert (exp_deriv l x).neg.div_const (2*l) using 1 <;> first | rfl | field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (he.intervalIntegrable 0 1)]
    have h0 : e 0 = 1 := by simp [e]
    have h1 : 0 ≤ e 1 := (Real.exp_pos _).le
    rw [h0,neg_div,neg_div]
    linarith [div_nonneg h1 (by positivity : 0 ≤ 2*l)]
  have hf : Continuous (fun x => w x * formFactor T x) := hw.mul (continuous_formFactor T)
  have hm : Continuous (fun x => w x * model (Real.log T) x) := by unfold model; fun_prop
  rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hm.intervalIntegrable _ _)]
  let b := fun x => C*(e x+1/Real.sqrt l)
  have hb : Continuous b := by unfold b; fun_prop
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one
      ((hf.sub hm).abs.intervalIntegrable _ _) (hb.intervalIntegrable 0 1) ?_).trans ?_)
  · intro x hx
    change |w x * formFactor T x - w x * model l x| ≤ b x
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hw' x hx)).trans ?_
    have h0 := hh x hx
    dsimp only [sharpFormFactor] at h0
    rw [sharpIntegral_eq_rawIntegral_of_riemannHypothesis hrh, ← formFactor_eq_rawIntegral,
      show -2*(x*Real.log T) = -2*l*x by unfold l; ring] at h0
    exact h0
  · unfold b
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (he.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add hei le_rfl) hC

theorem unit_of_cutoff (hrh : RiemannHypothesis) (hp : BGSTBPositiveCutoffEstimate) :
    UnitMoments := by
  have he : Tendsto (fun T => Real.exp (-2*Real.log T)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    simpa only [Function.comp_def, neg_mul] using h
  have htot : Tendsto (fun T => ∫ x in (0:ℝ)..1, model (Real.log T) x) atTop (𝓝 1) := by
    simp_rw [total_model]
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (he.div_const 2)
  have hfirst : Tendsto (fun T => ∫ x in (0:ℝ)..1, x * model (Real.log T) x)
      atTop (𝓝 (1/3)) := by
    have h1 := ((tendsto_const_nhds (x:=(1:ℝ))).sub he).div_atTop
      (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4))
    have hf := ((tendsto_const_nhds (x:=(1/3:ℝ))).sub (he.div_const 2)).add h1
    simp only [zero_div,sub_zero,add_zero] at hf
    apply hf.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    exact (first_model (Real.log_pos hT)).symm
  have h1 := model_deviation hrh hp (fun _ => 1) continuous_const (by simp)
  simp only [one_mul] at h1
  have h2 := model_deviation hrh hp (fun x => x) continuous_id
    (fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hs := h1.add htot
  have hr := h2.add hfirst
  simp only [sub_add_cancel,zero_add] at hs hr
  refine ⟨?_,?_⟩
  · have h := (hs.sub hr).const_mul 2
    norm_num at h
    refine h.congr' (Eventually.of_forall fun T => ?_)
    dsimp only
    rw [tent_zero,left]
    have hc := continuous_formFactor T
    simp only [zero_add, sub_mul, one_mul]
    have hc2 : Continuous (fun x => x * formFactor T x) := continuous_id.mul hc
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
       (hc2.intervalIntegrable _ _)]
  · simpa only [right, zero_add] using hr

theorem rounding_of_analytic_inputs (hrh : RiemannHypothesis)
    (hp : BGSTBPositiveCutoffEstimate) (hg : ShortGoldston) :
    5/9 + 2/(3*Real.pi^2) ≤ liminf fraction atTop :=
  rounding_of_short hg (unit_of_cutoff hrh hp)

theorem D_limit_iff_cancellation (hrh : RiemannHypothesis)
    (hp : BGSTBPositiveCutoffEstimate) (hg : ShortGoldston) :
    Tendsto D atTop (𝓝 1) ↔ Tendsto signed atTop (𝓝 0) :=
  D_limit_iff_signed (full_of_short hg (unit_of_cutoff hrh hp))

#print axioms D_limit_iff_cancellation
#print axioms unit_of_cutoff
#print axioms rounding_of_analytic_inputs
end RiemannResearch.Analysis.CountRounding
