import RiemannResearch.RH.NymanWitnessCutoff
import RiemannResearch.RH.PrimeTreeFractionalMellin
import RiemannResearch.RH.BurnolRealAxis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Mellin transforms of the physical Nyman generators

Burnol, equation (2.3), https://arxiv.org/abs/math/9910055.
Apply inversion and dilation to the convergent fractional-part transform.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace RiemannResearch.RH.Burnol
open ContinuousNyman RiemannResearch.RH.PrimeTreeMellinLaws

theorem generator_hasMellin {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (generatorFunction a) s (nymanMellinSymbol a s) := by
  let f := fun t : ℝ => ((Int.fract t : ℝ) : ℂ)
  let g := fun t : ℝ => f (a*t) - (a : ℂ) • f t
  have he : generatorFunction a = fun t : ℝ => g t⁻¹ := by
    funext t
    simp [generatorFunction, realGenerator, g, f, div_eq_mul_inv, smul_eq_mul]
  have hf : MellinConvergent f (-s) := fract_mellin_convergent s hs hs1
  have h := hasMellin_sub ((MellinConvergent.comp_mul_left ha).mpr hf) (hf.const_smul (a : ℂ))
  constructor
  · rw [he]
    have hi := (MellinConvergent.comp_rpow (f := g) (s := s) (a := -1) (by norm_num)).mpr
      (by rw [show s / ((-1 : ℝ) : ℂ) = -s by push_cast; ring]; exact h.1)
    simpa only [Real.rpow_neg_one] using hi
  · rw [he, mellin_comp_inv]
    change mellin (fun t => f (a*t) - (a : ℂ) • f t) (-s) = _
    rw [h.2, mellin_comp_mul_left f (-s) ha, mellin_const_smul, neg_neg,
      show mellin f (-s) = _ from mellin_fract_zeta s hs hs1]
    unfold nymanMellinSymbol nymanNumerator
    simp only [smul_eq_mul]
    ring

/-- The integral is over the actual interval used for the Nyman Hilbert space. -/
theorem generator_interval_mellin {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    (∫ t, (t : ℂ)^(s-1) * generatorFunction a t ∂intervalMeasure) = nymanMellinSymbol a s := by
  have h := generator_hasMellin ha.1 hs hs1
  let g := fun t : ℝ => (t : ℂ)^(s-1) * generatorFunction a t
  have hi : IntegrableOn g (Ioi 0) volume := h.1
  have hzero : (∫ t in Ioi (1 : ℝ), g t) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [g, generatorFunction, realGenerator_eq_zero_of_one_lt ha.1.le ha.2.le ht]
  have hsplit := setIntegral_union (f := g) (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := 1))
    measurableSet_Ioi (hi.mono_set (fun _ ht => ht.1)) (hi.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, hzero, add_zero] at hsplit
  exact hsplit.symm.trans h.2

theorem generator_interval_mellin_order {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    analyticOrderAt (fun z : ℂ => ∫ t, (t : ℂ)^(z-1) * generatorFunction a t ∂intervalMeasure) s =
      analyticOrderAt riemannZeta s := by
  apply Eq.trans (analyticOrderAt_congr (g := nymanMellinSymbol a) ?_)
    (symbol_order_left_of_one ha.1 ha.2 hs1 (by intro h; simp [h] at hs))
  filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds hs hs1)] with z hz
  exact generator_interval_mellin ha hz.1 hz.2


/-- Riesz kernel of Mellin evaluation on the actual Nyman interval. -/
private theorem evaluationKernel_memLp {s : ℂ} (hs : 1 / 2 < s.re) :
    MemLp (fun t : ℝ => conj ((t : ℂ)^(s-1))) 2 intervalMeasure := by
  have hm : Measurable (fun t : ℝ => conj ((t : ℂ)^(s-1))) :=
    Complex.continuous_conj.measurable.comp (Complex.measurable_ofReal.pow_const _)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hr : IntegrableOn (fun t : ℝ => t^(2*(s.re-1))) (Ioc (0 : ℝ) 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  apply hr.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Complex.norm_conj, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.sub_re,
    Complex.one_re, sq, ← Real.rpow_add ht.1]
  congr 1
  ring

def evaluationKernel (s : ℂ) (hs : 1 / 2 < s.re) : Hilbert :=
  (evaluationKernel_memLp hs).toLp _

theorem inner_evaluationKernel_generator {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    inner ℂ (evaluationKernel s hs) (generator a) = nymanMellinSymbol a s := by
  rw [← generator_interval_mellin ha (by linarith : 0 < s.re) hs1, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(evaluationKernel_memLp hs).coeFn_toLp, generator_ae a] with t ht hg
  change evaluationKernel s hs t = conj ((t : ℂ)^(s-1)) at ht
  rw [ht, hg]
  simp [RCLike.inner_apply, mul_comm]

/-- Every actual nontrivial right zero annihilates the full continuous Nyman
space under its bounded complex Mellin evaluation. -/
theorem closedSpace_le_mellin_ker {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1)
    (hz : riemannZeta s = 0) :
    closedSpace ≤ (innerSL ℂ (evaluationKernel s hs)).ker := by
  apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker _)
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  change inner ℂ (evaluationKernel s hs) (generator a.val) = 0
  rw [inner_evaluationKernel_generator a.property hs hs1]
  simp [nymanMellinSymbol, hz]

/-- Each individual Mellin symbol has leading term a/σ on the positive real axis. -/
theorem scaled_symbol_real_tendsto {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun σ : ℝ => (σ : ℂ) * nymanMellinSymbol a (σ : ℂ)) atTop (𝓝 (a : ℂ)) := by
  have hl : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha ha1)
  have ht : Tendsto (fun σ : ℝ => (-Real.log a)*σ) atTop atTop :=
    tendsto_id.const_mul_atTop hl
  have hreal : Tendsto (fun σ : ℝ => a ^ σ) atTop (𝓝 0) := by
    simpa only [Real.rpow_def_of_pos ha, Function.comp_def, neg_mul, neg_neg]
      using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hc := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  have hp : Tendsto (fun σ : ℝ => (a : ℂ) ^ (σ : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_cpow ha.le, Complex.ofReal_zero] using hc
  have h := ((tendsto_const_nhds (x := (a : ℂ))).sub hp).mul riemannZeta_real_tendsto_one
  simp only [sub_zero, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  unfold nymanMellinSymbol nymanNumerator
  field_simp [Complex.ofReal_ne_zero.mpr hσ.ne']

/-- A positive delay with a bounded factor on the positive real ray is
impossible. This is the exponential-factor exclusion needed at infinity. -/
theorem symbol_no_positive_delay {a τ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hτ : 0 < τ)
    (C : ℝ) : ¬ ∀ᶠ σ : ℝ in atTop,
      ‖nymanMellinSymbol a (σ : ℂ)‖ ≤ C * Real.exp (-(τ*σ)) := by
  intro h
  have ht : Tendsto (fun σ : ℝ => τ*σ) atTop atTop := tendsto_id.const_mul_atTop hτ
  have hzero := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (C/τ)
  have hle : ∀ᶠ σ : ℝ in atTop, ‖(σ : ℂ)*nymanMellinSymbol a (σ : ℂ)‖ ≤
      C/τ * ((τ*σ)^1 * Real.exp (-(τ*σ))) := by
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with σ hs hσ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]
    calc
      _ ≤ σ*(C*Real.exp (-(τ*σ))) := mul_le_mul_of_nonneg_left hs hσ.le
      _ = _ := by field_simp
  have hlim := le_of_tendsto_of_tendsto (scaled_symbol_real_tendsto ha ha1).norm hzero hle
  simp [abs_of_pos ha, ha.not_ge] at hlim

/--
info: 'RiemannResearch.RH.Burnol.generator_hasMellin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms generator_hasMellin

/--
info: 'RiemannResearch.RH.Burnol.generator_interval_mellin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms generator_interval_mellin

/--
info: 'RiemannResearch.RH.Burnol.generator_interval_mellin_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms generator_interval_mellin_order

/--
info: 'RiemannResearch.RH.Burnol.inner_evaluationKernel_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_evaluationKernel_generator

/--
info: 'RiemannResearch.RH.Burnol.closedSpace_le_mellin_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closedSpace_le_mellin_ker

/--
info: 'RiemannResearch.RH.Burnol.scaled_symbol_real_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scaled_symbol_real_tendsto

/--
info: 'RiemannResearch.RH.Burnol.symbol_no_positive_delay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms symbol_no_positive_delay

end RiemannResearch.RH.Burnol
