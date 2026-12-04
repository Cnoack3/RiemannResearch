import RiemannResearch.RH.NymanGeneratorMellin
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Zero multiplicities on the completed continuous Nyman space

Norm convergence of physical trials gives uniform Mellin convergence on
every strip bounded away from the critical line. Weierstrass convergence
of derivatives then preserves every vanishing zeta jet under completion.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace RiemannResearch.RH.Burnol
open ContinuousNyman

/-- Mellin transform on the physical interval with its original Lebesgue measure. -/
def intervalMellin (x : Hilbert) (s : ℂ) : ℂ :=
  ∫ t, (t : ℂ) ^ (s - 1) * x t ∂intervalMeasure

private theorem kernel_ae {s : ℂ} (hs : 1 / 2 < s.re) :
    ⇑(evaluationKernel s hs) =ᵐ[intervalMeasure] fun t : ℝ => conj ((t : ℂ)^(s-1)) := by
  unfold evaluationKernel
  exact MemLp.coeFn_toLp _

theorem intervalMellin_eq_inner (x : Hilbert) {s : ℂ} (hs : 1 / 2 < s.re) :
    intervalMellin x s = inner ℂ (evaluationKernel s hs) x := by
  rw [intervalMellin, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernel_ae hs] with t ht
  simp [ht, RCLike.inner_apply, mul_comm]

private theorem kernel_norm_mono {s z : ℂ} (hs : 1 / 2 < s.re) (hz : s.re ≤ z.re) :
    ‖evaluationKernel z (hs.trans_le hz)‖ ≤ ‖evaluationKernel s hs‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [kernel_ae hs, kernel_ae (hs.trans_le hz), ae_restrict_mem measurableSet_Ioc]
    with t ht hu hcell
  rw [ht, hu, Complex.norm_conj, Complex.norm_conj,
    Complex.norm_cpow_eq_rpow_re_of_pos hcell.1, Complex.norm_cpow_eq_rpow_re_of_pos hcell.1]
  apply Real.rpow_le_rpow_of_exponent_ge hcell.1 hcell.2
  simpa using hz

private def strip (b : ℝ) : Set ℂ := Complex.re ⁻¹' Ioo b 1

private theorem strip_open (b : ℝ) : IsOpen (strip b) :=
  isOpen_Ioo.preimage Complex.continuous_re

private theorem uniform_mellin {x : Hilbert} {u : ℕ → Hilbert} (hu : Tendsto u atTop (𝓝 x))
    {b : ℝ} (hb : 1 / 2 < b) :
    TendstoUniformlyOn (fun n => intervalMellin (u n)) (intervalMellin x) atTop (strip b) := by
  let K := evaluationKernel (b : ℂ) (by simpa using hb)
  have hlim : Tendsto (fun n => ‖K‖ * ‖u n - x‖) atTop (𝓝 0) := by
    simpa using (hu.sub (tendsto_const_nhds (x := x))).norm.const_mul ‖K‖
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually_lt_const hε] with n hn
  intro z hz
  have hs : b < z.re := hz.1
  have hk := kernel_norm_mono (s := (b : ℂ)) (z := z) hb hs.le
  rw [dist_comm, dist_eq_norm, intervalMellin_eq_inner _ (hb.trans hs),
    intervalMellin_eq_inner _ (hb.trans hs), ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans_lt
    ((mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans_lt hn)

private abbrev trials := Submodule.span ℂ (range fun a : Ioo (0 : ℝ) 1 => generator a)

private theorem trial_factor {b : ℝ} (hb : 1 / 2 < b) {x : Hilbert} (hx : x ∈ trials) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (strip b) ∧
      EqOn (intervalMellin x) (q * riemannZeta) (strip b) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨fun z => nymanNumerator a z / z, ?_, ?_⟩
    · intro z hz
      have hz0 : z ≠ 0 := by rintro rfl; linarith [show b < (0 : ℂ).re from hz.1, Complex.zero_re]
      unfold nymanNumerator
      simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr a.property.1.ne')]
      apply DifferentiableAt.differentiableWithinAt
      fun_prop (disch := assumption)
    · intro z hz
      rw [intervalMellin_eq_inner _ (hb.trans hz.1),
        inner_evaluationKernel_generator a.property (hb.trans hz.1) hz.2]
      rfl
  | zero =>
    refine ⟨0, differentiableOn_const _, fun z hz => ?_⟩
    simp [intervalMellin_eq_inner _ (hb.trans hz.1)]
  | add x y hx hy px py =>
    obtain ⟨q, hq, he⟩ := px
    obtain ⟨r, hr, hf⟩ := py
    refine ⟨q+r, hq.add hr, fun z hz => ?_⟩
    have h := hb.trans hz.1
    rw [intervalMellin_eq_inner _ h, inner_add_right, ← intervalMellin_eq_inner _ h,
      ← intervalMellin_eq_inner _ h, he hz, hf hz]
    simp [add_mul]
  | smul c x hx px =>
    obtain ⟨q, hq, he⟩ := px
    refine ⟨fun z => c * q z, (differentiableOn_const _).mul hq, fun z hz => ?_⟩
    have h := hb.trans hz.1
    rw [intervalMellin_eq_inner _ h, inner_smul_right, ← intervalMellin_eq_inner _ h, he hz]
    simp [mul_assoc]

private theorem zeta_diff (b : ℝ) : DifferentiableOn ℂ riemannZeta (strip b) := by
  intro z hz
  apply (differentiableAt_riemannZeta _).differentiableWithinAt
  rintro rfl
  exact (lt_irrefl (1 : ℝ)) hz.2

private theorem uniform_jets {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn F f atTop U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (j : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (F n)) (iteratedDeriv j f) atTop U := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hd : ∀ n, DifferentiableOn ℂ (iteratedDeriv j (F n)) U := by
      intro n z hz
      have ha (k : ℕ) : AnalyticAt ℂ (iteratedDeriv k (F n)) z := by
        induction k with
        | zero => simpa using (hF n).analyticAt (hU.mem_nhds hz)
        | succ k ihk => simpa only [iteratedDeriv_succ] using ihk.deriv
      exact (ha j).differentiableAt.differentiableWithinAt
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv (.of_forall hd) hU

/-- Each physical transform in the completed Nyman space has at least the
full analytic multiplicity of zeta at every point of the open right strip. -/
theorem closedSpace_mellin_multiplicity {x : Hilbert} (hx : x ∈ closedSpace)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    AnalyticAt ℂ (intervalMellin x) s ∧ ∀ m : ℕ, m ≤ analyticOrderAt riemannZeta s →
      ∀ j < m, iteratedDeriv j (intervalMellin x) s = 0 := by
  obtain ⟨b, hb, hbs⟩ := exists_between hs
  have hmem : s ∈ strip b := ⟨hbs, hs1⟩
  change x ∈ closure (trials : Set Hilbert) at hx
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.mp hx
  choose q hq he using fun n => trial_factor hb (hu n)
  have hd (n : ℕ) : DifferentiableOn ℂ (intervalMellin (u n)) (strip b) :=
    ((hq n).mul (zeta_diff b)).congr (he n)
  have hU := strip_open b
  have hloc := (uniform_mellin hux hb).tendstoLocallyUniformlyOn
  have hn := hU.mem_nhds hmem
  refine ⟨(hloc.differentiableOn (.of_forall hd) hU).analyticAt hn, ?_⟩
  intro m hm j hj
  have hz (n : ℕ) : iteratedDeriv j (intervalMellin (u n)) s = 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((hd n).analyticAt hn)).mp _ j hj
    rw [analyticOrderAt_congr (Filter.eventuallyEq_of_mem hn (he n)),
      analyticOrderAt_mul ((hq n).analyticAt hn) ((zeta_diff b).analyticAt hn)]
    exact hm.trans (le_add_self)
  have hlim := (uniform_jets hU hloc hd j).tendsto_at hmem
  simp_rw [hz] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- The order inequality compares the actual scalar transforms, including
all multiplicities, without a Hardy range identification. -/
theorem zeta_order_le_closedSpace_mellin_order {x : Hilbert} (hx : x ∈ closedSpace)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    analyticOrderAt riemannZeta s ≤ analyticOrderAt (intervalMellin x) s := by
  obtain ⟨ha, hj⟩ := closedSpace_mellin_multiplicity hx hs hs1
  cases h : analyticOrderAt riemannZeta s using ENat.recTopCoe with
  | top =>
    rw [top_le_iff, ENat.eq_top_iff_forall_ge]
    intro m
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr
    exact hj m (h ▸ le_top)
  | coe n =>
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr
    exact hj n (h ▸ le_rfl)

/-- The minimum over the completed space is attained by a single generator.
Thus the common interior zero divisor has exactly the zeta multiplicities. -/
theorem isLeast_closedSpace_mellin_orders {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    IsLeast ((fun x : Hilbert => analyticOrderAt (intervalMellin x) s) '' (closedSpace : Set Hilbert))
      (analyticOrderAt riemannZeta s) := by
  have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨⟨generator (1 / 2), ?_, ?_⟩, ?_⟩
  · exact generator_mem_closedSpace ha
  · apply Eq.trans (analyticOrderAt_congr (g := nymanMellinSymbol (1 / 2)) ?_)
      (symbol_order_left_of_one ha.1 ha.2 hs1 (by rintro rfl; norm_num at hs))
    filter_upwards [Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds hs hs1)] with z hz
    exact (intervalMellin_eq_inner _ hz.1).trans (inner_evaluationKernel_generator ha hz.1 hz.2)
  · rintro _ ⟨x, hx, rfl⟩
    exact zeta_order_le_closedSpace_mellin_order hx hs hs1

/--
info: 'RiemannResearch.RH.Burnol.isLeast_closedSpace_mellin_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isLeast_closedSpace_mellin_orders

/--
info: 'RiemannResearch.RH.Burnol.intervalMellin_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms intervalMellin_eq_inner

/--
info: 'RiemannResearch.RH.Burnol.closedSpace_mellin_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closedSpace_mellin_multiplicity

/--
info: 'RiemannResearch.RH.Burnol.zeta_order_le_closedSpace_mellin_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zeta_order_le_closedSpace_mellin_order

end RiemannResearch.RH.Burnol
