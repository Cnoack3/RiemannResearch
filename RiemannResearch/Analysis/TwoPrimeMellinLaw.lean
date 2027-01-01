import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.MellinSampleUniqueness
import RiemannResearch.Analysis.MellinSampleEntire
import RiemannResearch.Analysis.MellinSampleJensen
import RiemannResearch.Analysis.MellinSampleSmall
import RiemannResearch.Analysis.MellinSampleCriteria
import RiemannResearch.Analysis.MellinSampleTransfer
import RiemannResearch.Analysis.MellinSampleLevels
import RiemannResearch.Analysis.MellinSampleAnalysis
import RiemannResearch.Analysis.MellinSampleBoxes
import RiemannResearch.Analysis.OrdinateTailApproximation
import RiemannResearch.Analysis.XiPoissonUnitCriterion
import RiemannResearch.Analysis.SinePoissonIntegrability
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.DiscreteSubset
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import RiemannResearch.Analysis.MellinSampleEndpoints

/-!
# Small values of a Mellin discrepancy in the two-prime gap

We use the phase from the paper, log ((3/2) (1 + x/16)).
The law-separation and entire-function arguments follow MellinSampleUniqueness,
MellinSampleEntire and MellinSampleLogIntegral. The zero-count estimate,
the height transfer and the endpoint estimates are reused unchanged.
-/

noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.UnitProbe.TwoPrime
open MellinSampling AriasRodgersHeight PoissonWindow
open ThreePrimeFirstGap MontgomeryPositiveGap MicroscopicRankCover
open RiemannResearch.Probability.OrderedPalm

private theorem vBase_gt_one (x : unitInterval) :
    1 < (3 / 2 : ℝ) * (1 + (x : ℝ) / 16) := by
  linarith [x.property.1]

def vShift : C(unitInterval, ℝ) :=
  ⟨fun x => Real.log ((3 / 2 : ℝ) * (1 + (x : ℝ) / 16)), by
    apply Continuous.log
    · exact continuous_const.mul
        (continuous_const.add (continuous_subtype_val.div_const _))
    · intro x
      exact (zero_lt_one.trans (vBase_gt_one x)).ne'⟩

def vProbe (u : ℝ) : C(unitInterval, ℝ) :=
  ⟨fun x => Real.cos (u * vShift x),
    Real.continuous_cos.comp (continuous_const.mul vShift.continuous)⟩

theorem vProbe_apply (u : ℝ) (x : unitInterval) :
    vProbe u x = Real.cos (u * Real.log ((3 / 2 : ℝ) * (1 + (x : ℝ) / 16))) := rfl

def vSample (u : ℝ) (P : Law) : ℝ := ∫ y, vProbe u y ∂(P : Measure unitInterval)

def vGap (P Q : Law) (u : ℝ) : ℝ := vSample u P - vSample u Q

theorem continuous_vGap (Q : Law) (u : ℝ) :
    Continuous (fun P => vGap P Q u) :=
  (ProbabilityMeasure.continuous_integral_continuousMap (vProbe u)).sub continuous_const

theorem vSample_bound (u : ℝ) (P : Law) : |vSample u P| ≤ 1 := by
  change |∫ y, vProbe u y ∂(P : Measure unitInterval)| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (fun y => vProbe u y) (P : Measure unitInterval) :=
    (integrable_const (1 : ℝ)).mono' (vProbe u).continuous.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have h := integral_mono hi.norm (integrable_const (1 : ℝ)) (fun y => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simpa using h

theorem vGap_bound (P Q : Law) (u : ℝ) : |vGap P Q u| ≤ 2 := by
  unfold vGap
  exact (abs_sub _ _).trans (by linarith [vSample_bound u P, vSample_bound u Q])

theorem vGap_eq (s : Finset Center) {T : ℝ} (ht : 0 < T) (u : ℝ) :
    vGap (actualLaw s T) (target s) u = (heights T).avg ((vProbe u).comp (scalar s)) -
      (readings sineCloud ordinarySine).avg ((vProbe u).comp (scalar s)) := by
  unfold vGap vSample actualLaw target
  rw [dif_pos ht, push_integral, push_integral]

theorem vGap_tendsto (rh : RiemannHypothesis) (h : UnitLimit ordinarySine)
    (s : Finset Center) (u : ℝ) :
    Tendsto (fun T => vGap (actualLaw s T) (target s) u) atTop (𝓝 0) := by
  obtain ⟨law, hc⟩ := ordinarySine_spec
  have hl := xi_continuous_limit rh (sine_finite law hc) h ((vProbe u).comp (scalar s))
  unfold Converges at hl
  have hz := hl.sub_const ((readings sineCloud ordinarySine).avg ((vProbe u).comp (scalar s)))
  rw [sub_self] at hz
  exact hz.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (vGap_eq s ht u).symm)

theorem exists_injective_vProbe : ∃ u : ℝ, Function.Injective (vProbe u) := by
  have hr (x : unitInterval) :
      Real.log ((3 / 2 : ℝ) * (1 + (x : ℝ) / 16)) ∈ Icc 0 Real.pi := by
    refine ⟨(Real.log_pos (vBase_gt_one x)).le, ?_⟩
    have hp := zero_lt_one.trans (vBase_gt_one x)
    exact (Real.log_le_sub_one_of_pos hp).trans (by linarith [x.property.2, Real.pi_gt_d20])
  refine ⟨1, fun x y h => ?_⟩
  change vProbe 1 x = vProbe 1 y at h
  rw [vProbe_apply, vProbe_apply, one_mul, one_mul] at h
  have he := congrArg Real.exp (Real.strictAntiOn_cos.injOn (hr x) (hr y) h)
  rw [Real.exp_log (zero_lt_one.trans (vBase_gt_one x)),
      Real.exp_log (zero_lt_one.trans (vBase_gt_one y))] at he
  apply Subtype.ext
  linarith only [he]

/-- Product to sum identity in the continuous function algebra. -/
theorem vProbe_mul (u v : ℝ) :
    vProbe u * vProbe v = (1 / 2 : ℝ) • (vProbe (u + v) + vProbe (u - v)) := by
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply,
    vProbe, ContinuousMap.coe_mk, smul_eq_mul, add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  ring

private def vProbeSpace : Submodule ℝ C(unitInterval, ℝ) :=
  Submodule.span ℝ (Set.range vProbe)

private theorem vProbe_mem (u : ℝ) : vProbe u ∈ vProbeSpace :=
  Submodule.subset_span (Set.mem_range_self u)

private theorem vZero_probe : vProbe 0 = 1 := by
  ext x
  simp [vProbe]

private theorem vProbe_mul_mem {f g : C(unitInterval, ℝ)}
    (hf : f ∈ vProbeSpace) (hg : g ∈ vProbeSpace) : f * g ∈ vProbeSpace := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ vProbeSpace)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    rw [vProbe_mul]
    exact vProbeSpace.smul_mem _ (vProbeSpace.add_mem (vProbe_mem _) (vProbe_mem _))
  · intro y _
    rw [zero_mul]
    exact vProbeSpace.zero_mem
  · intro x _
    rw [mul_zero]
    exact vProbeSpace.zero_mem
  · intro x y z _ _ _ hx hy
    rw [add_mul]
    exact vProbeSpace.add_mem hx hy
  · intro x y z _ _ _ hy hz
    rw [mul_add]
    exact vProbeSpace.add_mem hy hz
  · intro c x y _ _ h
    rw [smul_mul_assoc]
    exact vProbeSpace.smul_mem _ h
  · intro c x y _ _ h
    rw [mul_smul_comm]
    exact vProbeSpace.smul_mem _ h

private def vProbeAlgebra : Subalgebra ℝ C(unitInterval, ℝ) where
  carrier := ↑vProbeSpace
  zero_mem' := vProbeSpace.zero_mem
  one_mem' := by rw [← vZero_probe]; exact vProbe_mem _
  add_mem' := fun hx hy => vProbeSpace.add_mem hx hy
  mul_mem' := fun hx hy => vProbe_mul_mem hx hy
  algebraMap_mem' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one, ← vZero_probe]
    exact vProbeSpace.smul_mem _ (vProbe_mem _)

/-- Density of finite real linear combinations of the Mellin probes. -/
theorem vProbe_span_dense :
    Dense (↑(Submodule.span ℝ (Set.range vProbe)) : Set C(unitInterval, ℝ)) := by
  obtain ⟨u, hu⟩ := exists_injective_vProbe
  have hs : vProbeAlgebra.SeparatesPoints := by
    intro x y hxy
    exact ⟨⇑(vProbe u), ⟨vProbe u, vProbe_mem u, rfl⟩, fun he => hxy (hu he)⟩
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    vProbeAlgebra hs
  intro f
  change f ∈ vProbeAlgebra.topologicalClosure
  rw [h]
  exact Set.mem_univ f

private def vIntegrateLaw (P : Law) (f : C(unitInterval, ℝ)) : ℝ :=
  ∫ y, f y ∂(P : Measure unitInterval)

private theorem vLaw_integrable (P : Law) (f : C(unitInterval, ℝ)) :
    Integrable (fun y => f y) (P : Measure unitInterval) :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (ae_of_all _ f.norm_coe_le_norm)

private theorem continuous_vIntegrateLaw (P : Law) : Continuous (vIntegrateLaw P) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds f hε] with g hg
  rw [Metric.mem_ball, dist_eq_norm] at hg
  rw [dist_eq_norm, vIntegrateLaw, vIntegrateLaw, ← integral_sub (vLaw_integrable P g)
    (vLaw_integrable P f)]
  refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans ?_) hg
  have h := integral_mono (vLaw_integrable P (g - f)).norm (integrable_const ‖g - f‖)
    (g - f).norm_coe_le_norm
  simpa using h

private theorem vIntegrateLaw_eq {P Q : Law} (h : ∀ u, vGap P Q u = 0)
    (f : C(unitInterval, ℝ)) : vIntegrateLaw P f = vIntegrateLaw Q f := by
  have hc := isClosed_eq (continuous_vIntegrateLaw P) (continuous_vIntegrateLaw Q)
  apply closure_minimal _ hc (vProbe_span_dense f)
  intro g hg
  change vIntegrateLaw P g = vIntegrateLaw Q g
  refine Submodule.span_induction (p := fun x _ => vIntegrateLaw P x = vIntegrateLaw Q x)
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨u, rfl⟩
    exact sub_eq_zero.mp (h u)
  · simp [vIntegrateLaw]
  · intro x y _ _ hx hy
    unfold vIntegrateLaw at *
    simp only [ContinuousMap.add_apply, integral_add (vLaw_integrable _ x) (vLaw_integrable _ y),
      hx, hy]
  · intro c x _ hx
    unfold vIntegrateLaw at *
    simp only [ContinuousMap.smul_apply, integral_smul, hx]

/-- The real Mellin samples determine a probability law on [0,1]. -/
theorem law_eq_of_vGap_zero {P Q : Law} (h : ∀ u, vGap P Q u = 0) : P = Q := by
  have ht : Tendsto (fun _ : ℕ => P) atTop (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have he := vIntegrateLaw_eq h f.toContinuousMap
    change Tendsto (fun _ : ℕ => vIntegrateLaw P f.toContinuousMap) atTop
      (𝓝 (vIntegrateLaw Q f.toContinuousMap))
    rw [he]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Distinct reading laws differ at some real frequency. -/
theorem vGap_nonzero {P Q : Law} (h : P ≠ Q) : ∃ u, vGap P Q u ≠ 0 := by
  by_contra! hn
  exact h (law_eq_of_vGap_zero hn)

open OrdinateRigidity

def vPairPhase (z : ℂ) := mellinPhase vShift z + mellinPhase vShift (-z)

def vExtension (P Q : Law) (z : ℂ) := (liftMean P - liftMean Q) (vPairPhase z)

theorem entire_vExtension (P Q : Law) : Differentiable ℂ (vExtension P Q) := by
  have h := mellinPhase_differentiable vShift
  exact (liftMean P - liftMean Q).differentiable.comp
    (h.add (h.comp (differentiable_id.neg)))

theorem vPairPhase_apply (u : ℝ) (x : unitInterval) :
    vPairPhase (u : ℂ) x = 2 * (vProbe u x : ℂ) := by
  rw [vPairPhase, ContinuousMap.add_apply, mellinPhase_apply, mellinPhase_apply]
  change _ = 2 * (Real.cos (u * vShift x) : ℂ)
  rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.cos]
  rw [show -Complex.I * (u : ℂ) * (vShift x : ℂ) =
     -((u : ℂ) * vShift x) * Complex.I by ring,
    show -Complex.I * -(u : ℂ) * (vShift x : ℂ) =
    (u : ℂ) * vShift x * Complex.I by ring]
  ring

theorem liftMean_vPairPhase (P : Law) (u : ℝ) :
    liftMean P (vPairPhase u) = 2 * (vSample u P : ℂ) := by
  change (∫ x, vPairPhase u x ∂(P : Measure unitInterval)) = _
  simp only [vPairPhase_apply, integral_const_mul, integral_complex_ofReal, vSample]

theorem vExtension_real (P Q : Law) (u : ℝ) :
    vExtension P Q u = 2 * (vGap P Q u : ℂ) := by
  change liftMean P (vPairPhase u) - liftMean Q (vPairPhase u) = _
  rw [liftMean_vPairPhase, liftMean_vPairPhase,
    vGap, Complex.ofReal_sub, mul_sub]

theorem vExtension_bound (P Q : Law) (z : ℂ) :
    ‖vExtension P Q z‖ ≤ max 1 (2 * ‖liftMean P - liftMean Q‖) *
      Real.exp (‖vShift‖ * ‖z‖) := by
  have h := mellinPhase_bound vShift (-z)
  rw [norm_neg] at h
  apply ((liftMean P - liftMean Q).le_opNorm (vPairPhase z)).trans
  have hp := (norm_add_le _ _).trans (add_le_add (mellinPhase_bound vShift z) h)
  rw [← two_mul] at hp
  apply (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans
  rw [← mul_assoc, mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem continuous_real_vGap (P Q : Law) : Continuous (vGap P Q) := by
  have h : Continuous (fun u : ℝ => (vExtension P Q u).re / 2) :=
    (Complex.continuous_re.comp
      ((entire_vExtension P Q).continuous.comp Complex.continuous_ofReal)).div_const _
  convert h using 1
  ext u
  rw [vExtension_real]
  simp

theorem vGap_ae {P Q : Law} (h : ∃ u : ℝ, vGap P Q u ≠ 0) :
    ∀ᵐ t, vGap P Q t ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  have ha : AnalyticOnNhd ℂ (vExtension P Q) univ :=
    fun z _ => (entire_vExtension P Q).analyticAt z
  have hn : ¬ EqOn (vExtension P Q) 0 univ := by
    intro he
    have he' : vExtension P Q u = 0 := he (mem_univ (u : ℂ))
    rw [vExtension_real] at he'
    exact hu (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (by norm_num)))
  have hd := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ).resolve_left hn
  let Z := {z : ℂ | vExtension P Q z = 0}
  have hz : Zᶜ ∈ codiscrete ℂ := hd
  let B (n : ℕ) := Metric.closedBall (0 : ℂ) n
  have hf (n : ℕ) : (B n \ Zᶜ).Finite := by
    have hb : IsCompact (B n) := isCompact_closedBall _ _
    exact hb.finite_sdiff_of_mem_codiscreteWithin
      (Filter.codiscreteWithin_mono (subset_univ (B n)) hz)
  have hzc : Z.Countable := by
    apply (Set.countable_iUnion (fun n => (hf n).countable)).mono
    intro z hZ
    obtain ⟨n, hn⟩ := exists_nat_gt (dist z (0 : ℂ))
    exact mem_iUnion.mpr ⟨n, Metric.mem_closedBall.mpr hn.le, fun hnz => hnz hZ⟩
  have hc : {u : ℝ | vGap P Q u = 0}.Countable := by
    apply (hzc.preimage Complex.ofReal_injective).mono
    intro t ht
    change vGap P Q t = 0 at ht
    change vExtension P Q (t : ℂ) = 0
    rw [vExtension_real, ht, Complex.ofReal_zero, mul_zero]
  rw [ae_iff]
  simp only [not_ne_iff]
  exact hc.measure_zero (volume : Measure ℝ)

open Real MellinSampleJensen

theorem vPhase_im_bound (z : ℂ) :
    ‖mellinPhase vShift z‖ ≤ Real.exp (‖vShift‖ * |z.im|) := by
  refine (ContinuousMap.norm_le _ (Real.exp_pos _).le).mpr fun x => ?_
  rw [mellinPhase_apply, Complex.norm_exp, Real.exp_le_exp]
  have hl : |vShift x| ≤ ‖vShift‖ := vShift.norm_coe_le_norm x
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf
  exact le_trans (le_abs_self _) (by
    rw [abs_mul]
    first | exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
          | rw [mul_comm]; exact mul_le_mul_of_nonneg_right hl (abs_nonneg _))

theorem vExtension_im_bound (P Q : Law) (z : ℂ) :
    ‖vExtension P Q z‖ ≤ 2 * envelope P Q * Real.exp (‖vShift‖ * |z.im|) := by
  have h := vPhase_im_bound (-z)
  rw [Complex.neg_im, abs_neg] at h
  have hb := (norm_add_le _ _).trans (add_le_add (vPhase_im_bound z) h)
  apply ((liftMean P - liftMean Q).le_opNorm (vPairPhase z)).trans
  rw [← two_mul] at hb
  refine (mul_le_mul (show ‖liftMean P - liftMean Q‖ ≤ envelope P Q from le_max_right _ _)
    hb (norm_nonneg _) (envelope_pos P Q).le).trans_eq ?_
  ring

theorem vVertical_point {P Q : Law} (hn : P ≠ Q) :
    ∃ v : ℝ, 0 < v ∧ vExtension P Q (v * Complex.I) ≠ 0 := by
  obtain ⟨u, hu⟩ := vGap_nonzero hn
  have ha : AnalyticOnNhd ℂ (vExtension P Q) univ :=
    fun z _ => (entire_vExtension P Q).analyticAt z
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), vExtension P Q z ≠ 0 := by
    by_contra hf
    have hz : ∃ᶠ z in 𝓝[≠] (0 : ℂ), vExtension P Q z = 0 := by
      exact hf
    have he := ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ _) hz
    have he' : vExtension P Q u = 0 := he (mem_univ (u : ℂ))
    rw [vExtension_real] at he'
    exact hu (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (by norm_num)))
  have ht : Tendsto (fun v : ℝ => (v:ℂ) * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using ((Complex.continuous_ofReal.continuousAt.tendsto
        (x := (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul_const Complex.I
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (show 0 < v from hv).ne') Complex.I_ne_zero
  have hpos : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  exact (hpos.and (ht.eventually hd)).exists

def vDamped (P Q : Law) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (‖vShift‖ : ℂ) * z) * vExtension P Q z /
    ((2 * envelope P Q : ℝ) : ℂ)

theorem vDamped_norm (P Q : Law) (z : ℂ) :
    ‖vDamped P Q z‖ =
      Real.exp (-(‖vShift‖ * z.im)) * ‖vExtension P Q z‖ / (2 * envelope P Q) := by
  have hp := envelope_pos P Q
  rw [vDamped, norm_div, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * envelope P Q)]
  simp [Complex.mul_re, Complex.mul_im]

theorem vDamped_real (P Q : Law) (t : ℝ) :
    ‖vDamped P Q t‖ = |vGap P Q t| / envelope P Q := by
  rw [vDamped_norm, vExtension_real, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2:ℂ)‖ = (2:ℝ) by simp]
  simp only [Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero, one_mul]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)

theorem vDamped_le (P Q : Law) {z : ℂ} (hz : 0 ≤ z.im) : ‖vDamped P Q z‖ ≤ 1 := by
  have hp := envelope_pos P Q
  have he := vExtension_im_bound P Q z
  rw [abs_of_nonneg hz] at he
  rw [vDamped_norm, div_le_iff₀ (by positivity), one_mul, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)]
  exact he

theorem vDamped_analytic (P Q : Law) (z : ℂ) : AnalyticAt ℂ (vDamped P Q) z := by
  have hp := envelope_pos P Q
  have h : AnalyticAt ℂ (fun w : ℂ => Complex.I * (‖vShift‖ : ℂ) * w) z :=
    analyticAt_const.mul analyticAt_id
  exact (((Complex.differentiable_exp.analyticAt _).comp h).mul
    ((entire_vExtension P Q).analyticAt z)).div analyticAt_const
      (Complex.ofReal_ne_zero.mpr (by positivity : (2 * envelope P Q : ℝ) ≠ 0))

theorem vDamped_disk (P Q : Law) {v : ℝ} (hv : 0 < v)
    (hne : vExtension P Q (v * Complex.I) ≠ 0) : Disk (vDamped P Q ∘ upper v) where
  analytic z hz := (vDamped_analytic P Q _).comp (analytic_upper v
    (RiemannResearch.RH.Burnol.ne_one_of_norm_lt_one hz))
  bounded z hz := vDamped_le P Q (upper_pos hv hz).le
  center := by
    have he : upper v 0 = v * Complex.I := by
      rw [upper, RiemannResearch.RH.Burnol.cayley_zero]
      ring
    have hp := envelope_pos P Q
    rw [Function.comp_apply, he, vDamped]
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hne)
      (Complex.ofReal_ne_zero.mpr (by positivity))

theorem vGap_log_integral {P Q : Law} (hne : P ≠ Q) :
    ∃ M v : ℝ, 0 < M ∧ 0 < v ∧ Integrable (MellinSampleSmall.logWeight (vGap P Q) M v) := by
  obtain ⟨v, hv, hn⟩ := vVertical_point hne
  have h := vDamped_disk P Q hv hn
  have hp := envelope_pos P Q
  have hi : Integrable (pullLoss (vDamped P Q ∘ upper v) v 1) := by
    apply h.boundary hv
    filter_upwards [vGap_ae (vGap_nonzero hne)] with t ht
    obtain ⟨hm, hu⟩ := boundary_point hv t
    constructor
    · exact ((vDamped_analytic P Q _).comp (analytic_upper v hm)).continuousAt
    · rw [Function.comp_apply, hu, ← norm_ne_zero_iff, vDamped_real]
      exact div_ne_zero (abs_ne_zero.mpr ht) hp.ne'
  refine ⟨envelope P Q, v, hp, hv, ?_⟩
  apply (hi.const_mul (2*v)⁻¹).congr
  filter_upwards with t
  have hj : 0 < jac v t := by unfold jac; positivity
  rw [pullLoss, loss, abs_of_pos hj, Function.comp_apply, (boundary_point hv t).2, vDamped_real,
    ← Real.log_inv, inv_div, jac, MellinSampleSmall.logWeight]
  have htv : 0 < t^2 + v^2 := by positivity
  field_simp

theorem vGap_levels {P Q : Law} (hne : P ≠ Q) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∀ c : ℝ, |c| ≤ δ →
      ∃ S : Finset ℝ, (∀ t, t ∈ S ↔ t ∈ Ioo 0 T ∧ vGap P Q t = c) ∧
        (S.card : ℝ) ≤ B*T := by
  obtain ⟨a, ha⟩ := vGap_nonzero hne
  let δ := |vGap P Q a|/2
  have hp : 0 < δ := half_pos (abs_pos.mpr ha)
  let K := max 1 (2 * ‖liftMean P - liftMean Q‖)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨B,hB,h⟩ := level_count (a := (a:ℂ)) (C := K + 2*δ)
    (by linarith) (norm_nonneg vShift) hp
  refine ⟨B,δ,hB,hp,?_⟩
  filter_upwards [h] with T hT c hc
  let f := fun z => vExtension P Q z - 2 * (c:ℂ)
  have he (t : ℝ) : ‖f t‖ = 2 * |vGap P Q t - c| := by
    unfold f
    rw [vExtension_real, ← mul_sub, ← Complex.ofReal_sub, norm_mul,
      show ‖(2:ℂ)‖ = (2:ℝ) by simp,
      Complex.norm_real, Real.norm_eq_abs]
  have hd : δ ≤ ‖f a‖ := by
    rw [he]
    have h₁ : |vGap P Q a| ≤ |vGap P Q a - c| + |c| := by
      simpa using abs_sub_le (vGap P Q a) c 0
    unfold δ at *
    linarith
  have hu (z : ℂ) : ‖f z‖ ≤ (K + 2 * δ) * Real.exp (‖vShift‖ * ‖z‖) := by
    apply (norm_sub_le _ _).trans
    rw [add_mul, norm_mul,
      show ‖(2:ℂ)‖ = (2:ℝ) by simp,
      Complex.norm_real, Real.norm_eq_abs]
    refine add_le_add (vExtension_bound P Q z) ?_
    exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  obtain ⟨S,hs,hc'⟩ := hT f ((entire_vExtension P Q).sub_const _) hu hd
  refine ⟨S, fun t => ?_, hc'⟩
  rw [hs, ← norm_eq_zero, he]
  simp [sub_eq_zero]

open MellinSampleTransfer

theorem vSign_boundary {P Q : Law} (hn : P ≠ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      Boundary (fun t => 0 < vGap P Q t) R C := by
  obtain ⟨B,δ,hB,hδ,h⟩ := vGap_levels hn
  refine ⟨B+1, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with R hR h1
  obtain ⟨s,hs,hc⟩ := hR 0 (by simpa using hδ.le)
  refine ⟨s, fun x hx => ((hs x).mp hx).1, ?_, by linarith⟩
  intro x y hx hxy hy hdiff
  have ha : ∃ z ∈ Icc x y, vGap P Q z = 0 := by
    have hf := (continuous_real_vGap P Q).continuousOn (s := Icc x y)
    by_cases h : 0 < vGap P Q x
    · have hh : vGap P Q y ≤ 0 := le_of_not_gt fun H => hdiff (iff_of_true h H)
      exact intermediate_value_Icc' hxy hf ⟨hh,h.le⟩
    · have hh : 0 < vGap P Q y := by
        by_contra H
        exact hdiff (iff_of_false h H)
      exact intermediate_value_Icc hxy hf ⟨le_of_not_gt h,hh.le⟩
  obtain ⟨z,hz,he⟩ := ha
  exact ⟨z, (hs z).mpr ⟨⟨hx.trans_le hz.1,hz.2.trans_lt hy⟩,he⟩,hz⟩

theorem vLevel_boundary {P Q : Law} (hn : P ≠ Q) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      Boundary (fun t => |vGap P Q t| ≤ Real.exp (-b * R)) R C := by
  obtain ⟨B,δ,hB,hδ,h⟩ := vGap_levels hn
  have he : Tendsto (fun R => Real.exp (-b * R)) atTop (𝓝 0) := by
    have ha : Tendsto (fun R : ℝ => b * R) atTop atTop := tendsto_id.const_mul_atTop hb
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ha
  refine ⟨2*B+1, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), he.eventually (gt_mem_nhds hδ)]
    with R hR h1 hsmall
  let c := Real.exp (-b * R)
  have hs : |c| ≤ δ := (abs_of_pos (Real.exp_pos _)).trans_le hsmall.le
  obtain ⟨s,hs',hcs⟩ := hR c hs
  obtain ⟨t,ht',hct⟩ := hR (-c) (by rwa [abs_neg])
  refine ⟨s ∪ t, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hm | hm
    · exact ((hs' z).mp hm).1
    · exact ((ht' z).mp hm).1
  · intro x y hx hxy hy hdiff
    have ha : ∃ z ∈ Icc x y, |vGap P Q z| = c := by
      have hf := (continuous_real_vGap P Q).abs.continuousOn (s := Icc x y)
      by_cases h : |vGap P Q x| ≤ c
      · have hh : c < |vGap P Q y| := lt_of_not_ge fun H => hdiff (iff_of_true h H)
        exact intermediate_value_Icc hxy hf ⟨h,hh.le⟩
      · have hh : |vGap P Q y| ≤ c := by
          by_contra H
          exact hdiff (iff_of_false h H)
        exact intermediate_value_Icc' hxy hf ⟨hh, (lt_of_not_ge h).le⟩
    obtain ⟨z,hz,he⟩ := ha
    have hz' : z ∈ Ioo 0 R := ⟨hx.trans_le hz.1,hz.2.trans_lt hy⟩
    refine ⟨z, Finset.mem_union.mpr ?_, hz⟩
    rcases le_total 0 (vGap P Q z) with h | h
    · exact Or.inl ((hs' z).mpr ⟨hz', (abs_of_nonneg h).symm.trans he⟩)
    · rw [abs_of_nonpos h] at he
      exact Or.inr ((ht' z).mpr ⟨hz', by linarith⟩)
  · have hcard : ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + (t.card : ℝ) := by
      exact_mod_cast Finset.card_union_le s t
    linarith

theorem vLevels_of_ne {P Q : Law} (hn : P ≠ Q) (h : Levels (vGap P Q)) :
    LevelData (vGap P Q) :=
  ⟨(continuous_real_vGap P Q).measurable, vGap_ae (vGap_nonzero hn), h.log_integral, h.levels⟩

theorem vLevels_of_rh (rh : RiemannHypothesis) {P Q : Law} (hn : P ≠ Q) : Levels (vGap P Q) where
  log_integral := vGap_log_integral hn
  levels b hb := by
    obtain ⟨C,hC,hf⟩ := vLevel_boundary hn hb
    apply variable_boundary_endpoint_of_boxes (actual_small_boxes rh)
      (fun R u => |vGap P Q u| ≤ Real.exp (-b * R)) hC
    filter_upwards [hf] with R hR
    exact ⟨measurableSet_le (continuous_real_vGap P Q).abs.measurable measurable_const, hR⟩

theorem vSmall (rh : RiemannHypothesis) {P Q : Law} (hn : P ≠ Q) (c : ℝ) (hc : 0 < c) :
    Tendsto (fraction (fun u => |vGap P Q u| ≤ Real.exp (-c * u))) atTop (𝓝 0) :=
  thin_of_levels (vLevels_of_ne hn (vLevels_of_rh rh hn)) c hc

end RiemannResearch.Analysis.UnitProbe.TwoPrime
