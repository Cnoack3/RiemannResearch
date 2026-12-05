import RiemannResearch.Analysis.FourEdgePeriodicIntegral

/-! The degree-seven Euler–Maclaurin identity for the actual Riemann zeta
function on every four-edge Taylor disk. Five integrations by parts start
from the repository's Hurwitz formula. Analytic uniqueness then continues
the result to an open neighborhood of the entire closed disk. -/

noncomputable section

open Set Complex MeasureTheory Filter Asymptotics
open scoped Topology
open RiemannResearch.Analysis.FiniteDirichletTaylor
open RiemannResearch.Analysis.FourEdgeTaylorBounds
namespace RiemannResearch.Analysis.FourEdgeEulerMaclaurin

private theorem quadratic_remainder {s : ℂ} (hs : 1<s.re) :
    HurwitzEulerMaclaurin.remainderIntegral 1 s = 2 * integral 2 s - (1/6) * (1/(s+1)) := by
  have hsr : (-s-2).re < -1 := by simp <;> linarith
  have hc := integrableOn_Ioi_cpow_of_lt (a := -s-2) hsr (by norm_num : (0:ℝ)<1)
  have hI : (∫ x : ℝ in Ioi 1, (x:ℂ)^(-s-2))=1/(s+1) := by
    rw [integral_Ioi_cpow_of_lt hsr (by norm_num : (0:ℝ)<1), show -s-2+1=-(s+1) by ring]
    simp only [Complex.ofReal_one, Complex.one_cpow, neg_div_neg_eq]
  have hz : (fun x : ℝ => (HurwitzEulerMaclaurin.bernoulliRemainder (x-1):ℂ)*(x:ℂ)^(-s-2)) =
      (fun x : ℝ => (2:ℂ)*integrand 2 s x - (1/6:ℂ)*(x:ℂ)^(-s-2)) := by
    funext x
    have hfr : Int.fract (x-1) = Int.fract x := by simpa using Int.fract_sub_intCast x (1:ℤ)
    simp only [HurwitzEulerMaclaurin.bernoulliRemainder, hfr, integrand, beta]
    push_cast
    ring
  have hi := (integrable_integrand (k:=2) (s:=s) (by norm_num <;> linarith)).const_mul (2:ℂ)
  unfold HurwitzEulerMaclaurin.remainderIntegral integral
  rw [hz, integral_sub hi (hc.const_mul (1/6:ℂ)), integral_const_mul, integral_const_mul, hI]

/-- All Bernoulli endpoint terms of the zeta formula in its Dirichlet half-plane. -/
theorem zeta_eq_value_right {s : ℂ} (hs : 1<s.re) : riemannZeta s = value s := by
  have he := HurwitzEulerMaclaurin.hurwitzZeta_eq_eulerMaclaurinValue_of_one_lt_re
    (q:=1) (by norm_num) le_rfl hs
  rw [show ((1:ℝ):UnitAddCircle)=0 from AddCircle.coe_period 1, HurwitzZeta.hurwitzZeta_zero] at he
  have hn : s-1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hp : s+1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  rw [he, HurwitzEulerMaclaurin.eulerMaclaurinValue, quadratic_remainder hs,
    integral_recurrence (k:=2) (by decide) (by decide) hs,
    integral_recurrence (k:=3) (by decide) (by decide) hs,
    integral_recurrence (k:=4) (by decide) (by decide) hs,
    integral_recurrence (k:=5) (by decide) (by decide) hs,
    integral_recurrence (k:=6) (by decide) (by decide) hs]
  norm_num [value, rising, beta]
  field_simp [hn,hp] <;> ring

private def cutoff : ℝ → ℂ :=
  (Ioi (1:ℝ)).indicator (fun x => (beta 7 (Int.fract x):ℂ))

private theorem measurable_cutoff : Measurable cutoff :=
  (Complex.measurable_ofReal.comp ((continuous_beta 7).measurable.comp measurable_fract)).indicator measurableSet_Ioi

private theorem norm_cutoff (x : ℝ) : ‖cutoff x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (1:ℝ)
  · simpa only [cutoff, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs] using
      abs_beta_seven_le ⟨Int.fract_nonneg x,(Int.fract_lt_one _).le⟩
  · simp [cutoff, indicator_of_notMem hx]

private theorem mellin_eq (s : ℂ) : mellin cutoff (-s-6) = integral 7 s := by
  simp_rw [mellin, cutoff, ← indicator_smul, smul_eq_mul, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))]
  unfold integral integrand
  congr 1
  funext x
  rw [show -s-6-1=-s-7 by ring]
  exact mul_comm _ _

theorem differentiableAt_integral_seven {s : ℂ} (hs : -6<s.re) :
    DifferentiableAt ℂ (integral 7) s := by
  have hloc : LocallyIntegrable cutoff volume := by
    refine (locallyIntegrable_const (1:ℝ)).mono measurable_cutoff.aestronglyMeasurable ?_
    filter_upwards [] with x
    simpa using norm_cutoff x
  have htop : cutoff =O[atTop] (fun x : ℝ => x^(-(0:ℝ))) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simpa using norm_cutoff x
  have hbot : cutoff =O[𝓝[>] 0] (fun x : ℝ => x^(-(-s.re-7))) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx
    have hn : x ∉ Ioi (1:ℝ) := by
      change ¬1<x
      exact not_lt.mpr (show x<1 from hx).le
    simp [cutoff, indicator_of_notMem hn]
  have hm := mellin_differentiableAt_of_isBigO_rpow (s := -s-6)
    (hloc.locallyIntegrableOn _) htop (by change -s.re-6<0; linarith) hbot (by simp <;> norm_num)
  have he : integral 7 = (fun z : ℂ => mellin cutoff (-z-6)) := funext (fun z => (mellin_eq z).symm)
  rw [he]
  exact DifferentiableAt.comp (f := fun z : ℂ => -z-6) s hm (by fun_prop)

private theorem differentiable_rising (n : ℕ) : Differentiable ℂ (fun s => rising s n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih => exact ih.mul (differentiable_id.add_const (n:ℂ))

private theorem differentiableAt_value {s : ℂ} (hs : -6<s.re) (hs1 : s≠1) :
    DifferentiableAt ℂ value s := by
  have hd := (differentiableAt_const (1:ℂ)).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1)
  exact ((((hd.add_const (1/2)).add ((differentiable_rising 1 s).div_const 12)).sub
    ((differentiable_rising 3 s).div_const 720)).add ((differentiable_rising 5 s).div_const 30240)).sub
    ((differentiable_rising 7 s).mul (differentiableAt_integral_seven hs))

/-- The analytic continuation holds on every point, even on the boundary. -/
theorem zeta_eq_value_disk {s w : ℂ} (him : 1 ≤ s.im) (hw : w∈Metric.closedBall (FiniteDirichletTaylor.center s) 6) :
    riemannZeta w = value w := by
  let R : ℝ := 6+1/26
  let U := Metric.ball (FiniteDirichletTaylor.center s) R
  have hU : IsOpen U := Metric.isOpen_ball
  have hUc : IsPreconnected U := (convex_ball (FiniteDirichletTaylor.center s) R).isPreconnected
  have hdom (v : ℂ) (hv : v∈U) : -6 < v.re ∧ v ≠ 1 := by
    change v∈Metric.ball (FiniteDirichletTaylor.center s) R at hv
    rw [Metric.mem_ball, dist_eq_norm] at hv
    constructor
    · have h := (abs_le.mp (Complex.abs_re_le_norm (v-FiniteDirichletTaylor.center s))).1
      change -‖v-FiniteDirichletTaylor.center s‖ ≤ v.re-2 at h
      dsimp [R] at hv
      linarith
    · intro h
      subst v
      have hsq : ‖1-FiniteDirichletTaylor.center s‖^2=1+(s.im+5)^2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, FiniteDirichletTaylor.center]
        ring
      dsimp [R] at hv
      have hupper := pow_le_pow_left₀ (norm_nonneg (1-FiniteDirichletTaylor.center s)) hv.le 2
      nlinarith [sq_nonneg (s.im-1)]
  have hf : DifferentiableOn ℂ riemannZeta U :=
    fun v hv => (differentiableAt_riemannZeta (hdom v hv).2).differentiableWithinAt
  have hg : DifferentiableOn ℂ value U :=
    fun v hv => (differentiableAt_value (hdom v hv).1 (hdom v hv).2).differentiableWithinAt
  have he : EqOn riemannZeta value U := by
    apply (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hUc
      (show FiniteDirichletTaylor.center s ∈ U from Metric.mem_ball_self (by norm_num [R]))
    have hsc : 1 < (FiniteDirichletTaylor.center s).re := by norm_num [FiniteDirichletTaylor.center]
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsc] with v hv
    exact zeta_eq_value_right hv
  exact he (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (by norm_num [R])))

/-- The four-edge disk constant for the actual zeta function. -/
theorem diskMajorant {s : ℂ} {H : ℝ} (him : 1 ≤ s.im) (hH : s.im ≤ H) :
    DiskMajorant H s := by
  intro w hw
  rw [zeta_eq_value_disk him hw]
  exact norm_value_le him hH hw

#print axioms zeta_eq_value_right
#print axioms zeta_eq_value_disk
#print axioms diskMajorant

end RiemannResearch.Analysis.FourEdgeEulerMaclaurin

namespace RiemannResearch.Analysis.FourEdgeTaylorBounds

theorem derivatives_le {s : ℂ} {H : ℝ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ s.im) (hH : s.im ≤ H) :
    ‖deriv riemannZeta s‖ ≤ majorant H/margin ∧
    ‖deriv (deriv riemannZeta) s‖ ≤ 2*majorant H/margin^2 :=
  derivatives_le_of_disk hlo hhi him (FourEdgeEulerMaclaurin.diskMajorant him hH)

theorem taylor_zero_le {s : ℂ} {H : ℝ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ s.im) (hH : s.im ≤ H) (J : ℕ) :
    ‖exactReading 0 J s-riemannZeta s‖ ≤ majorant H*ratio^J/(1-ratio) :=
  taylor_zero_le_of_disk hlo hhi him (FourEdgeEulerMaclaurin.diskMajorant him hH) J

theorem taylor_one_le {s : ℂ} {H : ℝ} (hlo : -1 ≤ s.re) (hhi : s.re ≤ 2)
    (him : 1 ≤ s.im) (hH : s.im ≤ H) (J : ℕ) :
    ‖exactReading 1 J s-deriv riemannZeta s‖ ≤
      majorant H/6*ratio^J*((J:ℝ)+1-J*ratio)/(1-ratio)^2 :=
  taylor_one_le_of_disk hlo hhi him (FourEdgeEulerMaclaurin.diskMajorant him hH) J

end RiemannResearch.Analysis.FourEdgeTaylorBounds
