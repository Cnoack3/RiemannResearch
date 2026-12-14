import RiemannResearch.Analysis.PrimeLogResolvent
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The inverse quadratic branch in the sampled prime transform
Source: PRIME_RISE_GENERATING_FUNCTIONS.md, Sections 5 and 6.
The discriminant form avoids products of principal square roots.
-/
noncomputable section
open LSeries Filter
namespace RiemannResearch.Analysis.PrimeRuns

def heatRadicand (j : ℝ) (u : ℂ) : ℂ := (2 * (j:ℂ) + 1/2)^2 + 4 * (j:ℂ) * u

def inverseHeat (j : ℝ) (u : ℂ) := (heatRadicand j u).sqrt - 2 * (j:ℂ)

private theorem radicand_re (j : ℝ) (u : ℂ) :
    (heatRadicand j u).re = (2*j+1/2)^2 + 4*j*u.re := by
  simp [heatRadicand,sq,Complex.mul_re,Complex.mul_im]

private theorem radicand_pos {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    0 < (heatRadicand j u).re := by
  rw [radicand_re]
  positivity

private theorem root_sq {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    (heatRadicand j u).sqrt ^ 2 = heatRadicand j u := by
  have hn : heatRadicand j u ≠ 0 := fun h => by
    have := radicand_pos hj hu
    rw [h,Complex.zero_re] at this
    exact lt_irrefl _ this
  rw [sqrt_eq_exp hn,sq,← Complex.exp_add,add_halves,Complex.exp_log hn]

theorem inverseHeat_eq {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    inverseHeat j u + inverseHeat j u ^ 2 / (4*(j:ℂ)) =
      1/2 + 1/(16*(j:ℂ)) + u := by
  have hn : (j:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have he := root_sq hj hu
  unfold inverseHeat
  generalize (heatRadicand j u).sqrt = w at he ⊢
  unfold heatRadicand at he
  field_simp
  linear_combination 32*he

theorem inverseHeat_analytic {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    AnalyticAt ℂ (inverseHeat j) u := by
  have hr : AnalyticAt ℂ (heatRadicand j) u :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hs : AnalyticAt ℂ Complex.sqrt (heatRadicand j u) :=
    Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _
      (Or.inl (radicand_pos hj hu))
  exact (hs.comp hr).sub analyticAt_const

theorem inverseHeat_re_gt {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re)
    {b : ℝ} (hb : 0 ≤ b) (hh : (2*j+b)^2 < (2*j+1/2)^2 + 4*j*u.re) :
    b < (inverseHeat j u).re := by
  let w := (heatRadicand j u).sqrt
  have hs : (2*j+b)^2 < w.re^2 := by
    have he := congrArg Complex.re (root_sq hj hu)
    rw [sq,Complex.mul_re,radicand_re] at he
    change (2*j+b)^2 < (heatRadicand j u).sqrt.re^2
    nlinarith [sq_nonneg (heatRadicand j u).sqrt.im]
  have hw : 0 ≤ w.re := by
    unfold w
    rw [Complex.sqrt_eq_real_add_ite]
    split <;> simp <;> positivity
  have ht : 2*j+b < w.re := by nlinarith
  rw [inverseHeat,Complex.sub_re,show (2*(j:ℂ)).re = 2*j by simp]
  unfold w at ht
  linarith

theorem inverseHeat_half {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    1/2 < (inverseHeat j u).re :=
  inverseHeat_re_gt hj hu (by norm_num) (lt_add_of_pos_right _ (by positivity))

theorem inverseHeat_one {j : ℝ} (hj : 0 < j) {u : ℂ}
    (hu : 1 / 2 + 3 / (16 * j) < u.re) : 1 < (inverseHeat j u).re := by
  have hp : 0 < u.re := lt_trans (by positivity) hu
  apply inverseHeat_re_gt hj hp zero_le_one
  field_simp at hu
  nlinarith only [hu]

/-- Each single harmonic is meromorphic on its continuation half-plane. -/
theorem heatHarmonic_meromorphic {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    MeromorphicAt (fun w => deriv (inverseHeat j) w * primeLogResolvent (inverseHeat j w)) u :=
  (inverseHeat_analytic hj hu).deriv.meromorphicAt.mul
    ((primeLogResolvent_meromorphic (inverseHeat_half hj hu)).comp_analyticAt
      (inverseHeat_analytic hj hu))

theorem inverseHeat_growth {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    2*j*|u.im| ≤ ((inverseHeat j u).re + 2*j)^2 := by
  let w := (heatRadicand j u).sqrt
  have he : w^2 = heatRadicand j u := root_sq hj hu
  have hr : 0 < w.re*w.re - w.im*w.im := by
    have h := radicand_pos hj hu
    rw [← he,sq,Complex.mul_re] at h
    exact h
  have hi : w.re*w.im + w.im*w.re = 4*j*u.im := by
    have h := congrArg Complex.im he
    rw [sq,Complex.mul_im] at h
    simpa [heatRadicand,sq,Complex.mul_im,Complex.mul_re] using h
  rw [inverseHeat,Complex.sub_re,show (2*(j:ℂ)).re = 2*j by simp,sub_add_cancel]
  change 2*j*|u.im| ≤ w.re^2
  rcases le_total 0 u.im with hp | hn
  · rw [abs_of_nonneg hp]
    nlinarith only [hr,hi,sq_nonneg (w.re-w.im)]
  · rw [abs_of_nonpos hn]
    nlinarith only [hr,hi,sq_nonneg (w.re+w.im)]

/-- Only a bounded strip in the transform variable can meet a pole. -/
theorem inverseHeat_right_of_high {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re)
    {M : ℝ} (hh : (M+2*j)^2 < 2*j*|u.im|) : M < (inverseHeat j u).re := by
  have h := hh.trans_le (inverseHeat_growth hj hu)
  have hp := inverseHeat_half hj hu
  nlinarith

theorem heatHarmonic_analytic {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re)
    (hh : 1 < (inverseHeat j u).re) :
    AnalyticAt ℂ (fun w => deriv (inverseHeat j) w * primeLogResolvent (inverseHeat j w)) u := by
  have hc : abscissaOfAbsConv primeLog ≤ ((1:ℝ):EReal) :=
    abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      (primeLogResolvent_eq (s := (y:ℂ)) (by simpa using hy)).1
  have ha := inverseHeat_analytic hj hu
  have ht : AnalyticAt ℂ (LSeries primeLog) (inverseHeat j u) :=
    LSeries_analyticOnNhd _ _ (lt_of_le_of_lt hc (EReal.coe_lt_coe_iff.mpr hh))
  apply (ha.deriv.mul (ht.comp ha)).congr
  filter_upwards [(Complex.continuous_re.continuousAt.comp ha.continuousAt).eventually
      (lt_mem_nhds hh)] with w hw
  simp only [Pi.mul_apply, Function.comp_apply,(primeLogResolvent_eq hw).2]

theorem inverseHeat_deriv_eq {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    (inverseHeat j u + 2 * (j:ℂ)) * deriv (inverseHeat j) u = 2 * (j:ℂ) := by
  have h := (inverseHeat_analytic hj hu).differentiableAt.hasDerivAt
  have he : (fun w => (inverseHeat j w + 2 * (j:ℂ))^2) =ᶠ[nhds u] heatRadicand j := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hu)] with w hw
    rw [inverseHeat,sub_add_cancel]
    exact root_sq hj hw
  have hd : HasDerivAt (heatRadicand j) (4*(j:ℂ)) u := by
    have hd' := (((hasDerivAt_id' u).const_mul (4*(j:ℂ))).const_add
      ((2 * (j:ℂ) + 1/2)^2))
    rw [mul_one] at hd'
    exact hd'
  have heq := (((h.add_const (2*(j:ℂ))).pow 2).congr_of_eventuallyEq he.symm).unique hd
  norm_num at heq
  linear_combination heq / 2

theorem inverseHeat_deriv_le {j : ℝ} (hj : 0 < j) {u : ℂ} (hu : 0 < u.re) :
    ‖deriv (inverseHeat j) u‖ ≤ 1 := by
  have heq := inverseHeat_deriv_eq hj hu
  have hnorm := congrArg norm heq
  norm_num [norm_mul,Complex.norm_real,Real.norm_of_nonneg hj.le] at hnorm
  have hle : 2*j ≤ ‖inverseHeat j u + 2*(j:ℂ)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    have ht := inverseHeat_half hj hu
    rw [Complex.add_re, show (2*(j:ℂ)).re = 2*j by simp]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hle (norm_nonneg (deriv (inverseHeat j) u))]

#print axioms inverseHeat_deriv_le
#print axioms inverseHeat_growth
#print axioms heatHarmonic_analytic
#print axioms inverseHeat_eq
#print axioms inverseHeat_one
#print axioms heatHarmonic_meromorphic
end RiemannResearch.Analysis.PrimeRuns
