import RiemannResearch.RH.BurnolCayleyJensen
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted boundary logarithm from Jensen's inequality

Source: *Mellin sampling at zeta ordinates*, p. 7. Change angular variables
on each interior circle before Fatou. Only almost-everywhere convergence
in the real coordinate is then needed.
-/

noncomputable section
open Filter MeasureTheory Set Metric Real
open scoped Topology ENNReal
namespace RiemannResearch.Analysis.MellinSampleJensen

def angular (v t : ℝ) : ℝ := π + 2 * arctan (t / v)

def jac (v t : ℝ) : ℝ := (2*v) / (t^2 + v^2)

theorem angular_deriv {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasDerivAt (angular v) (jac v t) t := by
  have h := (((Real.hasDerivAt_arctan (t/v)).comp t
    ((hasDerivAt_id' t).div_const v)).const_mul 2).const_add π
  convert h using 1 <;> try rfl
  unfold jac
  field_simp
  ring

theorem angular_inj {v : ℝ} (hv : 0 < v) : InjOn (angular v) univ := by
  intro x _ y _ h
  unfold angular at h
  exact (div_left_inj' hv.ne').mp
    (arctan_injective (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (add_left_cancel h)))

theorem angular_sub (v : ℝ) : angular v '' univ ⊆ Ioc 0 (2 * π) := by
  rintro _ ⟨t, _, rfl⟩
  unfold angular
  constructor <;> linarith [neg_pi_div_two_lt_arctan (t/v), arctan_lt_pi_div_two (t/v)]

def loss (f : ℂ → ℂ) (r θ : ℝ) := -log ‖f (circleMap 0 r θ)‖

structure Disk (f : ℂ → ℂ) : Prop where
  analytic : ∀ z, ‖z‖ < 1 → AnalyticAt ℂ f z
  bounded : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ 1
  center : f 0 ≠ 0

variable {f : ℂ → ℂ} {r v : ℝ}

theorem Disk.onDisk (h : Disk f) (hr : 0 < r) (hr' : r < 1) :
    AnalyticOnNhd ℂ f (closedBall 0 |r|) := by
  intro z hz
  rw [mem_closedBall, dist_zero_right, abs_of_pos hr] at hz
  exact h.analytic z (hz.trans_lt hr')

theorem Disk.loss_nonneg (h : Disk f) (hr : 0 < r) (hr' : r < 1) (θ : ℝ) :
    0 ≤ loss f r θ := by
  have he := circleMap_mem_sphere' (0 : ℂ) r θ
  rw [mem_sphere, dist_zero_right, abs_of_pos hr] at he
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (h.bounded _ (he.trans_lt hr')))

theorem Disk.integrable_loss (h : Disk f) (hr : 0 < r) (hr' : r < 1) :
    IntegrableOn (loss f r) (Ioc 0 (2*π)) := by
  have hci : CircleIntegrable (fun z => log ‖f z‖) 0 r :=
    ((h.onDisk hr hr').mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by positivity : (0:ℝ) ≤ 2 * π)).mp hci).neg

theorem Disk.jensen (h : Disk f) (hr : 0 < r) (hr' : r < 1) :
    (∫ θ in Ioc 0 (2*π), loss f r θ) ≤ -(2*π) * log ‖f 0‖ := by
  have ha := h.onDisk hr hr'
  have hj : log ‖f 0‖ ≤ circleAverage (fun z => log ‖f z‖) 0 r := by
    rw [ha.circleAverage_log_norm hr.ne' h.center]
    apply le_add_of_nonneg_left
    apply finsum_nonneg
    intro z
    let D := MeromorphicOn.divisor f (closedBall 0 |r|)
    by_cases hz : D z = 0
    · simp [show MeromorphicOn.divisor f (closedBall 0 |r|) z = 0 from hz]
    have hm : z ∈ closedBall (0 : ℂ) |r| := D.supportWithinDomain hz
    have hp : 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha z
    apply mul_nonneg (by exact_mod_cast hp)
    rw [zero_sub, norm_neg]
    by_cases h0 : z = 0
    · simp [h0]
    rw [mem_closedBall, dist_zero_right, abs_of_pos hr] at hm
    rw [← div_eq_mul_inv]
    exact Real.log_nonneg ((one_le_div (norm_pos_iff.mpr h0)).mpr hm)
  rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (by positivity),
    le_inv_mul_iff₀ (by positivity : 0 < 2 * π)] at hj
  unfold loss
  rw [integral_neg, neg_mul]
  exact neg_le_neg hj

def pullLoss (f : ℂ → ℂ) (v r t : ℝ) := |jac v t| * loss f r (angular v t)

theorem Disk.pull_integral (h : Disk f) (hv : 0 < v) (hr : 0 < r) (hr' : r < 1) :
    (∫⁻ t, ‖pullLoss f v r t‖ₑ) ≤ ENNReal.ofReal (-(2*π) * log ‖f 0‖) := by
  have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (angular v) (jac v t) univ t :=
    fun t _ => (angular_deriv hv t).hasDerivWithinAt
  have hi := h.integrable_loss hr hr'
  have hp : Integrable (pullLoss f v r) := integrableOn_univ.mp
    ((integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd
      (angular_inj hv) (loss f r)).mp (hi.mono_set (angular_sub v)))
  have hnn : 0 ≤ᵐ[volume] pullLoss f v r :=
    Eventually.of_forall fun t => mul_nonneg (abs_nonneg _) (h.loss_nonneg hr hr' _)
  have he : (∫⁻ t, ‖pullLoss f v r t‖ₑ) = ENNReal.ofReal (∫ t, pullLoss f v r t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hp hnn]
    apply lintegral_congr_ae
    filter_upwards [hnn] with t ht
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [he]
  apply ENNReal.ofReal_le_ofReal
  have hc := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
    (angular_inj hv) (loss f r)
  simp only [setIntegral_univ, smul_eq_mul] at hc
  unfold pullLoss
  rw [← hc]
  exact (setIntegral_mono_set hi (Eventually.of_forall fun t => h.loss_nonneg hr hr' t)
    (Eventually.of_forall fun _ ht => angular_sub v ht)).trans (h.jensen hr hr')


/-- Fatou's lemma on the real line, with the Jacobian included. -/
theorem Disk.boundary (h : Disk f) (hv : 0 < v)
    (hc : ∀ᵐ t, ContinuousAt f (circleMap 0 1 (angular v t)) ∧
      f (circleMap 0 1 (angular v t)) ≠ 0) : Integrable (pullLoss f v 1) := by
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_strictMono_tendsto (1 : ℝ)
  let r (n : ℕ) := max (1/2) (u n)
  have hr (n) : 0 < r n := lt_max_of_lt_left (by norm_num)
  have hr' (n) : r n < 1 := max_lt (by norm_num) (hu n)
  have ht : Tendsto r atTop (𝓝 1) := by
    simpa only [r, show max (1/2 : ℝ) 1 = 1 by norm_num] using
      (tendsto_const_nhds (x := (1/2:ℝ))).max hu'
  apply integrable_of_tendsto (G := fun n => pullLoss f v (r n))
  · filter_upwards [hc] with t hct
    have hm : Tendsto (fun n => circleMap 0 (r n) (angular v t)) atTop
        (𝓝 (circleMap 0 1 (angular v t))) := by
      simp only [circleMap_zero]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const _
    exact (((hct.1.tendsto.comp hm).norm.log (norm_ne_zero_iff.mpr hct.2)).neg).const_mul _
  · intro n
    have hd : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (angular v) (jac v t) univ t :=
      fun t _ => (angular_deriv hv t).hasDerivWithinAt
    have hi : Integrable (pullLoss f v (r n)) := integrableOn_univ.mp
      ((integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd
        (angular_inj hv) (loss f (r n))).mp
          ((h.integrable_loss (hr n) (hr' n)).mono_set (angular_sub v)))
    exact hi.aestronglyMeasurable
  · have hb : ∀ᶠ n in atTop, (∫⁻ t, ‖pullLoss f v (r n) t‖ₑ) ≤
        ENNReal.ofReal (-(2*π) * log ‖f 0‖) :=
      Eventually.of_forall fun n => h.pull_integral hv (hr n) (hr' n)
    exact ne_of_lt (((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) hb)).trans_lt
      ENNReal.ofReal_lt_top)


open RiemannResearch.RH.Burnol

def upper (v : ℝ) (w : ℂ) := (v:ℂ) * Complex.I * (2 * cayley w - 1)

theorem analytic_upper (v : ℝ) {w : ℂ} (hw : w ≠ 1) :
    AnalyticAt ℂ (upper v) w := by
  have hc : AnalyticAt ℂ cayley w :=
    (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr hw.symm)
  exact analyticAt_const.mul ((analyticAt_const.mul hc).sub analyticAt_const)

theorem upper_pos (hv : 0 < v) {w : ℂ} (hw : ‖w‖ < 1) : 0 < (upper v w).im := by
  have hh := cayley_re_gt_half hw
  simp [upper, Complex.mul_im, Complex.mul_re]
  nlinarith

theorem circle_identity (x : ℝ) :
    (1 - circleMap 0 1 (π + 2 * arctan x)) * ((1 - (x:ℂ) * Complex.I) / 2) = 1 := by
  have hp : 0 < 1 + x^2 := by positivity
  have hsq := Real.sq_sqrt hp.le
  rw [circleMap_zero, Complex.ofReal_one, one_mul]
  let θ : ℝ := π + 2 * arctan x
  change (1 - Complex.exp ((θ : ℂ) * Complex.I)) * _ = _
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;>
    simp [θ, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul,
      Real.cos_arctan, Real.sin_arctan] <;>
    field_simp <;> nlinarith [congrArg (fun y : ℝ => x*y) hsq]

theorem boundary_point (hv : 0 < v) (t : ℝ) :
    circleMap 0 1 (angular v t) ≠ 1 ∧
    upper v (circleMap 0 1 (angular v t)) = (t : ℂ) := by
  have h := circle_identity (t/v)
  unfold angular upper
  constructor
  · intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  · rw [cayley, inv_eq_of_mul_eq_one_right h, Complex.ofReal_div]
    have hv' : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    field_simp
    linear_combination -t * Complex.I_sq

end RiemannResearch.Analysis.MellinSampleJensen
