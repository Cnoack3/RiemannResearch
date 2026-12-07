import RiemannResearch.RH.NymanTrialBoundaryMoments
import RiemannResearch.RH.NymanLogarithmicTrialCost
import RiemannResearch.RH.NymanProjectionBoundaryTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Localizing the vanishing polynomial moments of finite trials -/

noncomputable section
open Filter Set MeasureTheory Polynomial
open scoped Topology
namespace RiemannResearch.RH.Burnol.Volterra.NymanRange
open ContinuousNyman

theorem tendsto_logCutoff {M : ℕ → ℝ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => logCutoff (M n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(Real.tendsto_log_atTop.comp hM).eventually_ge_atTop (max 1 b)] with n hn
  have h1 : 1 ≤ Real.log (M n) := (le_max_left _ _).trans hn
  have hb : b ≤ Real.log (M n) := (le_max_right _ _).trans hn
  unfold logCutoff
  linarith [Real.log_nonneg h1]

private theorem exp_tail {K : ℝ} (hK : 0 ≤ K) :
    (∫ t : ℝ, (Ioi K).indicator (fun t : ℝ => Real.exp (-(1/4 : ℝ)*t)) t
      ∂halfLineMeasure) = 4 * Real.exp (-K/4) := by
  rw [integral_indicator measurableSet_Ioi, halfLineMeasure, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hK), integral_exp_mul_Ioi (by norm_num)]
  ring_nf

private theorem power_tail {t W K : ℝ} (j : ℕ) (hW : 0 < W) (hj : 4*(j:ℝ) ≤ W)
    (hK : 0 ≤ K) (hKW : K ≤ W) (h : K ≤ t) :
    (t/W)^j * Real.exp (-t/2) ≤ Real.exp (-K/4) * Real.exp (-(1/4:ℝ)*t) := by
  have hh : t / W ≤ Real.exp ((t-K)/W) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_add_one hW.ne', div_le_div_iff_of_pos_right hW]
    linarith
  have he := pow_le_pow_left₀ (div_nonneg (hK.trans h) hW.le) hh j
  rw [← Real.exp_nat_mul] at he
  calc
    _ ≤ Real.exp ((j:ℝ)*((t-K)/W)) * Real.exp (-t/2) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h' : (j:ℝ) * ((t-K)/W) ≤ (t-K)/4 := by
        rw [← mul_div_assoc, div_le_iff₀ hW]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hj)]
      linarith

/-- One localized moment has a uniform discarded-tail cost. The plateau ends
at K and the window is observed on the larger time scale W. -/
theorem CostTrial.truncated_moment {ι : Type*} (x : CostTrial ι) {ρ : ℂ}
    (hr : ρ.re = 1/2) {j m : ℕ} (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ)
    (hj : j < m) (χ : ℝ → ℝ) (hχ : Measurable χ) (h01 : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    {K W : ℝ} (hK : 0 ≤ K) (hW : 0 < W) (hKW : K ≤ W) (hd : 4*(j:ℝ) ≤ W)
    (hflat : ∀ t ∈ Ioc 0 K, χ (t/W) = 1) :
    ‖windowPair (logImage x.vector) ρ.im W (fun u => (χ u * u^j : ℝ))‖ ≤
      4 * (x.mass * Real.exp (-K/2)) := by
  let f := fun t : ℝ => ((t/W : ℝ) : ℂ)^j * Complex.exp (-(ρ*t)) * x.amplitude t
  have hnorm (t : ℝ) (ht : 0 ≤ t) :
      ‖f t‖ = (t/W)^j * Real.exp (-t/2) * ‖x.amplitude t‖ := by
    simp only [f, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ht hW.le), Complex.norm_exp, Complex.neg_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hr,
      show -((1 / 2 : ℝ) * t) = -t / 2 by ring]
  have hf : Integrable f halfLineMeasure := x.power_integrable j (by rw [hr]; norm_num) W
  have hzero : (∫ t, f t ∂halfLineMeasure) = 0 := by
    have hid (t : ℝ) : f t = ((W : ℂ)⁻¹)^j *
        ((t : ℂ)^j * Complex.exp (-(ρ*t)) * x.amplitude t) := by
      simp only [f, Complex.ofReal_div]
      simp only [div_eq_mul_inv, mul_pow]
      ring
    simp_rw [hid, integral_const_mul, x.vanishing_moment hr hm hj, mul_zero]
  have hrep : windowPair (logImage x.vector) ρ.im W (fun u => (χ u*u^j : ℝ)) =
      ∫ t, f t * (χ (t/W) : ℂ) ∂halfLineMeasure := by
    unfold windowPair
    apply integral_congr_ae
    filter_upwards [x.lift_ae] with t ht
    have he : Complex.exp (-(ρ.im * Complex.I * t)) * (Real.exp (-t/2) : ℂ) =
        Complex.exp (-(ρ*t)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      conv_rhs => rw [← Complex.re_add_im ρ, hr]
      push_cast; ring
    rw [ht, Complex.ofReal_mul, Complex.ofReal_pow]
    dsimp [f]
    linear_combination x.amplitude t * (χ (t/W) : ℂ) * ((t/W:ℝ):ℂ)^j * he
  have hb (t : ℝ) : ‖(χ (t/W) : ℂ)‖ ≤ 1 := by simpa [abs_of_nonneg (h01 _).1] using (h01 (t/W)).2
  have hg : Integrable (fun t : ℝ => f t * (χ (t/W) : ℂ)) halfLineMeasure := by
    apply (hf.bdd_mul (f := fun t : ℝ => (χ (t / W) : ℂ))
      (Complex.measurable_ofReal.comp (hχ.comp (by fun_prop))).aestronglyMeasurable
      (.of_forall hb)).congr
    exact .of_forall fun t => mul_comm _ _
  rw [hrep, ← sub_zero (∫ t, _ ∂halfLineMeasure), ← hzero, ← integral_sub hg hf]
  let g := (Ioi K).indicator (fun t : ℝ => Real.exp (-(1/4:ℝ)*t))
  have hgi : Integrable g halfLineMeasure := by
    rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn, halfLineMeasure,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hK)]
    exact integrableOn_exp_mul_Ioi (by norm_num) K
  calc
    _ ≤ ∫ t, ‖f t * (χ (t/W) : ℂ) - f t‖ ∂halfLineMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (x.mass * Real.exp (-K/4)) * g t ∂halfLineMeasure := by
      apply integral_mono_ae (hg.sub hf).norm (hgi.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      by_cases h : t ≤ K
      · simp [g, not_lt.mpr h, hflat t ⟨ht,h⟩]
      · have hc : ‖(χ (t/W) : ℂ) - 1‖ ≤ 1 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr (h01 _).2)]
          linarith [(h01 (t/W)).1]
        change ‖f t * (χ (t/W) : ℂ) - f t‖ ≤ _
        rw [← mul_sub_one, norm_mul]
        simp only [g, indicator_of_mem (show t ∈ Ioi K from lt_of_not_ge h)]
        calc
          _ ≤ ‖f t‖ := mul_le_of_le_one_right (norm_nonneg _) hc
          _ ≤ _ := by
            rw [hnorm t ht.le]
            calc
              _ ≤ (Real.exp (-K/4) * Real.exp (-(1/4:ℝ)*t)) * x.mass := by
                exact mul_le_mul (power_tail j hW hd hK hKW (lt_of_not_ge h).le)
                  (x.amplitude_bound _) (norm_nonneg _) (by positivity)
              _ = _ := by ring
    _ = _ := by
      rw [integral_const_mul, show (∫ t, g t ∂halfLineMeasure) = _ from exp_tail hK,
        show -K/2 = -K/4 + -K/4 by ring, Real.exp_add]
      ring


/-- Smooth tests with a polynomial plateau of degree below the zero order
annihilate the growing trials asymptotically. -/
theorem localized_trial_tendsto {ι : ℕ → Type*} (x : (n : ℕ) → CostTrial (ι n))
    (hM : Tendsto (fun n => (x n).mass) atTop atTop) {ρ : ℂ} (hr : ρ.re = 1/2)
    {m : ℕ} (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta ρ)
    (p : ℝ[X]) (hp : p.natDegree < m) (χ : ContDiffBump (0 : ℝ)) (hout : χ.rOut = 1) :
    Tendsto (fun n => windowPair (logImage (x n).vector) ρ.im (logCutoff (x n).mass / χ.rIn)
      (fun t => (χ t * p.eval t : ℝ))) atTop (𝓝 0) := by
  let K := fun n => logCutoff (x n).mass
  let W := fun n => K n / χ.rIn
  have hK := tendsto_logCutoff hM
  have hW : Tendsto W atTop atTop := hK.atTop_div_const χ.rIn_pos
  let w := fun j (t : ℝ) => ((χ t * t^j : ℝ) : ℂ)
  have wc j : Continuous (w j) :=
    Complex.continuous_ofReal.comp (χ.continuous.mul (continuous_id.pow j))
  have ws j : HasCompactSupport (w j) := (χ.hasCompactSupport.mul_right).comp_left Complex.ofReal_zero
  have he j (hj : j < m) :
      Tendsto (fun n => windowPair (logImage (x n).vector) ρ.im (W n) (w j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun n => 4 * (Real.log (x n).mass)⁻¹) atTop (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hM)).const_mul 4)
    filter_upwards [hK.eventually_ge_atTop 0, hW.eventually_gt_atTop 0,
      hW.eventually_ge_atTop (4*(j:ℝ)), hM.eventually_gt_atTop 1] with n hk hw hd hn
    rw [← mass_exp_neg_cutoff hn]
    refine (x n).truncated_moment hr hm hj χ χ.continuous.measurable
      (fun _ => ⟨χ.nonneg, χ.le_one⟩) hk hw ?_ hd ?_
    · change K n ≤ K n / χ.rIn
      rw [le_div_iff₀ χ.rIn_pos]
      have hu := χ.rIn_lt_rOut
      rw [hout] at hu
      nlinarith [mul_nonneg hk (sub_nonneg.mpr hu.le)]
    · intro t ht
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (div_pos ht.1 hw),
        div_le_iff₀ hw]
      rw [show χ.rIn * W n = K n by dsimp only [W]; field_simp [χ.rIn_pos.ne']]
      exact ht.2
  have hsum := tendsto_finsetSum (Finset.range m) fun j hj =>
    (he j (Finset.mem_range.mp hj)).const_mul (p.coeff j : ℂ)
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  apply hsum.congr'
  filter_upwards [hW.eventually_gt_atTop 0] with n hn
  have hid (t : ℝ) : ((χ t * p.eval t : ℝ):ℂ) =
      ∑ j ∈ Finset.range m, (p.coeff j:ℂ) * w j t := by
    rw [Polynomial.eval_eq_sum_range' hp]
    simp only [Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, w, Complex.ofReal_pow]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold windowPair
  simp_rw [hid, Finset.mul_sum, ← integral_const_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    exact integral_congr_ae (.of_forall fun t => by ring)
  · intro j _
    apply ((windowPair_integrable (logImage (x n).vector) ρ.im hn.ne' (wc j) (ws j)).const_mul
      (p.coeff j : ℂ)).congr
    exact .of_forall fun t => by ring

end RiemannResearch.RH.Burnol.Volterra.NymanRange
