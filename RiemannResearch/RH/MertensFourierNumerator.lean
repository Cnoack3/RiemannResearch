import RiemannResearch.RH.MertensFourierKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Limit of the delayed numerator in the Mertens convolution

Source: the explicit parity convolution in the sparse energy note.
-/
noncomputable section
open Finset MeasureTheory Filter Topology
namespace RiemannResearch.RH.MertensFourierKernel

/-- Truncation at the height itself is harmless for an integrable numerator.
This statement does not apply to the Mertens function on the critical line. -/
theorem polynomial_cutoff (n : ℕ) (q : ℝ → ℂ) (hm : Measurable q)
    (hi : IntegrableOn q (Set.Ioi 0)) :
    Tendsto (fun Y : ℝ => ∫ u in Set.Ioc (0 : ℝ) Y, q u * phi n ((u : ℂ) / Y))
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), q u)) := by
  let C := ∑ j ∈ range (n+1), ‖coeff n j‖
  let f (Y : ℝ) := (Set.Iic Y).indicator (fun u : ℝ => q u * phi n ((u : ℂ) / Y))
  have hp : Continuous (phi n) := by unfold phi; fun_prop
  have hc : 0 ≤ C := by unfold C; positivity
  have ht : Tendsto (fun Y : ℝ => ∫ u in Set.Ioi (0 : ℝ), f Y u)
      atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), q u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := f) (f := q)
      (fun u => ‖q u‖ * C) ?_ ?_ (hi.norm.mul_const C) ?_
    · refine Eventually.of_forall fun Y => Measurable.aestronglyMeasurable ?_
      exact (hm.mul (hp.measurable.comp
        (Complex.measurable_ofReal.div_const (Y : ℂ)))).indicator measurableSet_Iic
    · filter_upwards [eventually_gt_atTop 0] with Y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      unfold f
      by_cases h : u ∈ Set.Iic Y
      · have hu0 := (Set.mem_Ioi.mp hu).le
        have hd : ‖(u : ℂ) / Y - 1‖ ≤ 1 := by
          rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, abs_le]
          have h₁ := (div_le_one hy).mpr (Set.mem_Iic.mp h)
          have h₂ := div_nonneg hu0 hy.le
          constructor <;> linarith
        rw [Set.indicator_of_mem h, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        unfold phi C
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hd)
      · rw [Set.indicator_of_notMem h, norm_zero]
        positivity
    · filter_upwards with u
      have hz : Tendsto (fun Y : ℝ => (u : ℂ) / Y) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_div] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            (show Tendsto (fun Y : ℝ => u / Y) atTop (𝓝 0) from
              tendsto_const_nhds.div_atTop tendsto_id)
      have hv := (hp.continuousAt.tendsto.comp hz).const_mul (q u)
      rw [normalized, mul_one] at hv
      refine hv.congr' ?_
      filter_upwards [eventually_ge_atTop u] with Y hy
      unfold f
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy)]
      rfl
  refine ht.congr' (Eventually.of_forall fun Y => ?_)
  unfold f
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]

private theorem shifted_int {ρ : ℂ} (hr : ρ.re = 1 / 2) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun u : ℝ => Complex.exp (-ρ * u) *
      ((max (u-c) 0 : ℝ) : ℂ)) (Set.Ioi 0) := by
  refine (integrable_weight 1).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' := (Set.mem_Ioi.mp hu).le
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re, hr, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, neg_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_right _ _), pow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (max_le (sub_le_self u hc) hu') (Real.exp_pos _).le

private theorem first_integrable {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    Integrable (fun u : ℝ => Complex.exp (-ρ * u) * (u : ℂ))
      (volume.restrict (Set.Ioi 0)) := by
  apply (shifted_int hr (le_refl 0)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [sub_zero, max_eq_left (Set.mem_Ioi.mp hu).le]

private theorem shift_character (ρ : ℂ) :
    Complex.exp (-ρ * (Real.log 2 : ℂ)) = (2 : ℂ)^(-ρ) := by
  rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat,
    Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), mul_comm]

private theorem first_integral {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-ρ * u) * (u : ℂ)) = 1 / ρ^2 := by
  have hn : ρ ≠ 0 := by intro h; rw [h, Complex.zero_re] at hr; norm_num at hr
  let E := fun u : ℝ => Complex.exp (-ρ * u)
  let f := fun u : ℝ => E u * (u : ℂ)
  let F := fun u : ℝ => -(E u + ρ * f u) / ρ^2
  have he : Integrable E (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_complex_Ioi (a := -ρ) (by rw [Complex.neg_re, hr]; norm_num) _
  have hf : Integrable f (volume.restrict (Set.Ioi 0)) := first_integrable hr
  have hF : IntegrableOn F (Set.Ioi 0) :=
    (he.add (hf.const_mul ρ)).neg.div_const _
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    have hd0 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
      have hx := (Complex.ofRealCLM.hasDerivAt (x := x))
      rw [show Complex.ofRealCLM 1 = 1 by simp] at hx
      exact hx
    have hd1 : HasDerivAt E (E x * (-ρ * 1)) x := (hd0.const_mul (-ρ)).cexp
    convert! ((hd1.add ((hd1.mul hd0).const_mul ρ)).neg.div_const (ρ^2)) using 1
    all_goals first | rfl | (unfold f; field_simp; ring)
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => hd x) hf hF
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hf ht
  simpa [F, f, E, neg_div] using h

/-- Shift the positive part by a real delay, keeping the exponential factor. -/
theorem delayed_integral {ρ : ℂ} (hr : ρ.re = 1 / 2) {c : ℝ} (hc : 0 ≤ c) :
    (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-ρ * u) *
      ((max (u-c) 0 : ℝ) : ℂ)) = Complex.exp (-ρ * c) * (1 / ρ^2) := by
  let f := fun u : ℝ => Complex.exp (-ρ * u) * ((max (u-c) 0 : ℝ) : ℂ)
  have he : f = (Set.Ioi c).indicator f := by
    funext u
    by_cases h : u ∈ Set.Ioi c
    · exact (Set.indicator_of_mem h f).symm
    rw [Set.indicator_of_notMem h]
    have hu : u ≤ c := le_of_not_gt h
    unfold f
    rw [max_eq_right (sub_nonpos.mpr hu), Complex.ofReal_zero, mul_zero]
  have hh := (measurePreserving_add_left volume c).setIntegral_preimage_emb
    (Homeomorph.addLeft c).measurableEmbedding f (Set.Ioi c)
  have hs : (c + ·) ⁻¹' Set.Ioi c = Set.Ioi 0 := by ext a; simp
  rw [hs] at hh
  change (∫ u in Set.Ioi (0 : ℝ), f u) = _
  rw [he, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hc), ← hh, ← first_integral hr,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold f
  rw [add_sub_cancel_left, max_eq_left (Set.mem_Ioi.mp ht).le, Complex.ofReal_add,
    mul_add, Complex.exp_add, mul_assoc]

/-- Transform of the numerator in the finite Fourier convolution. -/
theorem numerator_integral {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    (∫ u in Set.Ioi (0 : ℝ), Complex.exp (-ρ * u) *
      ((u : ℂ) - 2 * ((max (u - Real.log 2) 0 : ℝ) : ℂ))) =
        (1 - 2 * (2 : ℂ)^(-ρ)) / ρ^2 := by
  have hc : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hi := first_integrable hr
  have he := shift_character ρ
  simp_rw [mul_sub, show ∀ a b : ℂ, Complex.exp a * (2*b) = 2 * (Complex.exp a * b)
    from fun _ _ => mul_left_comm _ _ _]
  rw [integral_sub hi ((shifted_int hr hc).const_mul (2 : ℂ)), integral_const_mul,
    first_integral hr, delayed_integral hr hc, he]
  ring

/-- Polynomially windowed numerator at any critical-line frequency. -/
theorem numerator_limit (n : ℕ) {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    Tendsto (fun Y : ℝ => ∫ u in Set.Ioc (0 : ℝ) Y, Complex.exp (-ρ * u) *
      ((u : ℂ) - 2 * ((max (u - Real.log 2) 0 : ℝ) : ℂ)) * phi n ((u : ℂ)/Y))
        atTop (𝓝 ((1 - 2 * (2 : ℂ)^(-ρ))/ρ^2)) := by
  rw [← numerator_integral hr]
  refine polynomial_cutoff n (fun u : ℝ => Complex.exp (-ρ * u) *
    ((u : ℂ) - 2 * ((max (u - Real.log 2) 0 : ℝ) : ℂ))) (by fun_prop) ?_
  have hc : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hi := first_integrable hr
  simp_rw [mul_sub, show ∀ a b : ℂ, Complex.exp a * (2*b) = 2 * (Complex.exp a * b)
    from fun _ _ => mul_left_comm _ _ _]
  exact hi.sub ((shifted_int hr hc).const_mul (2 : ℂ))

end RiemannResearch.RH.MertensFourierKernel
