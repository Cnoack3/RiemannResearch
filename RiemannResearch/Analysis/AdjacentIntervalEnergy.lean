/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Probability.DPPIntervalSpectrum
import RiemannResearch.Analysis.FourierL1L2Plancherel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Signed correlations in adjacent log intervals

Source: the moving mean-square problem, the unit interval Fourier transform
in DPPIntervalSpectrum and the ordinary L¹/L² Plancherel identity. Taking
an adjacent difference kills the constant mode. Only separations strictly
below two in the rescaled logarithmic variable survive.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators FourierTransform ENNReal
namespace RiemannResearch.Analysis.AdjacentInterval
open DPPSpectral

def tent (x : ℝ) : ℝ := max (1 - |x|) 0

def kernel (x : ℝ) : ℝ := 2 * tent x - tent (x - 1) - tent (x + 1)

theorem kernel_zero : kernel 0 = 2 := by norm_num [kernel, tent]

theorem kernel_of_far {x : ℝ} (hx : 2 ≤ |x|) : kernel x = 0 := by
  have hm := abs_sub_abs_le_abs_sub x 1
  have hp := abs_sub_abs_le_abs_sub x (-1)
  rw [sub_neg_eq_add, abs_neg] at hp
  rw [abs_one] at hm hp
  unfold kernel tent
  rw [max_eq_right (by linarith : 1 - |x| ≤ 0),
    max_eq_right (by linarith : 1 - |x - 1| ≤ 0),
    max_eq_right (by linarith : 1 - |x + 1| ≤ 0)]
  ring

def pulse (a t : ℝ) : ℝ := intervalMultiplier a t - intervalMultiplier (a + 1) t

private theorem prod_int (a b : ℝ) :
    Integrable (fun x => intervalMultiplier a x * intervalMultiplier b x) := by
  have h := (intervalMultiplier_integrable b).indicator
    (measurableSet_Ioc (a := a) (b := a + 1))
  apply h.congr
  filter_upwards with x
  by_cases hx : x ∈ Ioc a (a + 1) <;> simp [intervalMultiplier, hx, Set.indicator]

private theorem box_integral (a b : ℝ) :
    (∫ x : ℝ, intervalMultiplier a x * intervalMultiplier b x) = tent (a - b) := by
  have he (x : ℝ) : intervalMultiplier b x = intervalMultiplier a (x + (a - b)) := by
    have h : x ∈ Ioc b (b + 1) ↔ x + (a - b) ∈ Ioc a (a + 1) := by
      simp only [mem_Ioc]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    simp [intervalMultiplier, Set.indicator, ← h]
  calc
    _ = ∫ x : ℝ, intervalMultiplier a x * intervalMultiplier a (x + (a - b)) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (intervalMultiplier a x * ·) (he x)
    _ = _ := intervalMultiplier_overlap a (a - b)

private theorem pulse_integrable (a b : ℝ) :
    Integrable (fun x => pulse a x * pulse b x) := by
  simp only [pulse]
  simp_rw [sub_mul, mul_sub]
  exact ((prod_int a b).sub (prod_int a (b+1))).sub
    ((prod_int (a+1) b).sub (prod_int (a+1) (b+1)))

theorem pulse_integral (a b : ℝ) :
    (∫ x : ℝ, pulse a x * pulse b x) = kernel (a - b) := by
  simp only [pulse]
  simp_rw [sub_mul, mul_sub]
  have hi (u : ℝ) : Integrable (fun x => intervalMultiplier u x * intervalMultiplier b x -
      intervalMultiplier u x * intervalMultiplier (b+1) x) :=
    (prod_int u b).sub (prod_int u (b+1))
  rw [integral_sub (hi a) (hi (a+1)),
    integral_sub (prod_int a b) (prod_int a (b+1)),
    integral_sub (prod_int (a+1) b) (prod_int (a+1) (b+1))]
  simp only [box_integral, kernel, show a - (b + 1) = a - b - 1 by ring,
    show a + 1 - b = a - b + 1 by ring, add_sub_add_right_eq_sub]
  ring

variable {ι : Type*}

def difference (S : Finset ι) (q c : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ S, c i * pulse (q i) x

def correlation (S : Finset ι) (q c : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, c i * c j * kernel (q i - q j)

theorem difference_energy (S : Finset ι) (q c : ι → ℝ) :
    (∫ x : ℝ, difference S q c x ^ 2) = correlation S q c := by
  have hi (i j : ι) : Integrable (fun x => c i * c j * (pulse (q i) x * pulse (q j) x)) :=
    (pulse_integrable _ _).const_mul _
  have he (x : ℝ) : difference S q c x ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, c i * c j * (pulse (q i) x * pulse (q j) x) := by
    rw [difference, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum S (fun j _ => hi i j)]
  simp only [integral_const_mul, pulse_integral]

private theorem complex_box (a : ℝ) (p : ENNReal) :
    MemLp (fun t => (intervalMultiplier a t : ℂ)) p := by
  have he : (fun t => (intervalMultiplier a t : ℂ)) =
      (Ioc a (a+1)).indicator (fun _ => (1 : ℂ)) := by
    funext t
    by_cases h : t ∈ Ioc a (a+1) <;> simp [intervalMultiplier, Set.indicator, h]
  rw [he]
  apply memLp_indicator_const p measurableSet_Ioc
  exact Or.inr (by simp [Real.volume_Ioc])

theorem difference_memLp (S : Finset ι) (q c : ι → ℝ) (p : ENNReal) :
    MemLp (fun t => (difference S q c t : ℂ)) p := by
  simp only [difference, Complex.ofReal_sum, Complex.ofReal_mul, pulse, Complex.ofReal_sub]
  exact memLp_finsetSum S fun i _ =>
    ((complex_box (q i) p).sub (complex_box (q i + 1) p)).const_mul _

open Complex

private def oscillation (x t : ℝ) := exp (((-2 * Real.pi * t * x : ℝ) : ℂ) * I)

private theorem osc_int (x a : ℝ) :
    Integrable (fun t => oscillation x t * (intervalMultiplier a t : ℂ)) := by
  apply (memLp_one_iff_integrable.mp (complex_box a 1)).mono
  · exact (show Continuous (oscillation x) by unfold oscillation; fun_prop).aestronglyMeasurable.mul
      (complex_box a 1).1
  · exact Eventually.of_forall fun t => by
      rw [norm_mul, oscillation, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem osc_box (x a : ℝ) :
    (∫ t, oscillation x t * (intervalMultiplier a t : ℂ)) =
      exp (((2 * Real.pi * -x * (a + 1 / 2) : ℝ) : ℂ) * I) *
        (Real.sinc (Real.pi * -x) : ℂ) := by
  have h := fourier_intervalMultiplier a (-x)
  rw [neg_neg, Real.fourier_real_eq_integral_exp_smul, interval_fourier_phase] at h
  simpa only [smul_eq_mul, oscillation] using h

def wave (S : Finset ι) (q c : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i ∈ S, (c i : ℂ) * exp (I * t * (-q i : ℝ))

def response (u : ℝ) : ℂ :=
  exp (((-u / 2 : ℝ) : ℂ) * I) * (Real.sinc (u / 2) : ℂ) *
    (1 - exp (((-u : ℝ) : ℂ) * I))

private theorem box_pair (x a : ℝ) :
    (∫ t, oscillation x t * (intervalMultiplier a t : ℂ)) -
    (∫ t, oscillation x t * (intervalMultiplier (a + 1) t : ℂ)) =
      response (2 * Real.pi * x) * exp (I * ((2 * Real.pi * x : ℝ) : ℂ) * (-a : ℝ)) := by
  rw [osc_box, osc_box, response,
    show Real.pi * -x = -(2 * Real.pi * x / 2) by ring, Real.sinc_neg,
    show 2 * Real.pi * -x * (a + 1 + 1/2) = 2 * Real.pi * -x * (a + 1/2) +
      -(2 * Real.pi * x) by ring, Complex.ofReal_add, add_mul, exp_add]
  have he : exp (((2 * Real.pi * -x * (a + 1/2) : ℝ) : ℂ) * I) =
      exp (((-(2 * Real.pi * x) / 2 : ℝ) : ℂ) * I) *
        exp (I * ((2 * Real.pi * x : ℝ) : ℂ) * (-a : ℝ)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

theorem difference_fourier (S : Finset ι) (q c : ι → ℝ) (x : ℝ) :
    𝓕 (fun t => (difference S q c t : ℂ)) x =
      response (2 * Real.pi * x) * wave S q c (2 * Real.pi * x) := by
  let f (i : ι) (t : ℝ) := (c i : ℂ) * (oscillation x t * (intervalMultiplier (q i) t : ℂ) -
    oscillation x t * (intervalMultiplier (q i + 1) t : ℂ))
  have he (t : ℝ) : oscillation x t * (difference S q c t : ℂ) = ∑ i ∈ S, f i t := by
    rw [difference, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_mul, pulse, Complex.ofReal_sub]
    unfold f
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t, oscillation x t * (difference S q c t : ℂ)) = _
  simp_rw [he]
  have hfi (i : ι) (_ : i ∈ S) : Integrable (f i) :=
    ((osc_int x (q i)).sub (osc_int x (q i + 1))).const_mul (c i : ℂ)
  rw [integral_finsetSum S hfi, wave, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [integral_const_mul, integral_sub (osc_int _ _) (osc_int _ _), box_pair]
  ring

theorem response_lower {u : ℝ} (hu : 1 / 2 ≤ u) (hu' : u ≤ 1) :
    1 / 8 ≤ ‖response u‖ := by
  have hu0 : 0 < u := by linarith
  have hπ := Real.pi_gt_three
  have hx (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : x / 2 ≤ Real.sin x := by
    have h := Real.mul_le_sin hx0.le (show x ≤ Real.pi / 2 by linarith)
    have he : 1 / 2 ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right he hx0.le]) h
  have hA : 1 / 2 ≤ |Real.sinc (u / 2)| := by
    apply le_trans _ (le_abs_self _)
    rw [Real.sinc_of_ne_zero (by positivity), le_div_iff₀ (by positivity)]
    linarith only [hx (u / 2) (by linarith) (by linarith)]
  have hB : 1 / 4 ≤ ‖1 - exp (((-u : ℝ) : ℂ) * I)‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [sub_im, one_im, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      add_im, Complex.ofReal_im, mul_I_im, Complex.ofReal_re, Real.sin_neg]
    apply le_trans _ (le_abs_self _)
    linarith only [hx u hu0 hu',hu]
  rw [response, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (by norm_num : (1 : ℝ) / 8 ≤ 1 / 2 * (1 / 4)).trans
    (mul_le_mul hA hB (by norm_num) (abs_nonneg _))

/-- A finite signed local bound suffices, with an absolute constant. -/
theorem wave_energy_le (S : Finset ι) (q c : ι → ℝ) {T : ℝ} (ht : 0 < T) :
    (∫ t in T / 2..T, ‖wave S q c (t / T)‖ ^ 2) ≤
      128 * Real.pi * T * correlation S q c := by
  let g := fun x => (difference S q c x : ℂ)
  let F := fun x => ‖𝓕 g x‖ ^ 2
  let a := (2 * Real.pi * T)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hg := memLp_one_iff_integrable.mp (difference_memLp S q c 1)
  have h2 := difference_memLp S q c 2
  have hf2 : MemLp (𝓕 g) 2 :=
    (Lp.memLp (𝓕 (h2.toLp g) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq
      (fourier_toLp_ae_eq_of_integrable hg h2)
  have hi := (memLp_two_iff_integrable_sq_norm hf2.1).mp hf2
  have hpl : (∫ x, F x) = correlation S q c := by
    unfold F g
    rw [integral_norm_sq_fourier_of_integrable hg h2]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, difference_energy]
  have hb : (∫ t in T / 2..T, F (a * t)) ≤ 2 * Real.pi * T * correlation S q c := by
    rw [intervalIntegral.integral_comp_mul_left F ha.ne', smul_eq_mul,
      show a⁻¹ = 2 * Real.pi * T by unfold a; rw [inv_inv]]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← hpl, intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left
      (show T / 2 ≤ T by linarith) ha.le)]
    exact setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
  have hc : Continuous (fun t => F (a * t)) := by
    unfold F g
    simp_rw [difference_fourier]
    unfold response wave
    fun_prop
  have hw : Continuous (fun t => ‖wave S q c (t / T)‖ ^ 2) := by
    unfold wave
    fun_prop
  calc
    _ ≤ (∫ t in T / 2..T, 64 * F (a * t)) := by
      apply intervalIntegral.integral_mono_on (by linarith) (hw.intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _)
      intro t hit
      have hz : 2 * Real.pi * (a * t) = t / T := by
        unfold a
        field_simp
      have h := response_lower ((le_div_iff₀ ht).mpr
        (show 1 / 2 * T ≤ t by linarith only [hit.1])) ((div_le_one ht).mpr hit.2)
      change ‖wave S q c (t / T)‖ ^ 2 ≤ 64 * ‖𝓕 g (a * t)‖ ^ 2
      unfold g
      rw [difference_fourier, hz, norm_mul, mul_pow]
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) h 2
      linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖wave S q c (t / T)‖)]
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      linarith only [hb]

def localPairs [DecidableEq ι] (S : Finset ι) (q c : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => |q i - q j| < 2),
    c i * c j * kernel (q i - q j)

theorem correlation_split [DecidableEq ι] (S : Finset ι) (q c : ι → ℝ) :
    correlation S q c = localPairs S q c + 2 * ∑ i ∈ S, c i ^ 2 := by
  unfold correlation localPairs
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_erase_add _ _ hi, Finset.sum_filter, sub_self, kernel_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · rfl
    · rw [kernel_of_far (not_lt.mp h), mul_zero]
  · ring

/--
info: 'RiemannResearch.Analysis.AdjacentInterval.wave_energy_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wave_energy_le

end RiemannResearch.Analysis.AdjacentInterval
