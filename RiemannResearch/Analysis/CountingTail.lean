import RiemannResearch.Analysis.MontgomeryGaussianSmoothing
import RiemannResearch.Analysis.MontgomeryIntervalIdentity
import RiemannResearch.Analysis.MontgomeryFormFactor
import RiemannResearch.Analysis.OrdinateTriangularIntegral
import RiemannResearch.Analysis.MontgomeryLocalMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# The inverse-square tail of Montgomery's form factor

Source: the prime Parseval rounding argument. For background on the form
factor, see Carneiro, Milinovich and Ramos, arXiv:2310.01913, (1.2)-(1.3).
We use the denominator T log T / (2π). All finite-height inequalities
here are independent of any asymptotic formula for the zeros.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.CountingTail
open MontgomeryFormFactor MontgomeryPoisson OrdinateCollisionCertificate
  MontgomeryGaussianSmoothing ActualZeroOrdinate

def left (T a : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (1-x) * formFactor T (a+x)

def right (T a : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, x * formFactor T (a+x)

def tent (T a : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (1-x) * (formFactor T (a+x) + formFactor T (a-x))

theorem tent_zero (T : ℝ) : tent T 0 = 2 * left T 0 := by
  unfold tent left
  simp_rw [zero_add, zero_sub, formFactor_even, ← two_mul,
    show ∀ x y : ℝ, (1-x) * (2*y) = 2*((1-x)*y) by intros; ring]
  rw [intervalIntegral.integral_const_mul]

private theorem cos_nonneg (v : ℝ) :
    0 ≤ ∫ x in (0:ℝ)..1, (1-x) * Real.cos (v*x) := by
  by_cases h : v = 0
  · have ha := half_integral_one_sub_div (R:=1) one_ne_zero
    simp only [div_one] at ha
    simp only [h, zero_mul, Real.cos_zero, mul_one, ha]
    norm_num
  · have ha := half_integral_weighted_cos (R:=1) one_ne_zero h
    simp only [div_one, mul_one, one_mul] at ha
    rw [ha]
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)

private theorem tent_expansion (T a : ℝ) :
    tent T a = (∑ i : Copies T, ∑ j : Copies T,
      let d := copyOrdinate T i - copyOrdinate T j
      let v := Real.log T * d
      2 * cauchyWeight d * Real.cos (a*v) *
        (∫ x in (0:ℝ)..1, (1-x)*Real.cos (v*x))) / (T*Real.log T/(2*Real.pi)) := by
  let d (i j : Copies T) := copyOrdinate T i - copyOrdinate T j
  let v (i j : Copies T) := Real.log T * d i j
  let g (i j : Copies T) (x : ℝ) :=
    2 * cauchyWeight (d i j) * Real.cos (a * v i j) *
      ((1-x)*Real.cos (v i j*x))
  have hg (i j : Copies T) : Continuous (g i j) := by unfold g; fun_prop
  have he (x : ℝ) :
      (1-x) * (formFactor T (a+x) + formFactor T (a-x)) =
      (∑ i, ∑ j, g i j x) / (T*Real.log T/(2*Real.pi)) := by
    rw [formFactor, formFactor, ← add_div, ← mul_div_assoc, pairSum_re_cos, pairSum_re_cos]
    congr 1
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (1-x) * (cauchyWeight (d i j) * Real.cos ((a+x)*Real.log T*d i j) +
      cauchyWeight (d i j) * Real.cos ((a-x)*Real.log T*d i j)) = g i j x
    rw [show (a+x)*Real.log T*d i j = a*v i j + v i j*x by unfold v; ring,
        show (a-x)*Real.log T*d i j = a*v i j - v i j*x by unfold v; ring,
        Real.cos_add, Real.cos_sub]
    unfold g
    ring
  unfold tent
  simp_rw [he]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => hg i j)).intervalIntegrable 0 1)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hg i j).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold g
  rw [intervalIntegral.integral_const_mul]

theorem tent_le {T : ℝ} (ht : 1 < T) (a : ℝ) : tent T a ≤ tent T 0 := by
  rw [tent_expansion, tent_expansion]
  have ht' : 0 < T := lt_trans zero_lt_one ht
  have hl := Real.log_pos ht
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => ?_) (by positivity)
  dsimp only
  rw [zero_mul, Real.cos_zero, mul_one]
  apply mul_le_mul_of_nonneg_right _ (cos_nonneg _)
  exact mul_le_of_le_one_right (by unfold cauchyWeight; positivity) (Real.cos_le_one _)

theorem tent_split (T a : ℝ) : tent T (a+1) = right T a + left T (a+1) := by
  have hF := continuous_formFactor T
  have h1 : Continuous (fun x : ℝ => (1-x)*formFactor T (a+1+x)) := by fun_prop
  have h2 : Continuous (fun x : ℝ => (1-x)*formFactor T (a+1-x)) := by fun_prop
  have h := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1)
    (fun x => x * formFactor T (a+x)) 1
  simp only [sub_self, sub_zero, ← add_sub_assoc] at h
  unfold tent left right
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _), h,
    add_comm]

/-- Exact interpolation remainder, including both integer endpoints. -/
theorem inverse_square_remainder {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (1-x)/a^2 + x/(a+1)^2 - 1/(a+x)^2 =
      x*(1-x)*(3*a^2+2*a+(2*a+1)*x)/(a^2*(a+1)^2*(a+x)^2) := by
  have h1 : a+1 ≠ 0 := by positivity
  have h2 : a+x ≠ 0 := by positivity
  field_simp
  ring

def cost (T x : ℝ) : ℝ := formFactor T x / x^2

private theorem icost (T : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (cost T) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact (continuous_formFactor T).continuousOn.div (by fun_prop) (fun x hx =>
    pow_ne_zero _ (lt_of_lt_of_le (lt_min ha hb) hx.1).ne')

theorem cell_bound {T a : ℝ} (ht : 1 < T) (ha : 0 < a) :
    (∫ y in a..a+1, cost T y) ≤ left T a / a^2 + right T a / (a+1)^2 := by
  have hc := continuous_formFactor T
  have hl : Continuous (fun x : ℝ => (1-x)*formFactor T (a+x)) := by fun_prop
  have hr : Continuous (fun x : ℝ => x*formFactor T (a+x)) := by fun_prop
  have hs := intervalIntegral.integral_comp_add_left (a:=(0:ℝ)) (b:=1) (cost T) a
  rw [add_zero] at hs
  rw [← hs, left, right, ← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_add ((hl.div_const _).intervalIntegrable _ _)
        ((hr.div_const _).intervalIntegrable _ _)]
  have hci : IntervalIntegrable (fun x : ℝ => cost T (a+x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hc.comp (continuous_const.add continuous_id)).continuousOn.div (by fun_prop)
      (fun x hx => pow_ne_zero _ (add_pos_of_pos_of_nonneg ha hx.1).ne')
  refine intervalIntegral.integral_mono_on zero_le_one hci
    (((hl.div_const _).add (hr.div_const _)).intervalIntegrable _ _) fun x hx => ?_
  have hx0 := hx.1
  have hx1 := sub_nonneg.mpr hx.2
  have he := inverse_square_remainder ha hx0
  have h : 1/(a+x)^2 ≤ (1-x)/a^2 + x/(a+1)^2 := by
    rw [← sub_nonneg, he]
    positivity
  change formFactor T (a+x) / (a+x)^2 ≤
    (1-x)*formFactor T (a+x) / a^2 + x*formFactor T (a+x)/(a+1)^2
  calc
    _ = (1/(a+x)^2)*formFactor T (a+x) := by ring
    _ ≤ ((1-x)/a^2 + x/(a+1)^2)*formFactor T (a+x) :=
      mul_le_mul_of_nonneg_right h (formFactor_nonneg ht _)
    _ = _ := by ring

private theorem left_nonneg {T : ℝ} (ht : 1 < T) (a : ℝ) : 0 ≤ left T a :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ hx =>
    mul_nonneg (sub_nonneg.mpr hx.2) (formFactor_nonneg ht _))

/-- Retain the initial partial tent and the unfinished final tent. -/
theorem prefix_bound {T : ℝ} (ht : 1 < T) (n : ℕ) :
    (∫ x in (1:ℝ)..(n:ℝ)+1, cost T x) + right T 0 +
      left T (n+1) / ((n:ℝ)+1)^2 ≤
    tent T 0 * ∑ j ∈ Finset.range (n+2), 1 / (j:ℝ)^2 := by
  induction n with
  | zero =>
    have h := tent_le ht (0+1)
    rw [tent_split] at h
    norm_num [Finset.sum_range_succ] at h ⊢
    exact h
  | succ n ih =>
    let a : ℝ := (n:ℝ)+1
    have ha : 0 < a := by unfold a; positivity
    have hc := cell_bound ht ha
    have hs := tent_le ht (a+1)
    rw [tent_split] at hs
    have hh := div_le_div_of_nonneg_right hs (sq_nonneg (a+1))
    rw [add_div] at hh
    rw [Nat.cast_succ, Finset.sum_range_succ, mul_add, Nat.cast_add, Nat.cast_ofNat,
      show (n:ℝ)+2 = a+1 by unfold a; ring, ← intervalIntegral.integral_add_adjacent_intervals
        (icost T zero_lt_one ha) (icost T ha (by positivity : 0 < a+1))]
    change (∫ x in (1:ℝ)..a, cost T x) + right T 0 + left T a / a^2 ≤ _ at ih
    rw [mul_one_div]
    linarith only [ih, hc, hh]

def spectral (T : ℝ) := ∫ x in Ioi (1:ℝ), cost T x

theorem cost_integrable {T : ℝ} (ht : 9 ≤ T) : IntegrableOn (cost T) (Ioi 1) := by
  obtain ⟨C,_,hb⟩ := MontgomeryLocalMass.exists_formFactor_le_log
  have hi : IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioi 1) := by
    simpa using integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  refine (hi.const_mul (C * Real.log T)).mono'
    (((continuous_formFactor T).measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards with x
  change ‖formFactor T x / x^2‖ ≤ C*Real.log T * (x^2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (formFactor_nonneg (by linarith : 1 < T) x) (sq_nonneg x)), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hb T x ht) (sq_nonneg x)

theorem spectral_bound {T : ℝ} (ht : 9 ≤ T) :
    spectral T ≤ tent T 0 * (Real.pi^2/6) - right T 0 := by
  have ht1 : 1 < T := by linarith
  have ht0 : 0 ≤ tent T 0 := by
    rw [tent_zero]
    exact mul_nonneg (by norm_num) (left_nonneg ht1 _)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 1 (cost_integrable ht) hn)
  filter_upwards with n
  have hp := prefix_bound ht1 n
  have hq := mul_le_mul_of_nonneg_left
    (hasSum_zeta_two.summable.sum_le_tsum (Finset.range (n+2))
      (fun i _ => by positivity)) ht0
  rw [hasSum_zeta_two.tsum_eq] at hq
  have hl := div_nonneg (left_nonneg ht1 ((n:ℝ)+1)) (sq_nonneg ((n:ℝ)+1))
  linarith only [hp,hq,hl]

#print axioms spectral_bound
end RiemannResearch.Analysis.CountingTail
