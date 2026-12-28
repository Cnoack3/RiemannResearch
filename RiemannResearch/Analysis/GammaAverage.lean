import RiemannResearch.Analysis.SignedSharp
import RiemannResearch.Analysis.ComplexLogIntegralBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Cancellation of the real gamma endpoint on a dyadic height interval

This implements the signed contour refinement for stationary twin recovery. The full
complex inverse integral is kept until the real observation selects its
imaginary part. The sine integral is bounded independently of the lower
frequency. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology
namespace RiemannResearch.Analysis.SignedSharp

def si (u t : ℝ) := Real.sin (u * t) / t

private theorem si_cont {A B : ℝ} (u : ℝ) (ha : 0 < A) (hb : A ≤ B) :
    ContinuousOn (si u) (uIcc A B) := by
  rw [uIcc_of_le hb]
  exact ContinuousOn.div (by fun_prop : ContinuousOn (fun t : ℝ => Real.sin (u * t)) (Icc A B))
    continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')

private theorem si_early {A B u : ℝ} (ha : 0 < A) (hab : A ≤ B) (hu : 0 < u)
    (h : B ≤ 1 / u) : |∫ t in A..B, si u t| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := u) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le hab] at ht
    have ht0 := ha.trans ht.1
    rw [si, Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    simpa only [abs_of_pos (mul_pos hu ht0)] using (Real.abs_sin_le_abs (x := u * t))
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    nlinarith [(le_div_iff₀ hu).mp h]

set_option maxHeartbeats 500000 in
-- The real quotient rule, the two applications of FTC and the endpoint comparison share a proof.
private theorem si_late {A B u : ℝ} (ha : 0 < A) (hab : A ≤ B) (hu : 0 < u)
    (h : 1 / u ≤ A) : |∫ t in A..B, si u t| ≤ 3 := by
  let F := fun t : ℝ => -Real.cos (u * t) / t
  let R := fun t : ℝ => Real.cos (u * t) / t ^ 2
  have hp (t : ℝ) (ht : t ∈ uIcc A B) : 0 < t := by
    rw [uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  have hi : IntervalIntegrable R volume A B := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.div (by fun_prop : ContinuousOn (fun t : ℝ => Real.cos (u * t)) (uIcc A B))
      (by fun_prop : ContinuousOn (fun t : ℝ => t ^ 2) (uIcc A B))
      (fun t ht => pow_ne_zero _ (hp t ht).ne')
  have hi' : IntervalIntegrable (fun t : ℝ => 1 / t ^ 2) volume A B := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.div continuousOn_const
      (by fun_prop : ContinuousOn (fun t : ℝ => t ^ 2) (uIcc A B))
      (fun t ht => pow_ne_zero _ (hp t ht).ne')
  have hR : |∫ t in A..B, R t| ≤ 1 / A := by
    have hx : (∫ t in A..B, 1 / t ^ 2) = -1 / B - -1 / A := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -1 / t) ?_ hi'
      intro t ht
      have hd := (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id' t) (hp t ht).ne'
      simpa [Pi.div_def] using! hd
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ hi').trans ?_
    · filter_upwards with t ht
      unfold R
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)
    · rw [hx, neg_div, neg_div]
      linarith [one_div_pos.mpr (ha.trans_le hab)]
  have hs : IntervalIntegrable (si u) volume A B := (si_cont u ha hab).intervalIntegrable
  have hx : (∫ t in A..B, u * si u t + R t) = F B - F A := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) ?_ ((hs.const_mul u).add hi)
    intro t ht
    have h0 := (hp t ht).ne'
    have hd := (((hasDerivAt_id' t).const_mul u).cos.neg).div (hasDerivAt_id' t) h0
    unfold F si R
    convert hd using 1 <;> first | rfl | (simp only [Pi.neg_apply]; field_simp; ring)
  rw [intervalIntegral.integral_add (hs.const_mul u) hi, intervalIntegral.integral_const_mul] at hx
  have hf (t : ℝ) (ht : A ≤ t) : |F t| ≤ 1 / A := by
    dsimp [F]
    rw [abs_div, abs_neg, abs_of_pos (ha.trans_le ht)]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (ha.trans_le ht).le).trans
      (one_div_le_one_div_of_le ha ht)
  have hr : 1 / A ≤ u := by
    apply (div_le_iff₀ ha).2
    linarith only [(div_le_iff₀ hu).mp h]
  apply (mul_le_mul_iff_of_pos_left hu).mp
  rw [show u * |∫ t in A..B, si u t| = |u * ∫ t in A..B, si u t| by rw [abs_mul, abs_of_pos hu]]
  obtain ⟨ha1, ha2⟩ := abs_le.mp (hf A le_rfl)
  obtain ⟨hb1, hb2⟩ := abs_le.mp (hf B hab)
  obtain ⟨hr1, hr2⟩ := abs_le.mp hR
  rw [abs_le]
  constructor <;> linarith only [ha1, ha2, hb1, hb2, hr1, hr2, hx, hr]

private theorem si_bound {T u : ℝ} (hT : 8 ≤ T) (hu : 0 < u) :
    |∫ t in (8 : ℝ)..T, si u t| ≤ 4 := by
  rcases le_total T (1 / u) with h|h
  · exact (si_early (by norm_num) hT hu h).trans (by norm_num)
  rcases le_total (1 / u) 8 with h'|h'
  · exact (si_late (by norm_num) hT hu h').trans (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (si_cont u (by norm_num : (0 : ℝ) < 8) h').intervalIntegrable
    (si_cont u (by positivity) h).intervalIntegrable]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (si_early (by norm_num) h' hu le_rfl)
    (si_late (by positivity) h hu le_rfl)).trans (by norm_num)


def endpoint (u t : ℝ) : ℂ :=
  Complex.exp (((u : ℂ) * I) * (t : ℂ)) * ((Real.log t - Real.log (2 * Real.pi) : ℝ) : ℂ)

private theorem endpoint_cont {A B : ℝ} (u : ℝ) (ha : 0 < A) (hab : A ≤ B) :
    ContinuousOn (endpoint u) (uIcc A B) := by
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  have ht0 : 0 < t := ha.trans_le ht.1
  have hc : ContinuousAt (fun r : ℝ =>
      ((Real.log r - Real.log (2 * Real.pi) : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log ht0.ne').sub continuousAt_const)
  exact ((by fun_prop : ContinuousAt
    (fun r : ℝ => Complex.exp (((u : ℂ) * I) * (r : ℂ))) t).mul hc).continuousWithinAt

theorem gamma_interval {U : ℝ} (hU : 10 ≤ U) (u : ℝ) :
    IntervalIntegrable (fun T => (gammaTerm T u).re) volume U (2 * U) := by
  have h8 : 8 ≤ 2 * U := by linarith
  have hi : IntervalIntegrable (endpoint u) volume 8 (2 * U) :=
    (endpoint_cont u (by norm_num) h8).intervalIntegrable
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hm : uIcc U (2 * U) ⊆ uIcc 8 (2 * U) := by
    rw [uIcc_of_le (show U ≤ 2 * U by linarith), uIcc_of_le h8]
    exact Icc_subset_Icc (by linarith) le_rfl
  exact (Complex.continuous_re.comp_continuousOn
    (continuousOn_const.mul (hc.mono hm) :
      ContinuousOn (fun T => (1 / (2 * Real.pi) : ℂ) * ∫ t in (8 : ℝ)..T, endpoint u t)
        (uIcc U (2 * U)))).intervalIntegrable

private theorem sine_part {T : ℝ} (hT : 8 ≤ T) (u : ℝ) :
    (∫ t in (8 : ℝ)..T, Complex.exp (((u : ℂ) * I) * (t : ℂ)) / (t : ℂ)).im =
     ∫ t in (8 : ℝ)..T, si u t := by
  have hI : IntervalIntegrable (fun t : ℝ =>
        Complex.exp (((u : ℂ) * I) * (t : ℂ)) / (t : ℂ)) volume 8 T := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
  refine (Complex.imCLM.intervalIntegral_comp_comm hI).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  change (Complex.exp (((u : ℂ) * I) * (t : ℂ)) / (t : ℂ)).im = si u t
  rw [show ((u : ℂ) * I) * (t : ℂ) = ((u * t : ℝ) : ℂ) * I by push_cast; ring]
  rw [Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im, si]

/-- Phase division by i selects precisely the sine part of the inverse integral. -/
theorem gamma_real {T u : ℝ} (hT : 8 ≤ T) (hu : 0 < u) :
    (gammaTerm T u).re =
      (1 / (2 * Real.pi)) * (((endpoint u T).im - (endpoint u 8).im -
        ∫ t in (8 : ℝ)..T, si u t) / u) := by
  rw [gammaTerm, Complex.integral_exp_mul_log_sub_eq 8 T u (2 * Real.pi)
    (by norm_num) (by linarith) hu.ne']
  have hn (z : ℂ) : ((1 / (2 * Real.pi) : ℂ) * (z / ((u : ℂ) * I))).re =
      (1 / (2 * Real.pi)) * (z.im / u) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, div_mul_eq_div_div z (u : ℂ) I, Complex.div_I, Complex.neg_re,
      Complex.mul_I_re, neg_neg, Complex.div_ofReal_im]
  rw [hn, Complex.sub_im, Complex.sub_im, sine_part hT] <;> rfl


private theorem endpoint_eight (u : ℝ) : |(endpoint u 8).im| ≤ 8 := by
  refine (Complex.abs_im_le_norm _).trans ?_
  have h1 := Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  have h2 := Real.log_le_log (by positivity : 0 < 2 * Real.pi)
    (show 2 * Real.pi ≤ 8 by linarith [Real.pi_lt_four])
  unfold endpoint
  rw [norm_mul, Complex.norm_exp, show (((u : ℂ) * I) * ((8 : ℝ) : ℂ)).re = 0 by simp,
    Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h2)]
  exact (sub_le_self _ h1).trans (Real.log_le_self (by norm_num))

set_option maxHeartbeats 600000 in
-- This bound combines two interval-integral comparisons with a moving endpoint.
/-- The real part of the gamma term gains a logarithm by averaging in height.
No cancellation of the imaginary part is required. -/
theorem gamma_average {U u : ℝ} (hU : 10 ≤ U) (hu : 0 < u)
    (huU : Real.log U ≤ U * u) :
    |∫ T in U..2 * U, (gammaTerm T u).re| ≤ 18 * U / u := by
  let c := 1 / (2 * Real.pi)
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc : c ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    (by linarith [Real.pi_gt_three])
  have h0 : 0 < U := by linarith
  have hh : U ≤ 2 * U := by linarith
  have hlog : Real.log (2 * U) ≤ 2 * (U * u) := by
    rw [Real.log_mul (by norm_num) h0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ U by linarith)]
  let F := fun T => (endpoint u T).im
  let G := fun T => (gammaTerm T u).re
  have hI : IntervalIntegrable (endpoint u) volume U (2 * U) :=
    (endpoint_cont u h0 hh).intervalIntegrable
  have hF : IntervalIntegrable F volume U (2 * U) :=
    (Complex.continuous_im.comp_continuousOn (endpoint_cont u h0 hh)).intervalIntegrable
  have hG : IntervalIntegrable G volume U (2 * U) := gamma_interval hU u
  have hmain : |∫ T in U..2 * U, F T| ≤ 6 * U := by
    have h : (∫ T in U..2 * U, F T) = (∫ T in U..2 * U, endpoint u T).im :=
      Complex.imCLM.intervalIntegral_comp_comm hI
    rw [h]
    refine (Complex.abs_im_le_norm _).trans ?_
    refine (Complex.norm_integral_exp_mul_log_sub_le U (2 * U) u (2 * Real.pi) hh
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_lt_four]) hu).trans ?_
    exact (div_le_iff₀ hu).mpr (by linarith only [hlog])
  have hrem : |∫ T in U..2 * U, G T - (c / u) * F T| ≤ 12 / u * U := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 12 / u) ?_).trans_eq ?_
    · intro T ht
      rw [uIoc_of_le hh] at ht
      have hT : 8 ≤ T := by linarith [ht.1]
      have he : G T - (c / u) * F T =
          -(c / u) * ((endpoint u 8).im + ∫ t in (8 : ℝ)..T, si u t) := by
        unfold G F c
        rw [gamma_real hT hu]
        ring
      rw [Real.norm_eq_abs, he, abs_mul, abs_neg, abs_of_pos (div_pos hc0 hu)]
      have hb := (abs_add_le _ _).trans (add_le_add (endpoint_eight u) (si_bound hT hu))
      refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ c / u)).trans ?_
      calc
        _ ≤ 1 / u * (8 + 4) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hu.le) (by norm_num)
        _ = _ := by ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hh), show 2 * U - U = U by ring]
  rw [intervalIntegral.integral_sub hG (hF.const_mul (c / u)),
    intervalIntegral.integral_const_mul] at hrem
  have hF' : |(c / u) * ∫ T in U..2 * U, F T| ≤ 6 * U / u := by
    rw [abs_mul, abs_of_pos (div_pos hc0 hu)]
    refine (mul_le_mul (div_le_div_of_nonneg_right hc hu.le)
      hmain (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  change |∫ T in U..2 * U, G T| ≤ _
  have h := abs_add_le ((∫ T in U..2 * U, G T) - (c / u) * ∫ T in U..2 * U, F T)
    ((c / u) * ∫ T in U..2 * U, F T)
  rw [sub_add_cancel] at h
  exact h.trans ((add_le_add hrem hF').trans_eq (by ring))

/-- info: 'RiemannResearch.Analysis.SignedSharp.gamma_average' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gamma_average

end RiemannResearch.Analysis.SignedSharp
