/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SineMarginalContour
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.SineFredholmSurvival
import RiemannResearch.Analysis.GUEHermiteOrdinaryVoid
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import RiemannResearch.Analysis.SignedPrimeTwoGapPalm
import RiemannResearch.Analysis.DyadicFirstGapContourTransform
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # A second integration of the sine Fredholm contour

Source: the requested Pareto–Mellin comparison. Integrating the reduced
Palm survival gives the ordinary void. Both transforms are kept at a
finite upper endpoint.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.HarmonicGap
open Set SinePalmGapBlockSieve PrimeCountingWindow SinePalmFirstGapContour
open OrdinateLagPhase DyadicFirstGapContour

def voidTransform (q R : ℝ) : ℂ :=
  ∫ u in Ioc (0:ℝ) R, (sineFredholmVoid u : ℂ) * phase q u

private theorem phase_cont (q : ℝ) : Continuous (phase q) := by
  unfold phase
  fun_prop

private theorem phase_deriv (q x : ℝ) :
    HasDerivAt (phase q) ((q:ℂ) * Complex.I * phase q x) x := by
  have h := ((hasDerivAt_id' x).ofReal_comp.const_mul
    ((q : ℂ)*Complex.I)).cexp
  have he : phase q = (fun t : ℝ => Complex.exp (((q:ℂ)*Complex.I)*(t:ℂ))) := by
    funext t
    unfold phase
    congr 1
    push_cast
    ring
  rw [he]
  simpa only [Complex.ofReal_one,mul_one,
    mul_comm (Complex.exp _)] using h

private theorem void_cont {R : ℝ} :
    ContinuousOn sineFredholmVoid (Icc 0 R) := by
  intro u hu
  exact (sineFredholmVoid_hasDerivWithinAt hu.1).continuousWithinAt.mono
    (fun _ ht => ht.1)

private theorem void_int (q R : ℝ) :
    IntegrableOn (fun u => (sineFredholmVoid u : ℂ) * phase q u) (Ioc 0 R) := by
  have hc : ContinuousOn (fun u => (sineFredholmVoid u : ℂ) * phase q u) (Icc 0 R) :=
    (Complex.continuous_ofReal.comp_continuousOn void_cont).mul (phase_cont q).continuousOn
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- The second integration keeps the ordinary Fredholm boundary at R. -/
theorem fredholm_second (q : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    fredholmIntegral q R = 1 + (q:ℂ) * Complex.I -
      (q:ℂ) * Complex.I * ((sineFredholmVoid R : ℂ) * phase q R) -
      (q:ℂ)^2 * voidTransform q R := by
  have hu : ContinuousOn (fun t => (sineFredholmVoid t : ℂ)) (uIcc 0 R) := by
    rw [uIcc_of_le hr]
    exact Complex.continuous_ofReal.comp_continuousOn void_cont
  have hv : ContinuousOn (phase q) (uIcc 0 R) := (phase_cont q).continuousOn
  have hd (x : ℝ) (hx : x ∈ Ioo (min 0 R) (max 0 R)) :
      HasDerivAt (fun t => (sineFredholmVoid t : ℂ)) (-(palmTwoGapVoid 0 x : ℂ)) x := by
    rw [min_eq_left hr] at hx
    simpa only [Complex.ofReal_neg] using (sineFredholmVoid_hasDerivAt hx.1).ofReal_comp
  have hi : IntervalIntegrable (fun t => -(palmTwoGapVoid 0 t : ℂ)) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
    exact ((integrableOn_palm_survival.mono_set
      (show Ioc (0:ℝ) R ⊆ Ioi 0 from fun _ h => h.1)).ofReal).neg
  have hj : IntervalIntegrable (fun t => (q:ℂ) * Complex.I * phase q t) volume 0 R :=
    (continuous_const.mul (phase_cont q)).intervalIntegrable _ _
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu hv hd (fun x _ => phase_deriv q x) hi hj
  simp only [neg_mul,intervalIntegral.integral_neg,sineFredholmVoid_zero,
    Complex.ofReal_one,one_mul,show phase q 0 = 1 by simp [phase]] at he
  have hswap (u : ℝ) : (sineFredholmVoid u : ℂ) * ((q:ℂ) * Complex.I * phase q u) =
      (q:ℂ) * Complex.I * ((sineFredholmVoid u : ℂ) * phase q u) := by ring
  simp_rw [hswap,intervalIntegral.integral_const_mul] at he
  have hval : (∫ u in (0:ℝ)..R, (palmTwoGapVoid 0 u : ℂ) * phase q u) =
      (q:ℂ)*Complex.I * voidTransform q R -
        (sineFredholmVoid R : ℂ)*phase q R + 1 := by
    rw [voidTransform,← intervalIntegral.integral_of_le hr,he]
    ring
  rw [fredholmIntegral,hval]
  linear_combination (q:ℂ)^2 * voidTransform q R * Complex.I_sq

private theorem exp_bound {R : ℝ} (hr : 0 ≤ R) :
    (∫ u in Ioc (0:ℝ) R, Real.exp (-u)) ≤ 1 := by
  have h (x : ℝ) (_ : x ∈ uIcc 0 R) :
      HasDerivAt (fun u => -Real.exp (-u)) (Real.exp (-x)) x := by
    have hh := ((hasDerivAt_id' x).neg.exp).neg
    simp only [mul_neg_one,neg_neg] at hh
    exact hh
  rw [← intervalIntegral.integral_of_le hr, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-t))).intervalIntegrable _ _)]
  simp only [neg_zero,Real.exp_zero]
  linarith [Real.exp_pos (-R)]

private theorem exp_first_bound {R : ℝ} (hr : 0 ≤ R) :
    (∫ u in Ioc (0:ℝ) R, u * Real.exp (-u)) ≤ 1 := by
  have h (x : ℝ) (_ : x ∈ uIcc 0 R) :
      HasDerivAt (fun u => -(u+1)*Real.exp (-u)) (x*Real.exp (-x)) x := by
    have hu : HasDerivAt (fun u : ℝ => -(u+1)) (-1) x := ((hasDerivAt_id' x).add_const 1).neg
    have hv : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-x)*(-1)) x :=
      (hasDerivAt_id' x).neg.exp
    rw [show x * Real.exp (-x) =
      -1 * Real.exp (-x) + -(x+1) * (Real.exp (-x)*(-1)) by ring]
    exact hu.mul hv
  rw [← intervalIntegral.integral_of_le hr, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous (fun t : ℝ => t * Real.exp (-t))).intervalIntegrable _ _)]
  simp only [neg_zero,Real.exp_zero,zero_add,mul_one]
  linarith [show 0 ≤ (R+1)*Real.exp (-R) by positivity]

theorem voidTransform_norm (q : ℝ) {R : ℝ} (hr : 0 ≤ R) : ‖voidTransform q R‖ ≤ 1 := by
  apply le_trans _ (exp_bound hr)
  apply norm_integral_le_of_norm_le
    (Continuous.integrableOn_Icc (by fun_prop :
      Continuous (fun u : ℝ => Real.exp (-u))) |>.mono_set Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hh := sineFredholmVoid_bounds hu.1.le
  rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
  exact hh.2

theorem voidTransform_im (q : ℝ) {R : ℝ} (hr : 0 ≤ R) :
    |(voidTransform q R).im| ≤ |q| := by
  have he : (voidTransform q R).im =
      ∫ u in Ioc (0:ℝ) R, ((sineFredholmVoid u : ℂ)*phase q u).im :=
    (Complex.imCLM.integral_comp_comm (void_int q R)).symm
  rw [he,← Real.norm_eq_abs]
  refine le_trans ?_ (show |q| * (∫ u in Ioc (0:ℝ) R, u * Real.exp (-u)) ≤ |q| from
    mul_le_of_le_one_right (abs_nonneg _) (exp_first_bound hr))
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le
    (Continuous.integrableOn_Icc (by fun_prop :
      Continuous (fun u : ℝ => |q| * (u * Real.exp (-u)))) |>.mono_set Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hh := sineFredholmVoid_bounds hu.1.le
  rw [Complex.im_ofReal_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh.1,phase,
    mul_comm Complex.I,Complex.exp_ofReal_mul_I_im]
  have hx : |Real.sin (q*u)| ≤ |q| * u := by
    simpa only [abs_mul,abs_of_nonneg hu.1.le] using (Real.abs_sin_le_abs (x := q*u))
  exact (mul_le_mul hh.2 hx (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem exp_next {R : ℝ} (hr : 0 ≤ R) (n : ℕ) :
    (∫ u in Ioc (0:ℝ) R, u^(n+1)*Real.exp (-u)) ≤
      ((n+1:ℕ):ℝ) * (∫ u in Ioc (0:ℝ) R, u^n*Real.exp (-u)) := by
  have h (x : ℝ) (_ : x ∈ uIcc 0 R) :
      HasDerivAt (fun u => -(u^(n+1))*Real.exp (-u))
        (x^(n+1)*Real.exp (-x) - ((n+1:ℕ):ℝ)*(x^n*Real.exp (-x))) x := by
    have hu : HasDerivAt (fun t : ℝ => -(t^(n+1))) (-(((n+1:ℕ):ℝ) * x^n)) x := by
      exact (hasDerivAt_pow (n+1) x).neg
    have hv : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-x)*(-1)) x :=
      (hasDerivAt_id' x).neg.exp
    rw [show x^(n+1)*Real.exp (-x) - ((n+1:ℕ):ℝ)*(x^n*Real.exp (-x)) =
      -(((n+1:ℕ):ℝ) * x^n)*Real.exp (-x) + -(x^(n+1)) * (Real.exp (-x)*(-1)) by ring]
    exact hu.mul hv
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous (fun u : ℝ =>
      u^(n+1)*Real.exp (-u) - ((n+1:ℕ):ℝ)*(u^n*Real.exp (-u)))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun u : ℝ => u^(n+1)*Real.exp (-u))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun u : ℝ =>
      ((n+1:ℕ):ℝ)*(u^n*Real.exp (-u)))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le hr] at he
  simp only [zero_pow (Nat.succ_ne_zero _),neg_zero,zero_mul,sub_zero] at he
  exact sub_nonpos.mp (he.le.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le))

private theorem trig_diff {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x - Real.cos (2*x) ≤ 3/2 * x^2 ∧
      2 * Real.sin x - Real.sin (2*x) ≤ x^3 := by
  have ha := Real.abs_sin_le_abs (x := x/2)
  have hs := mul_self_le_mul_self (abs_nonneg _) ha
  rw [← sq,← sq,sq_abs,sq_abs] at hs
  have hh := Real.cos_two_mul (x/2)
  rw [show 2*(x/2) = x by ring] at hh
  have hq : 1 - Real.cos x ≤ x^2/2 := by
    linarith only [hs,hh,Real.sin_sq_add_cos_sq (x/2)]
  have hn := sub_nonneg.mpr (Real.cos_le_one x)
  rw [Real.cos_two_mul,Real.sin_two_mul]
  constructor
  · linarith only [hq,sq_nonneg (1-Real.cos x)]
  · linarith only [mul_le_mul_of_nonneg_left (Real.sin_le hx) hn,
      mul_le_mul_of_nonneg_left hq hx]

/-- Simultaneous contrasts of the ordinary sine Fredholm transform. -/
theorem void_contrasts {q R : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ R) :
    (voidTransform q R).re - (voidTransform (2*q) R).re ≤ 3*q^2 ∧
      2*(voidTransform q R).im - (voidTransform (2*q) R).im ≤ 6*q^3 := by
  have h2 := exp_next hr 1
  have h3 := exp_next hr 2
  norm_num at h2 h3
  have hp : (∫ u in Ioc (0:ℝ) R, u^2*Real.exp (-u)) ≤ 2 := by
    linarith only [h2,exp_first_bound hr]
  have hp' : (∫ u in Ioc (0:ℝ) R, u^3*Real.exp (-u)) ≤ 6 := by
    linarith only [h3,hp]
  have hre (w : ℝ) : (voidTransform w R).re =
      ∫ u in Ioc (0:ℝ) R, ((sineFredholmVoid u : ℂ)*phase w u).re :=
    (Complex.reCLM.integral_comp_comm (void_int w R)).symm
  have him (w : ℝ) : (voidTransform w R).im =
      ∫ u in Ioc (0:ℝ) R, ((sineFredholmVoid u : ℂ)*phase w u).im :=
    (Complex.imCLM.integral_comp_comm (void_int w R)).symm
  have ri (w : ℝ) : IntegrableOn (fun u => ((sineFredholmVoid u : ℂ)*phase w u).re)
      (Ioc 0 R) := (void_int w R).re
  have ii (w : ℝ) : IntegrableOn (fun u => ((sineFredholmVoid u : ℂ)*phase w u).im)
      (Ioc 0 R) := (void_int w R).im
  constructor
  · rw [hre,hre,← integral_sub (ri q) (ri (2*q))]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hp
      (show 0 ≤ 3/2 * q^2 by positivity)).trans_eq (by ring))
    rw [← integral_const_mul]
    apply integral_mono_ae ((ri q).sub (ri (2*q)))
      ((by fun_prop : Continuous (fun u : ℝ =>
        (3/2*q^2)*(u^2*Real.exp (-u)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hh := sineFredholmVoid_bounds hu.1.le
    simp only [Pi.sub_apply,Complex.re_ofReal_mul,phase,mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re,mul_assoc (2:ℝ) q,← mul_sub]
    calc
      _ ≤ sineFredholmVoid u * (3/2 * (q*u)^2) :=
        mul_le_mul_of_nonneg_left (trig_diff (mul_nonneg hq hu.1.le)).1 hh.1
      _ ≤ Real.exp (-u) * (3/2 * (q*u)^2) :=
        mul_le_mul_of_nonneg_right hh.2 (by positivity)
      _ = _ := by ring
  · rw [him,him,← integral_const_mul,← integral_sub ((ii q).const_mul (2:ℝ))
      (ii (2*q))]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hp' (pow_nonneg hq 3)).trans_eq (by ring))
    rw [← integral_const_mul]
    apply integral_mono_ae (((ii q).const_mul (2:ℝ)).sub (ii (2*q)))
      ((by fun_prop : Continuous (fun u : ℝ =>
        q^3*(u^3*Real.exp (-u)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hh := sineFredholmVoid_bounds hu.1.le
    simp only [Pi.sub_apply,Complex.im_ofReal_mul,phase,mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im,mul_assoc (2:ℝ) q]
    rw [mul_left_comm (2:ℝ) (sineFredholmVoid u),← mul_sub]
    calc
      _ ≤ sineFredholmVoid u * (q*u)^3 :=
        mul_le_mul_of_nonneg_left (trig_diff (mul_nonneg hq hu.1.le)).2 hh.1
      _ ≤ Real.exp (-u) * (q*u)^3 :=
        mul_le_mul_of_nonneg_right hh.2 (pow_nonneg (mul_nonneg hq hu.1.le) 3)
      _ = _ := by ring

/--
info: 'RiemannResearch.Analysis.HarmonicGap.void_contrasts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms void_contrasts

/--
info: 'RiemannResearch.Analysis.HarmonicGap.fredholm_second'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fredholm_second

/--
info: 'RiemannResearch.Analysis.HarmonicGap.voidTransform_norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms voidTransform_norm

/--
info: 'RiemannResearch.Analysis.HarmonicGap.voidTransform_im'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms voidTransform_im

end RiemannResearch.Analysis.HarmonicGap
