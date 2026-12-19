/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiProbeDensity
import RiemannResearch.Analysis.SuzukiEntropy
import RiemannResearch.Analysis.SuzukiTailMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calibration of the tapered Suzuki tests

Suzuki's coefficient in https://arxiv.org/html/2612.17242v1 (2.13)
and the growth question in §7.2 motivate this calculation. We compute
the model integral with its terminal remainder. Only the initial
potential has to be estimated to obtain the calibration field of
DensityTest. The canonical flow and comparison are separate inputs.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace RiemannResearch.Analysis.SuzukiTailMass

def momentPrimitive (a T t : ℝ) : ℝ :=
  t / 2 - Real.log (probeModel a t + probeRadius a T t) / 4

def gainPrimitive (a T t : ℝ) : ℝ :=
  (probeRadius a T t - probeModel a t + Real.exp T *
    (Real.log (probeModel a t) - Real.log (probeRadius a T t + Real.exp T))) / 2

def leadingGain (a T : ℝ) : ℝ :=
  Real.exp T / 2 * (Real.log (2 * Real.exp T / a) - 1)

variable {a T : ℝ}

private theorem model_pos (ha : 0 < a) (t : ℝ) : 0 < probeModel a t :=
  mul_pos ha (Real.exp_pos _)

private theorem model_deriv (a t : ℝ) :
    HasDerivAt (probeModel a) (2 * probeModel a t) t := by
  unfold probeModel
  apply (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp.const_mul a).congr_deriv
  ring

private theorem radius_deriv (a T t : ℝ) :
    HasDerivAt (probeRadius a T) ((2 * probeModel a t ^ 2) / probeRadius a T t) t := by
  have h := (((model_deriv a t).fun_pow 2).const_add (Real.exp T ^ 2)).sqrt (by positivity)
  unfold probeRadius
  apply h.congr_deriv
  norm_num
  ring

theorem moment_derivative (ha : 0 < a) (T t : ℝ) :
    HasDerivAt (momentPrimitive a T) (probeWeight a T t) t := by
  have hd := radius_pos a T t
  have hg := model_pos ha t
  have hl := ((model_deriv a t).add (radius_deriv a T t)).log
    (show probeModel a t + probeRadius a T t ≠ 0 by positivity)
  apply (((hasDerivAt_id' t).div_const 2).sub (hl.div_const 4)).congr_deriv
  unfold probeWeight
  change 1 / 2 - (2 * probeModel a t + 2 * probeModel a t ^ 2 / probeRadius a T t) /
    (probeModel a t + probeRadius a T t) / 4 = _
  field_simp
  ring

theorem gain_derivative (ha : 0 < a) (T t : ℝ) :
    HasDerivAt (gainPrimitive a T) (probeRadius a T t - probeModel a t) t := by
  have hd := radius_pos a T t
  have hg := model_pos ha t
  have hl := ((radius_deriv a T t).add_const (Real.exp T)).log
    (show probeRadius a T t + Real.exp T ≠ 0 by positivity)
  have hr := (((model_deriv a t).log hg.ne').sub hl).const_mul (Real.exp T)
  apply ((((radius_deriv a T t).sub (model_deriv a t)).add hr).div_const 2).congr_deriv
  change (2 * probeModel a t ^ 2 / probeRadius a T t - 2 * probeModel a t +
    Real.exp T * (2 * probeModel a t / probeModel a t -
      2 * probeModel a t ^ 2 / probeRadius a T t / (probeRadius a T t + Real.exp T))) / 2 = _
  field_simp
  have hs := radius_sq a T t
  grind

private theorem radius_bounds (ha : 0 < a) (T t : ℝ) :
    probeModel a t ≤ probeRadius a T t ∧ Real.exp T ≤ probeRadius a T t ∧
    probeRadius a T t ≤ Real.exp T + probeModel a t := by
  have hd := radius_pos a T t
  have hg := model_pos ha t
  have hy := Real.exp_pos T
  have hs := radius_sq a T t
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_pos hg hy]

theorem initial_gain (ha : 0 < a) (T : ℝ) :
    gainPrimitive a T 0 ≤ -leadingGain a T := by
  have hb := radius_bounds ha T 0
  have hg : probeModel a 0 = a := by simp [probeModel]
  rw [hg] at hb
  have hy := Real.exp_pos T
  have hl := Real.log_le_log (by positivity : 0 < 2 * Real.exp T)
    (show 2 * Real.exp T ≤ probeRadius a T 0 + Real.exp T by linarith [hb.2.1])
  unfold gainPrimitive leadingGain
  rw [hg, Real.log_div (by positivity) ha.ne']
  linarith only [hb.2.2, mul_le_mul_of_nonneg_left hl hy.le]

theorem terminal_gain (ha : 1 ≤ a) (ht : 2 ≤ T) :
    -(Real.exp 2 / (2 * a)) ≤ gainPrimitive a T (T - 1) := by
  have hp : 0 < a := by linarith
  have hy := Real.exp_pos T
  have hg := model_pos hp (T-1)
  have hd := radius_pos a T (T-1)
  have hdy := (radius_bounds hp T (T-1)).1
  have hgy : Real.exp T ≤ probeModel a (T-1) := by
    exact (Real.exp_le_exp.mpr (show T ≤ 2 * (T-1) by linarith)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le ha)
  have he : Real.exp 2 / (2 * a) = Real.exp T ^ 2 / (2 * probeModel a (T-1)) := by
    unfold probeModel
    rw [div_eq_div_iff (by positivity) (by positivity), sq]
    have h : Real.exp 2 * Real.exp (2 * (T-1)) = Real.exp T * Real.exp T := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    linear_combination 2 * a * h
  have hl := Real.log_le_sub_one_of_pos
    (div_pos (add_pos hd hy) hg)
  rw [Real.log_div (by positivity) hg.ne'] at hl
  have hl' : Real.log (probeRadius a T (T-1) + Real.exp T) - Real.log (probeModel a (T-1)) +
      1 ≤ (probeRadius a T (T-1) + Real.exp T) / probeModel a (T-1) := by linarith only [hl]
  rw [le_div_iff₀ hg] at hl'
  rw [he]
  unfold gainPrimitive
  rw [← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl' hy.le,
    mul_nonneg (sub_nonneg.mpr hdy) (sub_nonneg.mpr hgy)]

theorem moment_endpoints (ha : 2 ≤ a) (ht : a ≤ Real.exp T) :
    momentPrimitive a T T - momentPrimitive a T 0 ≤ T / 4 := by
  have hp : 0 < a := by linarith
  have hu := (radius_bounds hp T 0).2.2
  have hv := (radius_bounds hp T T).1
  have h0 := model_pos hp 0
  have hd := radius_pos a T 0
  have h : (probeModel a 0 + probeRadius a T 0) * Real.exp T ≤
      probeModel a T + probeRadius a T T := by
    have hz : probeModel a 0 = a := by simp [probeModel]
    have he : probeModel a T = a * (Real.exp T)^2 := by
      rw [probeModel, two_mul, Real.exp_add, sq]
    rw [he] at hv ⊢
    have hy := Real.exp_pos T
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (Real.exp T)), hv,
      mul_le_mul_of_nonneg_right (show probeModel a 0 + probeRadius a T 0 ≤
        4 * Real.exp T by linarith) hy.le]
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hl
  unfold momentPrimitive
  linarith

def taper (T t : ℝ) : ℝ := min 1 (T-t)

def taperedWeight (a T t : ℝ) : ℝ := taper T t * probeWeight a T t

def taperedRate (a T t : ℝ) : ℝ := taper T t * Real.exp T / probeRadius a T t

def modelCost (a T t : ℝ) : ℝ :=
  probeDensity a T t * t - taper T t * (probeRadius a T t - probeModel a t)

def terminalRemainder (a T t : ℝ) : ℝ :=
  (1 - (T-t)) * probeWeight a T t + (T-t) * (probeRadius a T t - probeModel a t)

theorem tapered_gain (a T t : ℝ) :
    Real.exp T * taperedRate a T t - 2 * taperedWeight a T t * probeModel a t =
    taper T t * (probeRadius a T t - probeModel a t) := by
  have hd := radius_pos a T t
  unfold taperedRate taperedWeight probeWeight
  field_simp
  have hs := radius_sq a T t
  grind

private theorem segment {u v : ℝ} {F f g : ℝ → ℝ} (hu : u ≤ v)
    (hc : Continuous f) (h : ∀ t, HasDerivAt F (f t) t)
    (he : Set.EqOn g f (Set.Ioc u v)) :
    IntegrableOn g (Set.Ioc u v) ∧ (∫ t in Set.Ioc u v, g t) = F v - F u := by
  have hi := hc.intervalIntegrable (μ := volume) u v
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp hi).congr_fun
    he.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he, ← intervalIntegral.integral_of_le hu]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) hi

private theorem core_continuous (a T : ℝ) : Continuous (probeCore a T) := by
  have hg : Continuous (probeModel a) := by unfold probeModel; fun_prop
  have hd : Continuous (probeRadius a T) :=
    (continuous_const.add (hg.pow 2)).sqrt
  exact (hg.mul continuous_const).div (hd.pow 3) (fun t => pow_ne_zero _ (radius_pos a T t).ne')

private theorem cost_left (ha : 0 < a) (ht : 1 ≤ T) :
    IntegrableOn (modelCost a T) (Set.Ioc 0 (T-1)) ∧
    (∫ t in Set.Ioc 0 (T-1), modelCost a T t) =
      momentPrimitive a T (T-1) - (T-1) * probeWeight a T (T-1) - gainPrimitive a T (T-1) -
        (momentPrimitive a T 0 - 0 * probeWeight a T 0 - gainPrimitive a T 0) := by
  have hg : Continuous (probeModel a) := by unfold probeModel; fun_prop
  have hd : Continuous (probeRadius a T) := (continuous_const.add (hg.pow 2)).sqrt
  apply segment (F := fun t => momentPrimitive a T t - t * probeWeight a T t -
      gainPrimitive a T t) (f := fun t => probeCore a T t * t -
      (probeRadius a T t - probeModel a t)) (by linarith)
    (((core_continuous a T).mul continuous_id').sub (hd.sub hg))
  · intro t
    apply (((moment_derivative ha T t).sub ((hasDerivAt_id' t).mul
      (weight_derivative a T t))).sub (gain_derivative ha T t)).congr_deriv
    ring
  · intro t h
    simp only [modelCost, probeDensity, if_pos h.2, taper,
      min_eq_left (show 1 ≤ T-t by linarith [h.2]), one_mul]

private theorem remainder_continuous (a T : ℝ) : Continuous (terminalRemainder a T) := by
  have hg : Continuous (probeModel a) := by unfold probeModel; fun_prop
  have hd : Continuous (probeRadius a T) := (continuous_const.add (hg.pow 2)).sqrt
  have hw : Continuous (probeWeight a T) :=
    continuous_iff_continuousAt.mpr fun t => (weight_derivative a T t).continuousAt
  unfold terminalRemainder
  fun_prop

private theorem cost_right (ha : 0 < a) (T : ℝ) :
    IntegrableOn (modelCost a T) (Set.Ioc (T-1) T) ∧
    (∫ t in Set.Ioc (T-1) T, modelCost a T t) +
      (∫ t in Set.Ioc (T-1) T, terminalRemainder a T t) =
      momentPrimitive a T T - momentPrimitive a T (T-1) + (T-1) * probeWeight a T (T-1) := by
  have hw : Continuous (probeWeight a T) :=
    continuous_iff_continuousAt.mpr fun t => (weight_derivative a T t).continuousAt
  have he : Continuous (probeEnd a T) :=
    ((continuous_const.sub continuous_id').mul (core_continuous a T)).add hw
  have h1 : T-1 ≤ T := by linarith
  have hr := (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mp
    ((remainder_continuous a T).intervalIntegrable (μ := volume) _ _)
  have h := segment (F := fun t => momentPrimitive a T t - t * ((T-t) * probeWeight a T t))
    (f := fun t => probeWeight a T t - ((T-t) * probeWeight a T t - t * probeEnd a T t))
    (g := fun t => modelCost a T t + terminalRemainder a T t) h1
    (hw.sub (((continuous_const.sub continuous_id').mul hw).sub (continuous_id'.mul he)))
  have hd : ∀ t, HasDerivAt (fun u => momentPrimitive a T u - u * ((T-u) * probeWeight a T u))
      (probeWeight a T t - ((T-t) * probeWeight a T t - t * probeEnd a T t)) t := by
    intro t
    apply ((moment_derivative ha T t).sub
      ((hasDerivAt_id' t).mul (end_derivative a T t))).congr_deriv
    ring
  specialize h hd (by
    intro t ht
    simp only [modelCost, terminalRemainder, probeDensity, if_neg (not_le.mpr ht.1),
      if_pos ht.2, taper, min_eq_right (show T-t ≤ 1 by linarith [ht.1])]
    ring)
  have hi : IntegrableOn (modelCost a T) (Set.Ioc (T-1) T) := by
    have hi' : IntegrableOn (fun t => modelCost a T t + terminalRemainder a T t -
        terminalRemainder a T t) (Set.Ioc (T-1) T) := h.1.sub hr
    simpa only [add_sub_cancel_right] using hi'
  refine ⟨hi, ?_⟩
  rw [← integral_add hi hr, h.2]
  ring

theorem calibration_exact (ha : 0 < a) (ht : 1 ≤ T) :
    IntegrableOn (modelCost a T) (Set.Ioc 0 T) ∧
    (∫ t in Set.Ioc 0 T, modelCost a T t) +
      (∫ t in Set.Ioc (T-1) T, terminalRemainder a T t) =
      momentPrimitive a T T - momentPrimitive a T 0 +
        gainPrimitive a T 0 - gainPrimitive a T (T-1) := by
  obtain ⟨il, el⟩ := cost_left ha ht
  obtain ⟨ir, er⟩ := cost_right ha T
  rw [← Set.Ioc_union_Ioc_eq_Ioc (show 0 ≤ T-1 by linarith) (show T-1 ≤ T by linarith)]
  refine ⟨il.union ir, ?_⟩
  rw [setIntegral_union (Set.disjoint_left.mpr fun _ h k => k.1.not_ge h.2)
    measurableSet_Ioc il ir, el, add_assoc, er]
  ring

theorem remainder_nonneg (ha : 0 < a) (T : ℝ) :
    0 ≤ ∫ t in Set.Ioc (T-1) T, terminalRemainder a T t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hb := (radius_bounds ha T t).1
  have hw : 0 ≤ probeWeight a T t :=
    div_nonneg (sub_nonneg.mpr ((div_le_one (radius_pos a T t)).mpr hb)) (by norm_num)
  exact add_nonneg (mul_nonneg (by linarith [ht.1]) hw)
    (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb))

theorem calibration_bound (ha : 2 ≤ a) (ht : a ≤ T) :
    (∫ t in Set.Ioc 0 T, modelCost a T t) ≤
      T / 4 - leadingGain a T + Real.exp 2 / (2 * a) := by
  have hp : 0 < a := by linarith
  have hm := moment_endpoints ha (show a ≤ Real.exp T by linarith [Real.add_one_le_exp T])
  linarith only [hm, (calibration_exact hp (show 1 ≤ T by linarith)).2,
    initial_gain hp T, terminal_gain (by linarith : 1 ≤ a) (ha.trans ht),
    remainder_nonneg hp T]

/-- The initial bound suffices at each scale, with the same additive
loss for all T. No bound on the coefficient is part of the calibration. -/
theorem densityTest_of_initial {B H : ℝ} {γ c d : ℝ → ℝ}
    (ha : 2 ≤ a) (ht : a ≤ T)
    (flow : WeightedProbe (Real.exp T) 0 T c d γ (taperedWeight a T)
      (probeDensity a T) (probeModel a) (taperedRate a T))
    (comparison : repeatedProduct H (Real.exp T) ≤ c T)
    (initial : potential c d (taperedWeight a T) (probeModel a) 0 ≤
      leadingGain a T + 7 * T / 4 + Real.log T / 2 + B) :
    DensityTest a T (B + Real.exp 2 / (2 * a)) H γ c d (taperedWeight a T)
      (taperedRate a T) := by
  have he : (fun t => probeDensity a T t * t -
      (Real.exp T * taperedRate a T t - 2 * taperedWeight a T t * probeModel a t)) =
      modelCost a T := by
    funext t
    rw [tapered_gain]
    rfl
  refine ⟨flow, comparison, ?_, ?_⟩
  · rw [he]
    exact (calibration_exact (by linarith : 0 < a) (show 1 ≤ T by linarith)).1
  · rw [he]
    linarith only [initial, calibration_bound ha ht]

/-- Bound the initial entropy term directly, without a lower bound
on the initial weight beyond strict positivity. -/
theorem initial_components {C L : ℝ} {c d : ℝ → ℝ}
    (ha : 2 ≤ a) (ht : a ≤ T) (hl : 0 ≤ L)
    (hc : Real.log (c 0) ≤ leadingGain a T + 7 * T / 4 + C)
    (hr : Real.log (d 0) - Real.log (c 0) ≤ Real.log T + L) :
    potential c d (taperedWeight a T) (probeModel a) 0 ≤
      leadingGain a T + 7 * T / 4 + Real.log T / 2 + (C + 1 + (L+a)/2) := by
  have hp : 0 < a := by linarith
  have hd := radius_pos a T 0
  have hg : probeModel a 0 = a := by simp [probeModel]
  have hlt : probeModel a 0 < probeRadius a T 0 := by
    nlinarith [radius_sq a T 0, sq_pos_of_pos (Real.exp_pos T), model_pos hp 0]
  have hw : 0 < taperedWeight a T 0 ∧ taperedWeight a T 0 ≤ 1 / 2 := by
    unfold taperedWeight taper probeWeight
    rw [min_eq_left (show 1 ≤ T - 0 by linarith), one_mul]
    constructor <;> linarith [(div_lt_one hd).mpr hlt, div_nonneg (model_pos hp 0).le hd.le]
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hw.1)
  rw [Real.log_inv] at he
  have hh := mul_le_mul_of_nonneg_left he hw.1.le
  rw [mul_sub, mul_inv_cancel₀ hw.1.ne'] at hh
  have h1 : 0 ≤ Real.log T + L + a := by
    linarith [Real.log_nonneg (show 1 ≤ T by linarith)]
  unfold potential
  rw [hg]
  linarith only [hc, hh, mul_le_mul_of_nonneg_left hr hw.1.le,
    mul_le_mul_of_nonneg_right hw.2 h1]

theorem densityTest_of_components {C L H : ℝ} {γ c d : ℝ → ℝ}
    (ha : 2 ≤ a) (ht : a ≤ T) (hl : 0 ≤ L)
    (flow : WeightedProbe (Real.exp T) 0 T c d γ (taperedWeight a T)
      (probeDensity a T) (probeModel a) (taperedRate a T))
    (comparison : repeatedProduct H (Real.exp T) ≤ c T)
    (hc : Real.log (c 0) ≤ leadingGain a T + 7 * T / 4 + C)
    (hr : Real.log (d 0) - Real.log (c 0) ≤ Real.log T + L) :
    DensityTest a T (C + 1 + (L+a)/2 + Real.exp 2 / (2 * a)) H γ c d
      (taperedWeight a T) (taperedRate a T) :=
  densityTest_of_initial ha ht flow comparison (initial_components ha ht hl hc hr)

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.moment_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moment_derivative

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.gain_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gain_derivative

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.initial_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms initial_gain

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.terminal_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_gain

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.moment_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moment_endpoints

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.tapered_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tapered_gain

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.calibration_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms calibration_exact

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.remainder_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms remainder_nonneg

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.calibration_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms calibration_bound

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.densityTest_of_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms densityTest_of_initial

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.initial_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms initial_components

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.densityTest_of_components' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms densityTest_of_components

end RiemannResearch.Analysis.SuzukiTailMass
