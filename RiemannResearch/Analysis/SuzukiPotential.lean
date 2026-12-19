/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiTaperFlow
import RiemannResearch.Analysis.SuzukiInitialValues
import RiemannResearch.Analysis.SuzukiCalibration
import RiemannResearch.Analysis.SuzukiProbeDensity
import RiemannResearch.Analysis.SuzukiEntropy
import RiemannResearch.Analysis.SuzukiTailMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute continuity at the vanishing end of the tapered test

The positive absolutely continuous components are motivated by Suzuki,
https://arxiv.org/html/2612.17242v1, proof of Theorem 7.2. We derive
regularity of the potential, including the singular logarithm of the
weight, without assuming the weight is bounded away from zero.
-/

set_option autoImplicit false
noncomputable section
namespace RiemannResearch.Analysis.SuzukiTailMass

open Real MeasureTheory Set

private theorem ac_control {a b K : ℝ} {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hk : 0 ≤ K)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (g x) (g y) ≤ K * dist (f x) (f y)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε he
  obtain ⟨δ,hd,hf'⟩ := hf (ε / (K + 1)) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro E hE hδ
  have hu := hf' E hE hδ
  apply lt_of_le_of_lt (Finset.sum_le_sum
    (s := Finset.range E.1) (fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2))
  rw [← Finset.mul_sum]
  have hv := (lt_div_iff₀ (show 0 < K + 1 by positivity)).mp hu
  have hn : 0 ≤ ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  linarith only [hn,hv]

private theorem ac_eq {a b : ℝ} {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (he : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  refine ac_control hf zero_le_one ?_
  intro x hx y hy
  rw [one_mul, he hx, he hy]

private theorem ac_const (a b v : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => v) a b :=
  (show ContDiffOn ℝ 1 (fun _ : ℝ => v) (uIcc a b) from
    contDiffOn_const).absolutelyContinuousOnInterval

theorem ac_positive_log {a b : ℝ} {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hp : ∀ t ∈ uIcc a b, 0 < f t) :
    AbsolutelyContinuousOnInterval (fun t => log (f t)) a b := by
  obtain ⟨u,hu,hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hf.continuousOn
  obtain ⟨v,_,hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hf.continuousOn
  have hd : ContDiffOn ℝ 1 log (Icc (f u) (f v)) :=
    Real.contDiffOn_log.mono (fun x hx => (lt_of_lt_of_le (hp u hu) hx.1).ne')
  obtain ⟨K,hL⟩ := hd.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact ac_control hf (K := K) (by positivity) fun x hx y hy =>
    hL.dist_le_mul _ ⟨hmin hx,hmax hx⟩ _ ⟨hmin hy,hmax hy⟩

/-- The primitive has finite variation even at the logarithmic endpoint. -/
theorem endpoint_mul_log {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => (T - t) * log (T - t)) 0 T := by
  let g := fun t : ℝ => -(log (T - t) + 1)
  let F := fun t : ℝ => (T - t) * log (T - t)
  have hi : IntervalIntegrable (fun t => log (T - t)) volume 0 T := by
    have h : IntervalIntegrable log volume T 0 := intervalIntegral.intervalIntegrable_log'
    simpa using h.comp_sub_left T
  have hg : IntervalIntegrable g volume 0 T :=
    (hi.add (intervalIntegrable_const (c := (1 : ℝ)))).neg
  have hc : Continuous F :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
  have hd (t : ℝ) (ht : t < T) : HasDerivAt F (g t) t := by
    have h := (Real.hasDerivAt_mul_log (sub_pos.mpr ht).ne').comp t
      ((hasDerivAt_id' t).const_sub T)
    apply h.congr_deriv
    unfold g
    ring
  have hp := hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  apply ac_eq (hp.add (ac_const 0 T (F 0)))
  intro t ht
  rw [uIcc_of_le hT] at ht
  have hi' : IntervalIntegrable g volume 0 t :=
    hg.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
  change (∫ x in (0 : ℝ)..t, g x) + F 0 = F t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc.continuousOn
    (fun x hx => hd x (hx.2.trans_le ht.2)) hi', sub_add_cancel]

theorem ac_taper (T : ℝ) : AbsolutelyContinuousOnInterval (taper T) 0 T := by
  have h : ContDiffOn ℝ 1 (fun t => T - t) (uIcc 0 T) := by fun_prop
  exact ac_control h.absolutelyContinuousOnInterval zero_le_one fun x _ y _ =>
    (LipschitzWith.id.const_min 1).dist_le_mul (T - x) (T - y)

theorem taper_mul_log {T : ℝ} (ht : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => taper T t * log (taper T t)) 0 T := by
  have h : ContDiffOn ℝ 1 (fun t => T - t) (uIcc 0 T) := by fun_prop
  have hm : AbsolutelyContinuousOnInterval (fun t => max 1 (T - t)) 0 T :=
    ac_control h.absolutelyContinuousOnInterval zero_le_one fun x _ y _ =>
      (LipschitzWith.id.const_max 1).dist_le_mul (T - x) (T - y)
  have hl := ac_positive_log hm (fun t _ => lt_of_lt_of_le one_pos (le_max_left _ _))
  apply ac_eq ((endpoint_mul_log ht).sub (hm.mul hl))
  intro t _
  simp only [Pi.sub_apply, Pi.mul_apply, taper]
  rcases le_total 1 (T - t) with hle|hle
  · simp [min_eq_left hle, max_eq_right hle]
  · simp [min_eq_right hle, max_eq_left hle]

private theorem weight_regular (a T : ℝ) :
    AbsolutelyContinuousOnInterval (probeWeight a T) 0 T ∧
    ∀ t ∈ uIcc 0 T, 0 < probeWeight a T t := by
  have hg : ContDiff ℝ 1 (probeModel a) := by unfold probeModel; fun_prop
  have hr : ContDiff ℝ 1 (probeRadius a T) :=
    (contDiff_const.add (hg.pow 2)).sqrt (fun t => by positivity)
  have hw : ContDiff ℝ 1 (probeWeight a T) := by
    unfold probeWeight
    exact (contDiff_const.sub (hg.div hr (fun t => (radius_pos a T t).ne'))).div_const _
  refine ⟨hw.contDiffOn.absolutelyContinuousOnInterval, ?_⟩
  intro t _
  have hd := radius_pos a T t
  have hlt : probeModel a t < probeRadius a T t := by
    nlinarith only [hd, radius_sq a T t, pow_pos (exp_pos T) 2]
  unfold probeWeight
  linarith [(div_lt_one hd).mpr hlt]

theorem tapered_mul_log (a : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    AbsolutelyContinuousOnInterval
      (fun t => taperedWeight a T t * log (taperedWeight a T t)) 0 T := by
  obtain ⟨hw,hp⟩ := weight_regular a T
  have hl := ac_positive_log hw hp
  apply ac_eq (((taper_mul_log ht).mul hw).add (((ac_taper T).mul hw).mul hl))
  intro t h
  simp only [Pi.add_apply, Pi.mul_apply, taperedWeight]
  by_cases he : taper T t = 0
  · simp [he]
  rw [log_mul he (hp t h).ne']
  ring

theorem potential_ac {T : ℝ} (ht : 0 ≤ T) (a : ℝ) {c d : ℝ → ℝ}
    (hc : AbsolutelyContinuousOnInterval c 0 T) (hd : AbsolutelyContinuousOnInterval d 0 T)
    (hpos : ∀ t ∈ Icc 0 T, 0 < c t ∧ 0 < d t) :
    AbsolutelyContinuousOnInterval (potential c d (taperedWeight a T) (probeModel a)) 0 T := by
  rw [← uIcc_of_le ht] at hpos
  have h1 := ac_positive_log hc (fun t h => (hpos t h).1)
  have h2 := ac_positive_log hd (fun t h => (hpos t h).2)
  have hw : AbsolutelyContinuousOnInterval (taperedWeight a T) 0 T :=
    (ac_taper T).mul (weight_regular a T).1
  have hg : ContDiffOn ℝ 1 (probeModel a) (uIcc 0 T) := by unfold probeModel; fun_prop
  have h := ((h2.sub h1).add (ac_const 0 T 1)).add hg.absolutelyContinuousOnInterval
  apply ac_eq ((h1.add (hw.mul h)).sub (tapered_mul_log a ht))
  intro t _
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, potential]
  ring

/-- Positive absolutely continuous components with the real equations
from Suzuki's proof of Theorem 7.2. -/
structure PositiveFlow (T : ℝ) (c d γ : ℝ → ℝ) : Prop where
  leftAC : AbsolutelyContinuousOnInterval c 0 T
  rightAC : AbsolutelyContinuousOnInterval d 0 T
  pos : ∀ t ∈ Icc 0 T, 0 < c t ∧ 0 < d t
  equations : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    HasDerivAt c (-exp T * γ t * d t) t ∧ HasDerivAt d (-exp T / γ t * c t) t

theorem PositiveFlow.system {T : ℝ} {c d γ : ℝ → ℝ} (h : PositiveFlow T c d γ)
    (ht : 0 ≤ T) (a : ℝ) : RealSystem a T c d γ := by
  refine ⟨(h.pos T ⟨ht,le_rfl⟩).1, potential_ac ht a h.leftAC h.rightAC h.pos, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h.equations] with t hm he
  have hp := h.pos t ⟨hm.1.le,hm.2⟩
  exact ⟨hp.1,hp.2,he⟩

open Zeta23 ActualZeroOrdinate

theorem positive_flow_collision_floor {K X b H : ℝ} {N : ℕ} {ρ : ℂ} {γ : ℝ → ℝ}
    (hb : 0 < b) (hK : 8 * π ≤ K) (hx : K + N ≤ X)
    (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (tests : ∀ i : ℕ, i < N → ∃ c d : ℝ → ℝ,
      PositiveFlow (K+i) c d γ ∧
      repeatedProduct H (exp (K+i)) ≤ c (K+i) ∧
      c 0 = normalizedXi b (exp (K+i) + 1/2) ∧
      d 0 = deriv (normalizedXi b) (exp (K+i) + 1/2))
    (hg : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 X), 0 < γ t)
    (hγ : IntegrableOn γ (Ioc 0 X))
    (hinv : IntegrableOn (fun t => (γ t)⁻¹) (Ioc 0 X)) :
    exp (-(4 * (max 0 (xiBudget b + log (ρ.im ^ 2)) + 1))) / 20 *
      (log (K+N) - log K) ≤
      ∫ t in Set.Ioc 0 X, γ t * exp (-probeModel (4 * π) t - t) := by
  refine system_collision_floor hb hK hx hρ hm ?_ hg hγ hinv
  intro i h
  obtain ⟨c,d,hs,hp,hc,hd⟩ := tests i h
  have ht : 0 ≤ K + i := by linarith [Nat.cast_nonneg (α := ℝ) i, Real.pi_gt_three]
  exact ⟨c,d,hs.system ht _,hp,hc,hd⟩

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.ac_positive_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ac_positive_log

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.endpoint_mul_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_mul_log

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.ac_taper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ac_taper

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.taper_mul_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taper_mul_log

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.tapered_mul_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tapered_mul_log

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.potential_ac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms potential_ac

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.PositiveFlow.system' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PositiveFlow.system

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.positive_flow_collision_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positive_flow_collision_floor

end RiemannResearch.Analysis.SuzukiTailMass
