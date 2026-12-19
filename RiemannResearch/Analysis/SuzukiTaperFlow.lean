/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiInitialValues
import RiemannResearch.Analysis.SuzukiCalibration
import RiemannResearch.Analysis.SuzukiProbeDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Real.Pi.Bounds
import RiemannResearch.Analysis.SuzukiEntropy
import RiemannResearch.Analysis.SuzukiTailMass
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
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
# Tapered tests from the two real equations

Suzuki, https://arxiv.org/html/2612.17242v1, proof of Theorem 7.2,
supplies the motivating real system. We verify the rate slack, derivative
and density constraints for the explicit taper and derive integrability of
the charge. Absolute continuity of the potential and comparison with the
finite product remain separate hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace RiemannResearch.Analysis.SuzukiTailMass

open Real MeasureTheory Set Filter

theorem taper_slack (a T t : ℝ) :
    4 * taperedWeight a T t * (1 - taperedWeight a T t) - taperedRate a T t ^ 2 =
      4 * taperedWeight a T t * (1 - taper T t) := by
  have hd := radius_pos a T t
  unfold taperedWeight taperedRate probeWeight
  linear_combination (norm := (field_simp; ring))
    (taper T t ^ 2 / probeRadius a T t ^ 2) * (radius_sq a T t)

theorem taper_bounds {a T t : ℝ} (ha : 0 ≤ a) (ht : 4 ≤ T) (hu : t < T) :
    0 < taperedWeight a T t ∧ taperedWeight a T t < 1 ∧
    0 ≤ probeDensity a T t ∧ probeDensity a T t ≤ exp T ∧
    taperedRate a T t ^ 2 ≤ 4 * taperedWeight a T t * (1 - taperedWeight a T t) := by
  have hd := radius_pos a T t
  have hg : 0 ≤ probeModel a t := mul_nonneg ha (exp_pos _).le
  have hlt : probeModel a t < probeRadius a T t := by
    nlinarith only [hd, hg, radius_sq a T t, pow_pos (exp_pos T) 2]
  have hw : 0 < probeWeight a T t ∧ probeWeight a T t ≤ 1/2 := by
    unfold probeWeight
    constructor <;> linarith [(div_lt_one hd).mpr hlt, div_nonneg hg hd.le]
  have h1 : taper T t ≤ 1 := min_le_left _ _
  have h0 : 0 < taper T t := lt_min one_pos (sub_pos.mpr hu)
  have hp : 0 < taperedWeight a T t := mul_pos h0 hw.1
  refine ⟨hp, ?_, (density_bounds ha T t).1, ?_, ?_⟩
  · unfold taperedWeight
    linarith [mul_le_of_le_one_left hw.1.le h1]
  · have h : probeDensity a T t ≤ 5 := by simpa using density_overlap ha T t 1
    linarith [Real.add_one_le_exp T]
  · apply sub_nonneg.mp
    rw [taper_slack]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)

theorem taper_derivative {T t : ℝ} (a : ℝ) (hu : t < T) (hn : t ≠ T - 1) :
    HasDerivAt (taperedWeight a T) (-probeDensity a T t) t := by
  rcases lt_or_gt_of_ne hn with h|h
  · rw [probeDensity, if_pos h.le]
    apply (weight_derivative a T t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    simp [taperedWeight, taper, min_eq_left (show 1 ≤ T-x by linarith)]
  · rw [probeDensity, if_neg h.not_ge, if_pos hu.le]
    apply (end_derivative a T t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    simp [taperedWeight, taper, min_eq_right (show T-x ≤ 1 by linarith)]

theorem taper_charge {a T : ℝ} {γ : ℝ → ℝ} (ha : 0 ≤ a) (ht : 4 ≤ T)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 < γ t)
    (hl : IntegrableOn (fun t => log (γ t * exp (-probeModel a t - t))) (Ioc 0 T)) :
    IntegrableOn (charge (exp T) γ (taperedWeight a T) (probeDensity a T)
      (probeModel a) (taperedRate a T)) (Ioc 0 T) := by
  have hi : IntegrableOn (fun t : ℝ => t) (Ioc 0 T) :=
    (continuous_id'.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hc : Continuous (probeModel a) := by unfold probeModel; fun_prop
  have hd : Continuous (probeRadius a T) := (continuous_const.add (hc.pow 2)).sqrt
  have hr : Continuous (taper T) := by unfold taper; fun_prop
  have hj : IntegrableOn (fun t => taper T t * (probeRadius a T t - probeModel a t))
      (Ioc 0 T) :=
    ((hr.mul (hd.sub hc)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hm := density_mul ha (show 1 ≤ T by linarith) (le_refl T) (hl.add hi)
  apply (hm.sub hj).congr
  filter_upwards [hg] with t h
  simp only [Pi.sub_apply, Pi.add_apply, charge, tapered_gain, log_mul h.ne' (exp_pos _).ne',
    log_exp]
  ring

/-- Inputs for the differential equations, separate from all pointwise
requirements on the auxiliary weight and rate. -/
structure RealSystem (a T : ℝ) (c d γ : ℝ → ℝ) : Prop where
  terminal : 0 < c T
  ac : AbsolutelyContinuousOnInterval (potential c d (taperedWeight a T) (probeModel a)) 0 T
  equations : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 < c t ∧ 0 < d t ∧
    HasDerivAt c (-exp T * γ t * d t) t ∧ HasDerivAt d (-exp T / γ t * c t) t

private theorem skip_point (T u : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ≠ u := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem RealSystem.weighted {a T : ℝ} {γ c d : ℝ → ℝ} (h : RealSystem a T c d γ)
    (ha : 0 ≤ a) (ht : 4 ≤ T)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 < γ t)
    (hl : IntegrableOn (fun t => log (γ t * exp (-probeModel a t - t))) (Ioc 0 T)) :
    WeightedProbe (exp T) 0 T c d γ (taperedWeight a T)
      (probeDensity a T) (probeModel a) (taperedRate a T) := by
  refine ⟨by linarith, by simp [taperedWeight, taper], h.terminal, h.ac,
    taper_charge ha ht hg hl, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, skip_point T T,
    skip_point T (T - 1), hg, h.equations] with t hm hn hk hp he
  have hu := lt_of_le_of_ne hm.2 hn
  obtain ⟨hw,hw',hd,hy,hr⟩ := taper_bounds ha ht hu
  refine ⟨he.1,he.2.1,hp,hw,hw',hd,hy,hr,he.2.2.1,he.2.2.2,taper_derivative a hu hk,?_⟩
  unfold probeModel
  apply (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp.const_mul a).congr_deriv
  ring

/-- On a finite interval the standard two coefficient integrals suffice
for both mass and logarithmic mass integrability. -/
theorem coefficient_integrals {a X : ℝ} {γ : ℝ → ℝ} (ha : 0 ≤ a)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc 0 X), 0 < γ t)
    (hγ : IntegrableOn γ (Ioc 0 X))
    (hinv : IntegrableOn (fun t => (γ t)⁻¹) (Ioc 0 X)) :
    IntegrableOn (fun t => γ t * exp (-probeModel a t - t)) (Ioc 0 X) ∧
    IntegrableOn (fun t => log (γ t * exp (-probeModel a t - t))) (Ioc 0 X) := by
  have hc : Continuous (fun t => -probeModel a t - t) := by unfold probeModel; fun_prop
  constructor
  · apply Integrable.mono' hγ
      (hγ.aestronglyMeasurable.mul (Real.continuous_exp.comp hc).aestronglyMeasurable)
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioc] with t h ht
    change ‖γ t * exp (-probeModel a t - t)‖ ≤ γ t
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos h (exp_pos _))]
    have hp : 0 ≤ probeModel a t := mul_nonneg ha (exp_pos _).le
    exact mul_le_of_le_one_right h.le (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
  · have hi : IntegrableOn (fun t => log (γ t)) (Ioc 0 X) := by
      apply Integrable.mono' (hγ.add hinv)
        (Real.measurable_log.comp_aemeasurable
          hγ.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      filter_upwards [hg] with t h
      have h' := inv_pos.mpr h
      have hl := log_le_sub_one_of_pos h'
      rw [log_inv] at hl
      rw [Real.norm_eq_abs, abs_le]
      change -(γ t + (γ t)⁻¹) ≤ log (γ t) ∧ log (γ t) ≤ γ t + (γ t)⁻¹
      constructor <;> linarith [log_le_sub_one_of_pos h]
    have hj : IntegrableOn (fun t => -probeModel a t - t) (Ioc 0 X) :=
      (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    apply (hi.add hj).congr
    filter_upwards [hg] with t h
    simp only [Pi.add_apply, log_mul h.ne' (exp_pos _).ne', log_exp]

open Zeta23 ActualZeroOrdinate

theorem system_collision_floor {K X b H : ℝ} {N : ℕ} {ρ : ℂ} {γ : ℝ → ℝ}
    (hb : 0 < b) (hK : 8 * π ≤ K) (hx : K + N ≤ X)
    (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (tests : ∀ i : ℕ, i < N → ∃ c d : ℝ → ℝ,
      RealSystem (4 * π) (K+i) c d γ ∧
      repeatedProduct H (exp (K+i)) ≤ c (K+i) ∧
      c 0 = normalizedXi b (exp (K+i) + 1/2) ∧
      d 0 = deriv (normalizedXi b) (exp (K+i) + 1/2))
    (hg : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 X), 0 < γ t)
    (hγ : IntegrableOn γ (Ioc 0 X))
    (hinv : IntegrableOn (fun t => (γ t)⁻¹) (Ioc 0 X)) :
    exp (-(4 * (max 0 (xiBudget b + log (ρ.im ^ 2)) + 1))) / 20 *
      (log (K+N) - log K) ≤
      ∫ t in Set.Ioc 0 X, γ t * exp (-probeModel (4 * π) t - t) := by
  obtain ⟨hi,hl⟩ := coefficient_integrals (a := 4 * π) (by positivity) hg hγ hinv
  refine xi_collision_floor hb hK hx hρ hm ?_ hg hi hl
  intro i h
  obtain ⟨c,d,hs,hp,hc,hd⟩ := tests i h
  have ht : 4 ≤ K + i := by linarith [Nat.cast_nonneg (α := ℝ) i, Real.pi_gt_three]
  have hsub : Ioc 0 (K+i) ⊆ Ioc (0 : ℝ) X :=
    Ioc_subset_Ioc le_rfl ((add_le_add_right (Nat.cast_le.mpr h.le) K).trans hx)
  exact ⟨c,d,hs.weighted (by positivity) ht (ae_mono (Measure.restrict_mono hsub le_rfl) hg)
    (hl.mono_set hsub),hp,hc,hd⟩

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.taper_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taper_slack

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.taper_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taper_bounds

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.taper_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taper_derivative

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.taper_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taper_charge

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.RealSystem.weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RealSystem.weighted

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.coefficient_integrals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coefficient_integrals

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.system_collision_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms system_collision_floor

end RiemannResearch.Analysis.SuzukiTailMass
