/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiTailMass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A fixed interval obstruction to the optimized mass test

Source for the canonical equations and notation: M. Suzuki,
https://arxiv.org/abs/2612.17242v1, (1.14) and the proof of Theorem 7.2.
The interval argument below tests the sharpness of the previous mass
estimate. It uses the same rates on initial intervals, with u = Y γ d/c
on one fixed interval. It requires no repeated zero.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace RiemannResearch.Analysis.SuzukiTailMass

variable {Y a b r T K : ℝ} {c d u v w : ℝ → ℝ}

def rateLoss (Y r : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := (r * u t - Y)^2 / u t

def logRatio (c d : ℝ → ℝ) (t : ℝ) := Real.log (c t) - Real.log (d t)

theorem LogFlow.loss_integrable (h : LogFlow Y a c d u v) (r : ℝ) :
    IntegrableOn (rateLoss Y r u) (Set.Ioc 0 a) := by
  have hk : IntegrableOn (fun _ : ℝ => 2 * r * Y) (Set.Ioc 0 a) :=
    (continuousOn_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hs : IntegrableOn (fun t => r^2 * u t + v t) (Set.Ioc 0 a) :=
    (Integrable.const_mul h.iu _).add h.iv
  apply (Integrable.sub hs hk).congr
  filter_upwards [h.rates] with t ht
  change r^2 * u t + v t - 2*r*Y = (r * u t - Y)^2 / u t
  symm
  apply (div_eq_iff ht.1.ne').mpr
  linear_combination -ht.2

theorem LogFlow.loss_mono (h : LogFlow Y a c d u v) (r : ℝ) {S : Set ℝ}
    (hS : S ⊆ Set.Ioc 0 a) :
    (∫ t in S, rateLoss Y r u t) ≤ ∫ t in Set.Ioc 0 a, rateLoss Y r u t := by
  refine setIntegral_mono_set (h.loss_integrable r) ?_ (ae_of_all _ fun _ ht => hS ht)
  filter_upwards [h.rates] with t ht
  exact div_nonneg (sq_nonneg _) ht.1.le

/-- Keep the signed change of log(c/d) as well as the unweighted square. -/
theorem LogFlow.loss_split (h : LogFlow Y a c d u v) (r : ℝ) :
    (∫ t in Set.Ioc 0 a, rateLoss Y r u t) =
      Y * a * (r - 1)^2 + (r^2 + 1) / 2 * (∫ t in Set.Ioc 0 a, rateLoss Y 1 u t) -
      (r^2 - 1) / 2 * (logRatio c d a - logRatio c d 0) := by
  have hr := h.drop_identity r
  have h1 := h.drop_identity 1
  rw [Real.log_mul h.c₀.ne' h.d₀.ne', Real.log_mul h.ca.ne' h.da.ne'] at hr h1
  unfold rateLoss logRatio
  linear_combination -hr + (r^2+1)/2 * h1

/-- If c/d stays large on the fixed interval, the integrated rate u is
small. The resulting square loss is of order YT. -/
theorem LogFlow.loss_of_high_ratio (h : LogFlow Y a c d u v)
    (hY : 0 < Y) (hT : 0 < T) (ha : 2 * T ≤ a) (hr : r ≤ 3 / 2)
    (γ : ℝ → ℝ) (hi : IntegrableOn γ (Set.Ioc T (2 * T)))
    (hγ : 8 * (∫ t in Set.Ioc T (2 * T), γ t) ≤ T * Real.exp K)
    (hu : ∀ᵐ t ∂volume.restrict (Set.Ioc T (2 * T)),
      u t * Real.exp (logRatio c d t) = Y * γ t)
    (hk : ∀ t ∈ Set.Ioc T (2 * T), K ≤ logRatio c d t) :
    Y * T / 2 ≤ ∫ t in Set.Ioc 0 a, rateLoss Y r u t := by
  let S := Set.Ioc T (2 * T)
  have hS : S ⊆ Set.Ioc 0 a := Set.Ioc_subset_Ioc hT.le ha
  have hp : ∀ᵐ t ∂volume.restrict S, 0 < u t := by
    filter_upwards [ae_mono (Measure.restrict_mono hS (le_refl volume)) h.rates] with t ht
    exact ht.1
  have hU := h.iu.mono_set hS
  have hsmall : (∫ t in S, u t) * Real.exp K ≤ Y * ∫ t in S, γ t := by
    rw [← integral_mul_const, ← integral_const_mul]
    apply integral_mono_ae (Integrable.mul_const hU _) (Integrable.const_mul hi _)
    filter_upwards [hp, hu, ae_restrict_mem (measurableSet_Ioc : MeasurableSet S)] with t ht he hs
    rw [← he]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hk t hs)) ht.le
  have hbudget : 8 * (∫ t in S, u t) ≤ Y * T := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos K)
    change 8 * (∫ t in S, γ t) ≤ T * Real.exp K at hγ
    linarith only [hsmall, mul_le_mul_of_nonneg_left hγ hY.le]
  have hconst : IntegrableOn (fun _ : ℝ => Y) S :=
    (continuousOn_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hl : (∫ _t in S, Y) ≤ (∫ t in S, rateLoss Y r u t) + 4 * ∫ t in S, u t := by
    have he := (h.loss_integrable r).mono_set hS
    have hf := Integrable.const_mul hU (4 : ℝ)
    rw [← integral_const_mul, ← integral_add he hf]
    apply integral_mono_ae hconst (Integrable.add he hf)
    filter_upwards [hp] with t ht
    change Y ≤ (r * u t - Y)^2 / u t + 4 * u t
    rw [← sub_le_iff_le_add, le_div_iff₀ ht]
    nlinarith only [sq_nonneg (Y - (r + 1/2) * u t),
      mul_nonneg (show 0 ≤ 15/4 - r by linarith) (sq_nonneg (u t))]
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (show T ≤ 2 * T by linarith),
    smul_eq_mul] at hl
  linarith only [hl, hbudget, h.loss_mono r hS]

/-- Dichotomy with a computable correction from the initial ratio.
Only an integral upper bound on γ over (T,2T] is required. -/
theorem LogFlow.interval_loss (h : LogFlow Y a c d u v)
    (hY : 0 < Y) (hT : 0 < T) (ha : 2 * T ≤ a) (hr : 1 ≤ r) (hr' : r ≤ 3 / 2)
    (flow : ∀ t ∈ Set.Ioc T (2 * T), LogFlow Y t c d u v)
    (γ : ℝ → ℝ) (hi : IntegrableOn γ (Set.Ioc T (2 * T)))
    (hγ : 8 * (∫ t in Set.Ioc T (2 * T), γ t) ≤ T * Real.exp K)
    (hu : ∀ᵐ t ∂volume.restrict (Set.Ioc T (2 * T)),
      u t * Real.exp (logRatio c d t) = Y * γ t) :
    min (Y * T / 2) (Y * T * (r - 1)^2 - (r^2 - 1) / 2 * (K - logRatio c d 0)) ≤
      ∫ t in Set.Ioc 0 a, rateLoss Y r u t := by
  by_cases hk : ∀ t ∈ Set.Ioc T (2*T), K ≤ logRatio c d t
  · exact (min_le_left _ _).trans (h.loss_of_high_ratio hY hT ha hr' γ hi hγ hu hk)
  obtain ⟨t, ht0⟩ := not_forall.mp hk
  obtain ⟨ht, hlow⟩ := _root_.not_imp.mp ht0
  have hlt := lt_of_not_ge hlow
  have f := flow t ht
  refine (min_le_right _ _).trans (le_trans ?_
    (h.loss_mono r (Set.Ioc_subset_Ioc le_rfl (ht.2.trans ha) :
      Set.Ioc 0 t ⊆ Set.Ioc 0 a)))
  rw [f.loss_split]
  have hn : 0 ≤ ∫ x in Set.Ioc 0 t, rateLoss Y 1 u x := by
    apply integral_nonneg_of_ae
    filter_upwards [f.rates] with x hx
    exact div_nonneg (sq_nonneg _) hx.1.le
  exact sub_le_sub
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1.le hY.le)
      (sq_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hn)))
    (mul_le_mul_of_nonneg_left (sub_le_sub hlt.le le_rfl) (by nlinarith))

/-- Paying four logarithms in the square already excludes strict
optimized surplus at this probe for every terminal interval. -/
theorem Segment.no_surplus_of_loss (s : Segment Y a b c d w) (h : LogFlow Y a c d u v)
    (hc : 1 ≤ c b) (hl : 0 < Real.log (c 0)) (ha : Real.log (c 0) ≤ a * Y)
    (loss : 4 * Real.log Y ≤ ∫ t in Set.Ioc 0 a, rateLoss Y (a * Y / Real.log (c 0)) u t) :
    Y^5 * (∫ t in Set.Ioc a b, w t) ≤ c 0 * d 0 * Real.exp
      (-2 * a * Y - (a * Y - Real.log (c 0))^2 / Real.log (c 0)) := by
  let r := a * Y / Real.log (c 0)
  have hr : 1 ≤ r := (one_le_div hl).mpr ha
  have hc' := hc.trans (s.mono (Set.mem_Ici.mpr (le_refl a)) s.ordered s.ordered)
  have hp := mul_nonneg (show 0 ≤ r^2 - 1 by nlinarith) (Real.log_nonneg hc')
  have he : 2 * r * a * Y - (r^2 - 1) * Real.log (c 0) =
      2 * a * Y + (a * Y - Real.log (c 0))^2 / Real.log (c 0) := by
    unfold r
    field_simp
    ring
  have hd := h.drop_identity r
  rw [he] at hd
  have hy := s.pos
  have hm : 0 ≤ ∫ t in Set.Ioc a b, w t := setIntegral_nonneg measurableSet_Ioc s.weight
  calc
    _ = Y^4 * (Y * (∫ t in Set.Ioc a b, w t)) := by ring
    _ ≤ Y^4 * (c a * d a) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hy.le
        (show 1 ≤ (c b)^2 by nlinarith)) hm).trans s.mass_local) (by positivity)
    _ ≤ _ := by
      apply (Real.log_le_log_iff (mul_pos (pow_pos hy 4) (mul_pos h.ca h.da))
        (mul_pos (mul_pos h.c₀ h.d₀) (Real.exp_pos _))).mp
      rw [Real.log_mul (pow_pos hy 4).ne' (mul_pos h.ca h.da).ne', Real.log_pow,
        Real.log_mul (mul_pos h.c₀ h.d₀).ne' (Real.exp_pos _).ne', Real.log_exp]
      norm_num
      change 4 * Real.log Y ≤ ∫ t in Set.Ioc 0 a, (r * u t - Y)^2 / u t at loss
      linarith only [hd, hp, loss]

/-- The exponential lies strictly above the required quadratic outside
the middle range. The constants leave room for errors in the initial data. -/
theorem probe_gap {q Z : ℝ} (hy : 0 < Y) (hz : 0 < Z) (hq : 0 ≤ q)
    (hcal : q ≤ 101 / 100 + Real.log (Z / Y)) (hout : q ≤ 1 / 2 ∨ 2 ≤ q) :
    Y * (q + q^2 / 32 + 1 / 50) ≤ 99 / 100 * Z := by
  let x := q - 101 / 100
  have hx : x ≤ Real.log (Z / Y) := by unfold x; linarith
  have h1 : (x / 2 + 1)^2 ≤ Real.exp x := by
    have hp : 0 ≤ x / 2 + 1 := by unfold x; linarith
    calc
      _ ≤ (Real.exp (x / 2))^2 := pow_le_pow_left₀ hp (Real.add_one_le_exp _) _
      _ = _ := by rw [sq, ← Real.exp_add, add_halves]
  have h2 := (le_div_iff₀ hy).mp (h1.trans
    ((Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log (div_pos hz hy))))
  have h3 : q + q^2 / 32 + 1 / 50 ≤ 99 / 100 * (x / 2 + 1)^2 := by
    unfold x
    rcases hout with hl | hr
    · nlinarith [sq_nonneg (q - 1 / 2)]
    · nlinarith [sq_nonneg (q - 2)]
  linarith only [mul_le_mul_of_nonneg_left h3 hy.le, h2]

/-- Compare the same reciprocal mass to a second probe. The only
calibration is on the initial data, independently of the interval mass. -/
theorem Segment.far_probe {Z q : ℝ} {C D : ℝ → ℝ}
    (s : Segment Y a b c d w) (h : LogFlow Y a c d u v)
    (z : Segment Z a b C D w) (hz : 1 ≤ Z) (hc : 1 ≤ C b)
    (hp : 0 < C 0 * D 0) (hd : Real.log (C 0 * D 0) - 2 * a * Z ≤ -(99 / 100) * Z)
    (hsize : 5 * Real.log Y ≤ Y / 50)
    (hl : 8 * Y ≤ Real.log (c 0)) (hi : c 0 ≤ d 0)
    (hq : 0 ≤ q) (he : q * Y = 2 * (a * Y - Real.log (c 0)))
    (hcal : q ≤ 101 / 100 + Real.log (Z / Y)) (hout : q ≤ 1 / 2 ∨ 2 ≤ q) :
    Y^5 * (∫ t in Set.Ioc a b, w t) ≤ c 0 * d 0 * Real.exp
      (-2 * a * Y - (a * Y - Real.log (c 0))^2 / Real.log (c 0)) := by
  have hy := s.pos
  have hL : 0 < Real.log (c 0) := by linarith
  have hD : (a * Y - Real.log (c 0))^2 / Real.log (c 0) ≤ Y * q^2 / 32 := by
    rw [div_le_iff₀ hL]
    have he' : a * Y - Real.log (c 0) = q * Y / 2 := by linarith
    rw [he']
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ Y * q^2 by positivity)]
  have hm : 0 ≤ ∫ t in Set.Ioc a b, w t := setIntegral_nonneg measurableSet_Ioc s.weight
  have hM := (le_mul_of_one_le_left hm
    (show 1 ≤ Z * (C b)^2 from one_le_mul_of_one_le_of_one_le hz (by nlinarith))).trans
      z.mass_bound
  refine (mul_le_mul_of_nonneg_left hM (pow_pos hy 5).le).trans ?_
  apply (Real.log_le_log_iff (mul_pos (pow_pos hy 5) (mul_pos hp (Real.exp_pos _)))
    (mul_pos (mul_pos h.c₀ h.d₀) (Real.exp_pos _))).mp
  rw [Real.log_mul (pow_pos hy 5).ne' (mul_pos hp (Real.exp_pos _)).ne', Real.log_pow,
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (mul_pos h.c₀ h.d₀).ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul h.c₀.ne' h.d₀.ne']
  norm_num
  linarith only [probe_gap hy z.pos hq hcal hout, hd, hsize, he, hD, Real.log_le_log h.c₀ hi]

/-- The two-probe obstruction. No simplicity hypothesis, zero count,
finite product or lower mass estimate occurs in the inputs. -/
theorem Segment.no_surplus_two_probes {Z q : ℝ} {C D γ : ℝ → ℝ}
    (s : Segment Y a b c d w) (h : LogFlow Y a c d u v)
    (z : Segment Z a b C D w) (hz : 1 ≤ Z) (hc : 1 ≤ C b)
    (hp : 0 < C 0 * D 0) (hd : Real.log (C 0 * D 0) - 2 * a * Z ≤ -(99 / 100) * Z)
    (hlog : 1 ≤ Real.log Y) (hsize : 250 * (Real.log Y)^3 ≤ Y)
    (hl : 8 * Y ≤ Real.log (c 0)) (hl' : Real.log (c 0) ≤ Y * Real.log Y)
    (hi : c 0 ≤ d 0) (hb : 1 ≤ c b)
    (hq : 0 ≤ q) (he : q * Y = 2 * (a * Y - Real.log (c 0)))
    (hcal : q ≤ 101 / 100 + Real.log (Z / Y))
    (ha : 2 ≤ a) (flow : ∀ t ∈ Set.Ioc (1 : ℝ) 2, LogFlow Y t c d u v)
    (hint : IntegrableOn γ (Set.Ioc (1 : ℝ) 2))
    (hγ : 8 * (∫ t in Set.Ioc (1 : ℝ) 2, γ t) ≤ Real.exp K)
    (hu : ∀ᵐ t ∂volume.restrict (Set.Ioc (1 : ℝ) 2),
      u t * Real.exp (logRatio c d t) = Y * γ t)
    (hk : K - logRatio c d 0 ≤ Real.log Y) :
    Y^5 * (∫ t in Set.Ioc a b, w t) ≤ c 0 * d 0 * Real.exp
      (-2 * a * Y - (a * Y - Real.log (c 0))^2 / Real.log (c 0)) := by
  have hy := s.pos
  have hg : 5 * Real.log Y ≤ Y / 50 := by
    have hpow : Real.log Y ≤ (Real.log Y)^3 := by
      simpa using pow_le_pow_right₀ hlog (show 1 ≤ 3 by decide)
    linarith
  by_cases hout : q ≤ 1 / 2 ∨ 2 ≤ q
  · exact s.far_probe h z hz hc hp hd hg hl hi hq he hcal hout
  have hmid := lt_of_not_ge (fun hh => hout (Or.inl hh))
  have htop := lt_of_not_ge (fun hh => hout (Or.inr hh))
  have hL : 0 < Real.log (c 0) := by linarith
  have hA : Real.log (c 0) ≤ a * Y := by linarith [mul_nonneg hq hy.le]
  let r := a * Y / Real.log (c 0)
  have hr : 1 ≤ r := (one_le_div hL).mpr hA
  have hr' : r ≤ 3 / 2 := (div_le_iff₀ hL).mpr (by
    linarith only [he, hl, hy, mul_le_mul_of_nonneg_right htop.le hy.le])
  have hprod : (r - 1) * Real.log (c 0) = q * Y / 2 := by
    rw [sub_mul, one_mul, show r * Real.log (c 0) = a * Y from div_mul_cancel₀ _ hL.ne']
    linarith
  have hlow : 1 ≤ 4 * (r - 1) * Real.log Y := by
    apply le_of_mul_le_mul_right _ hy
    linarith only [hprod, mul_le_mul_of_nonneg_right hmid.le hy.le,
      mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hr)]
  have hmain : 6 * Real.log Y ≤ Y * (r - 1)^2 := by
    have ht : 1 ≤ (4 * (r - 1) * Real.log Y)^2 := by nlinarith
    have hpos : 0 < Real.log Y := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left ht hpos.le,
      mul_le_mul_of_nonneg_right hsize (sq_nonneg (r - 1)), hpos]
  have hcost : (r^2 - 1) / 2 * (K - logRatio c d 0) ≤ Real.log Y :=
    (mul_le_mul_of_nonneg_left hk (by nlinarith : 0 ≤ (r^2 - 1) / 2)).trans
      (mul_le_of_le_one_left (by linarith) (by nlinarith))
  apply s.no_surplus_of_loss h hb hL hA
  have hx := h.interval_loss (T := 1) (K := K) hy one_pos (by simpa using ha) hr hr'
    (by simpa using flow) γ (by simpa using hint) (by simpa using hγ) (by simpa using hu)
  refine le_trans (le_min ?_ ?_) hx
  · linarith only [hg, hy]
  · linarith only [hmain, hcost, hlog]

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.Segment.no_surplus_two_probes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Segment.no_surplus_two_probes

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.LogFlow.interval_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LogFlow.interval_loss

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.Segment.no_surplus_of_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Segment.no_surplus_of_loss

end RiemannResearch.Analysis.SuzukiTailMass
