/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SelbergDyadicRectangles
import RiemannResearch.Analysis.ActualSelbergCurvedFrontier
import RiemannResearch.Analysis.ActualSelbergInghamSwitch
import RiemannResearch.Analysis.ActualInghamOneLogBand
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! # Optimal one-log cost of the two proved envelopes

Source: the Compact Orbit Selberg transition question. This optimizes the
joint upper envelope at a common constant. Sharpness refers to that
envelope and makes no lower-bound assertion for the zero count.
-/

noncomputable section
open Filter Set
namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- The derivative of d times the curved one-log slope. -/
def inghamContactSlope (u x : ℝ) : ℝ :=
  12 * (1 + u) / (3 - 2 * x)^2

/-- The full signed tangent identity includes the curvature remainder. -/
theorem inghamLogCost_tangent (a u : ℝ) {d x : ℝ} (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    (a - inghamOneLogSlope u d) * d =
      (a - inghamOneLogSlope u x) * x + (a - inghamContactSlope u x) * (d - x) -
        24 * (1 + u) * (d - x)^2 / ((3 - 2 * d) * (3 - 2 * x)^2) := by
  have hd' : 0 < 3 - 2 * d := by linarith only [hd.2]
  have hx' : 0 < 3 - 2 * x := by linarith only [hx.2]
  have hd0 := hd.1
  have hx0 := hx.1
  unfold inghamOneLogSlope inghamContactSlope
  field_simp
  ring

/-- Locate the maximum cost for any requested slope at least one.
Below the first contact use the slope-one switch r. In the interior use
the tangent contact. Above the last tangent use the right endpoint. -/
theorem selbergLogCost_max {T a x : ℝ} (hT : 1 < Real.log T) (ha : 1 ≤ a)
    (hx : x ∈ Icc (selbergTransitionDisplacement 1 T) (1 / 2))
    (hleft : x = selbergTransitionDisplacement 1 T ∨
      inghamContactSlope (Real.log (Real.log T) / Real.log T) x ≤ a)
    (hright : x = 1 / 2 ∨ a ≤ inghamContactSlope (Real.log (Real.log T) / Real.log T) x) :
    IsGreatest (selbergLogCost a T '' Icc (0 : ℝ) (1 / 2))
      ((a - inghamOneLogSlope (Real.log (Real.log T) / Real.log T) x) *
        (x * Real.log T)) := by
  let r := selbergTransitionDisplacement 1 T
  let u := Real.log (Real.log T) / Real.log T
  have hL : 0 < Real.log T := zero_lt_one.trans hT
  have hu : 0 < u := div_pos (Real.log_pos hT) hL
  have hr : r ∈ Ioc (0 : ℝ) (1 / 2) :=
    (Ioo_subset_Ioc_self (selbergTransitionDisplacement_mem_strip zero_lt_one (by norm_num) hT))
  have hx' : x ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hr.1.trans_le hx.1, hx.2⟩
  have he : inghamOneLogSlope u r = 1 :=
    (inghamOneLogSlope_compare_transition zero_lt_one hT hr).2.1.mpr rfl
  have hax : 1 ≤ inghamOneLogSlope u x :=
    le_of_not_gt fun hs => (not_lt_of_ge hx.1)
      ((inghamOneLogSlope_compare_transition zero_lt_one hT hx').1.mp hs)
  refine ⟨⟨x, ⟨hx'.1.le, hx'.2⟩, ?_⟩, ?_⟩
  · unfold selbergLogCost
    rw [max_eq_right hax]
  have up (y : ℝ) (hy : y ∈ Icc r (1 / 2)) :
      (a - inghamOneLogSlope u y) * (y * Real.log T) ≤
        (a - inghamOneLogSlope u x) * (x * Real.log T) := by
    have hy' : y ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hr.1.trans_le hy.1, hy.2⟩
    have ht : (a - inghamContactSlope u x) * (y - x) ≤ 0 := by
      rcases le_total x y with h | h
      · rcases hright with heq | ht
        · rw [show y = x by linarith only [heq, hy.2, h], sub_self, mul_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr h)
      · rcases hleft with heq | ht
        · rw [show y = x from le_antisymm h (heq.le.trans hy.1), sub_self, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) (sub_nonpos.mpr h)
    have hden : 0 < 3 - 2 * y := by linarith only [hy.2]
    have hrem : 0 ≤ 24 * (1 + u) * (y - x)^2 / ((3 - 2 * y) * (3 - 2 * x)^2) := by positivity
    rw [← mul_assoc, ← mul_assoc, inghamLogCost_tangent a u hy' hx']
    exact mul_le_mul_of_nonneg_right (by linarith only [ht, hrem]) hL.le
  rintro _ ⟨d, hd, rfl⟩
  unfold selbergLogCost
  rcases le_total r d with hlo | hlo
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (le_max_right _ _) a)
      (mul_nonneg hd.1 hL.le)).trans (up d ⟨hlo, hd.2⟩)
  · have h := up r ⟨le_rfl, hr.2⟩
    rw [he] at h
    exact (mul_le_mul (sub_le_sub_left (le_max_left _ _) a)
      (mul_le_mul_of_nonneg_right hlo hL.le) (mul_nonneg hd.1 hL.le)
      (sub_nonneg.mpr ha)).trans h

/-- All target slopes a ≥ 1 have an attained cost. The maximizing displacement
is either an endpoint of the curved region or a tangent there. -/
theorem selbergLogCost_optimizer {T a : ℝ} (hT : 1 < Real.log T) (ha : 1 ≤ a) :
    let u := Real.log (Real.log T) / Real.log T
    let r := selbergTransitionDisplacement 1 T
    ∃ x ∈ Icc r (1 / 2), (x = r ∨ inghamContactSlope u x ≤ a) ∧
      (x = 1 / 2 ∨ a ≤ inghamContactSlope u x) ∧
      IsGreatest (selbergLogCost a T '' Icc (0 : ℝ) (1 / 2))
        ((a - inghamOneLogSlope u x) * (x * Real.log T)) := by
  intro u r
  have hr : r < 1 / 2 :=
    (selbergTransitionDisplacement_mem_strip zero_lt_one (by norm_num) hT).2
  suffices ∃ x ∈ Icc r (1 / 2), (x = r ∨ inghamContactSlope u x ≤ a) ∧
      (x = 1 / 2 ∨ a ≤ inghamContactSlope u x) by
    obtain ⟨x, hx, hl, hr⟩ := this
    exact ⟨x, hx, hl, hr, selbergLogCost_max hT ha hx hl hr⟩
  rcases le_total a (inghamContactSlope u r) with hl | hl
  · exact ⟨r, ⟨le_rfl, hr.le⟩, Or.inl rfl, Or.inr hl⟩
  rcases le_total (inghamContactSlope u (1 / 2)) a with he | he
  · exact ⟨1 / 2, ⟨hr.le, le_rfl⟩, Or.inr he, Or.inl rfl⟩
  have hc : ContinuousOn (inghamContactSlope u) (Icc r (1 / 2)) := by
    unfold inghamContactSlope
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    exact pow_ne_zero _ (show 3 - 2 * x ≠ 0 by linarith only [hx.2])
  obtain ⟨x, hx, heq⟩ := intermediate_value_Icc hr.le hc (show a ∈
    Icc (inghamContactSlope u r) (inghamContactSlope u (1 / 2)) from ⟨hl, he⟩)
  exact ⟨x, hx, Or.inr heq.le, Or.inr heq.ge⟩

/-- On the whole interval from one to the first tangent slope, the exact
prefactor of the joint majorant is exp((a−1) r log T). This works with
one constant even for height-dependent slopes. -/
theorem actual_selberg_through_contact :
    ∃ K : ℝ, 0 < K ∧ ∀ T ≥ 2, 1 < Real.log T →
      let r := selbergTransitionDisplacement 1 T
      let u := Real.log (Real.log T) / Real.log T
      ∀ a ∈ Icc 1 (inghamContactSlope u r),
        SelbergDensityBound T (K * Real.exp ((a - 1) * (r * Real.log T))) a := by
  obtain ⟨K, hk, h⟩ := actual_count_selbergLogCost
  refine ⟨K, hk, ?_⟩
  intro T ht hT r u a ha σ hσ
  have hr : r ∈ Ioc (0 : ℝ) (1 / 2) :=
    Ioo_subset_Ioc_self (selbergTransitionDisplacement_mem_strip zero_lt_one (by norm_num) hT)
  have he : inghamOneLogSlope u r = 1 :=
    (inghamOneLogSlope_compare_transition zero_lt_one hT hr).2.1.mpr rfl
  let d := σ - 1 / 2
  have hd : d ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨sub_nonneg.mpr hσ.1, by dsimp [d]; linarith only [hσ.2]⟩
  have hcost := (selbergLogCost_max (x := r) hT ha.1 ⟨le_rfl, hr.2⟩
    (Or.inl rfl) (Or.inr ha.2)).2 (mem_image_of_mem _ hd)
  rw [he] at hcost
  have hs := h T ht _ hd a
  rw [show 1 / 2 + d = σ by dsimp [d]; ring] at hs
  rw [mul_assoc (K * _)]
  have ht₀ : 0 < T := by linarith
  have hl : 0 < Real.log T := by linarith
  exact hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) hk.le) (by positivity))

/-- The first contact covers strictly more than the old range, with strictly
smaller log cost per unit of slope increase. -/
theorem first_contact_improvement {T : ℝ} (hT : 1 < Real.log T) :
    let r := selbergTransitionDisplacement 1 T
    let u := Real.log (Real.log T) / Real.log T
    4 / 3 < inghamContactSlope u r ∧ r * Real.log T < 6 * Real.log (Real.log T) := by
  intro r u
  have hr : r ∈ Ioo (0 : ℝ) (1 / 2) :=
    selbergTransitionDisplacement_mem_strip zero_lt_one (by norm_num) hT
  have hL := zero_lt_one.trans hT
  have hu : 0 < u := div_pos (Real.log_pos hT) hL
  have he : 2 * 1 * r ^ 2 + (4 - 3 * 1 + 8 * u) * r - 6 * u = 0 :=
    (selbergTransitionDisplacement_root zero_lt_one hT).2
  constructor
  · have hp : 0 < 3 - 2 * r := by linarith only [hr.2]
    rw [inghamContactSlope, lt_div_iff₀ (pow_pos hp 2)]
    nlinarith only [hu, hr.1, mul_lt_mul_of_pos_right hr.2 hr.1]
  · have hb : r < 6 * u := by nlinarith only [he, mul_pos hu hr.1, sq_nonneg r]
    have hc := mul_lt_mul_of_pos_right hb hL
    dsimp only [u] at hc
    rwa [mul_assoc, div_mul_cancel₀ _ hL.ne'] at hc

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.first_contact_improvement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_contact_improvement

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.inghamLogCost_tangent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inghamLogCost_tangent

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selbergLogCost_max'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selbergLogCost_max

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.selbergLogCost_optimizer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selbergLogCost_optimizer

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.actual_selberg_through_contact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms actual_selberg_through_contact

end RiemannResearch.Analysis.ActualZeroOrdinate
