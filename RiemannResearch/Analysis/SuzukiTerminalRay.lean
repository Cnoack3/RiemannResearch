/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiCommonProduct
import RiemannResearch.Analysis.SuzukiInitialValues
import RiemannResearch.Analysis.SuzukiProbeDensity
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Positivity from the two terminal values

Suzuki, https://arxiv.org/html/2612.17242v1, (1.14), (1.24), Theorem 4.4
and §7.2 motivate the real system and boundary values. Here the product
identity gives positivity directly without an operator representation.
The analytic construction and the identification of the limit remain inputs.
-/

set_option autoImplicit false
noncomputable section
namespace RiemannResearch.Analysis.SuzukiTailMass

open Real Filter MeasureTheory Set Zeta23 ActualZeroOrdinate
open scoped Topology

structure TerminalRay (T L : ℝ) (c d γ : ℝ → ℝ) : Prop where
  leftAC : ∀ U : ℝ, 0 ≤ U → AbsolutelyContinuousOnInterval c 0 U
  rightAC : ∀ U : ℝ, 0 ≤ U → AbsolutelyContinuousOnInterval d 0 U
  equations : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < γ t ∧
    HasDerivAt c (-exp T * γ t * d t) t ∧ HasDerivAt d (-exp T / γ t * c t) t
  limit_pos : 0 < L
  left_limit : Tendsto c atTop (𝓝 L)
  right_limit : Tendsto d atTop (𝓝 0)

variable {T L : ℝ} {c d γ : ℝ → ℝ}

def rayEnergy (T : ℝ) (c d γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp T * γ t * (d t)^2 + exp T / γ t * (c t)^2

theorem TerminalRay.energy_identity (h : TerminalRay T L c d γ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    c u * d u - c v * d v = ∫ t in Ioc u v, rayEnergy T c d γ t := by
  have hac : AbsolutelyContinuousOnInterval (c * d) u v := by
    have hv := hu.trans huv
    apply ((h.leftAC v hv).mul (h.rightAC v hv)).mono
    rw [uIcc_of_le huv, uIcc_of_le hv]
    exact Icc_subset_Icc hu le_rfl
  have hs : Ioc u v ⊆ Ioi (0 : ℝ) := fun _ hx => lt_of_le_of_lt hu hx.1
  have hf := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le huv, Pi.mul_apply, Pi.mul_apply] at hf
  rw [← neg_sub, ← hf, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) h.equations] with t he
  change -deriv (c * d) t = _
  rw [(he.2.1.mul he.2.2).deriv]
  unfold rayEnergy
  ring

theorem TerminalRay.product_antitone (h : TerminalRay T L c d γ) :
    AntitoneOn (c * d) (Ici 0) := by
  intro u hu v _ huv
  change c v * d v ≤ c u * d u
  rw [← sub_nonneg, h.energy_identity hu huv]
  have hs : Ioc u v ⊆ Ioi (0 : ℝ) := fun _ hx => lt_of_le_of_lt hu hx.1
  apply integral_nonneg_of_ae
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) h.equations] with t he
  change 0 ≤ rayEnergy T c d γ t
  have hg := he.1
  unfold rayEnergy
  positivity

theorem TerminalRay.product_pos (h : TerminalRay T L c d γ)
    {u : ℝ} (hu : 0 ≤ u) : 0 < c u * d u := by
  have hn : ∀ v : ℝ, 0 ≤ v → 0 ≤ (c * d) v := by
    intro v hv
    have hl : Tendsto (c * d) atTop (𝓝 0) := by
      change Tendsto (fun t => c t * d t) atTop (𝓝 0)
      simpa only [mul_zero] using h.left_limit.mul h.right_limit
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop v] with t ht
    exact h.product_antitone hv (hv.trans ht) ht
  by_contra! hbad
  have hz : ∀ t : ℝ, u ≤ t → (c * d) t = 0 := fun t ht =>
    le_antisymm ((h.product_antitone hu (hu.trans ht) ht).trans hbad) (hn t (hu.trans ht))
  obtain ⟨v,ha⟩ := eventually_atTop.1
    ((eventually_ge_atTop u).and (h.left_limit.eventually (Ioi_mem_nhds h.limit_pos)))
  have hv : u ≤ v := (ha v le_rfl).1
  have hs : Ioi v ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (hu.trans hv)
  obtain ⟨t,ht,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioi v) ≠ 0 by simp) (ae_mono (Measure.restrict_mono hs le_rfl) h.equations)
  have heq : c * d =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds (show u < t from lt_of_le_of_lt hv ht)] with x hx
    exact hz x (le_of_lt hx)
  have hez := heq.deriv_eq
  rw [(he.2.1.mul he.2.2).deriv, deriv_const] at hez
  have hg := he.1
  have hp : 0 < c t := (ha t (le_of_lt ht)).2
  have hp' : 0 < exp T / γ t * (c t)^2 := by positivity
  have hn' : 0 ≤ exp T * γ t * (d t)^2 := by positivity
  rw [neg_div] at hez
  linarith only [hez,hp',hn']

theorem TerminalRay.positive (h : TerminalRay T L c d γ) : PositiveRay T c d γ := by
  refine ⟨h.leftAC,h.rightAC,?_,h.equations⟩
  intro u hu
  have hp := h.product_pos hu
  have hc : 0 < c u := by
    by_contra! hbad
    obtain ⟨v,hv,hcv⟩ := ((eventually_ge_atTop u).and
      (h.left_limit.eventually (Ioi_mem_nhds h.limit_pos))).exists
    have ha := (h.leftAC v (hu.trans hv)).continuousOn
    rw [uIcc_of_le (hu.trans hv)] at ha
    obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hv (ha.mono (Icc_subset_Icc hu le_rfl))
      (show (0 : ℝ) ∈ Icc (c u) (c v) from ⟨hbad,le_of_lt (show 0 < c v from hcv)⟩)
    have hx := h.product_pos (hu.trans ht.1)
    simp [hz] at hx
  exact ⟨hc, pos_of_mul_pos_right hp hc.le⟩

/-- Recover both coefficient integrals from the derivatives on compact intervals. -/
theorem PositiveRay.integrable_coefficients (h : PositiveRay T c d γ)
    {X : ℝ} (hx : 0 ≤ X) :
    IntegrableOn γ (Ioc 0 X) ∧ IntegrableOn (fun t => (γ t)⁻¹) (Ioc 0 X) := by
  have hp : ∀ t ∈ uIcc 0 X, 0 < c t ∧ 0 < d t := by
    rw [uIcc_of_le hx]
    exact fun t ht => h.pos t ht.1
  have hd : ContinuousOn (fun t => (-exp T * d t)⁻¹) (uIcc 0 X) :=
    (continuousOn_const.mul (h.rightAC X hx).continuousOn).inv₀
      (fun t ht => mul_ne_zero (neg_ne_zero.mpr (exp_pos T).ne') (hp t ht).2.ne')
  have hc : ContinuousOn (fun t => (-exp T * c t)⁻¹) (uIcc 0 X) :=
    (continuousOn_const.mul (h.leftAC X hx).continuousOn).inv₀
      (fun t ht => mul_ne_zero (neg_ne_zero.mpr (exp_pos T).ne') (hp t ht).1.ne')
  have he := ae_mono (Measure.restrict_mono (show Ioc 0 X ⊆ Ioi (0 : ℝ) from Ioc_subset_Ioi_self)
    le_rfl) h.equations
  constructor
  · apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
      ((h.leftAC X hx).intervalIntegrable_deriv.mul_continuousOn hd)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc, he] with t ht ht'
    change deriv c t * (-exp T * d t)⁻¹ = γ t
    rw [ht'.2.1.deriv]
    have hd' := (h.pos t ht.1.le).2
    field_simp
  · apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
      ((h.rightAC X hx).intervalIntegrable_deriv.mul_continuousOn hc)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc, he] with t ht ht'
    change deriv d t * (-exp T * c t)⁻¹ = (γ t)⁻¹
    rw [ht'.2.2.deriv]
    have hc' := (h.pos t ht.1.le).1
    have hg := ht'.1
    field_simp

/-- An upper bound for the left component with both finite endpoints retained. -/
theorem TerminalRay.reciprocal_bound (h : TerminalRay T L c d γ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    exp T * c v * (∫ t in Ioc u v, (γ t)⁻¹) ≤ d u - d v := by
  have hv := hu.trans huv
  have hac : AbsolutelyContinuousOnInterval d u v := by
    apply (h.rightAC v hv).mono
    rw [uIcc_of_le huv, uIcc_of_le hv]
    exact Icc_subset_Icc hu le_rfl
  have hs : Ioc u v ⊆ Ioi (0 : ℝ) := fun _ hx => lt_of_le_of_lt hu hx.1
  have hi := (h.positive.integrable_coefficients hv).2.mono_set
    (show Ioc u v ⊆ Ioc 0 v from fun t ht => ⟨lt_of_le_of_lt hu ht.1,ht.2⟩)
  have hd := (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp
    hac.intervalIntegrable_deriv
  rw [← integral_const_mul, ← neg_sub, ← hac.integral_deriv_eq_sub,
    intervalIntegral.integral_of_le huv, ← integral_neg]
  refine integral_mono_ae (Integrable.const_mul hi _) (Integrable.neg hd) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_mono (Measure.restrict_mono hs le_rfl) h.equations] with t ht he
  change exp T * c v * (γ t)⁻¹ ≤ -deriv d t
  rw [he.2.2.deriv]
  have hm : c v ≤ c t := h.positive.decreasing (hu.trans ht.1.le) hv ht.2
  calc
    _ ≤ exp T * c t * (γ t)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (exp_pos T).le)
        (inv_nonneg.mpr he.1.le)
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem terminal_collision_floor {K X b H : ℝ} {N : ℕ} {ρ : ℂ} {γ : ℝ → ℝ}
    (hn : 0 < N) (hb : 0 < b) (hK : 8 * π ≤ K) (hx : K + N ≤ X)
    (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (tests : ∀ i : ℕ, i < N → ∃ c d : ℝ → ℝ,
      TerminalRay (K+i) (commonProduct (exp (K+i))) c d γ ∧
      c 0 = normalizedXi b (exp (K+i) + 1/2) ∧
      d 0 = deriv (normalizedXi b) (exp (K+i) + 1/2)) :
    exp (-(4 * (max 0 (xiBudget b + log (ρ.im ^ 2)) + 1))) / 20 *
      (log (K+N) - log K) ≤
      ∫ t in Set.Ioc 0 X, γ t * exp (-probeModel (4 * π) t - t) := by
  obtain ⟨c,d,h,_,_⟩ := tests 0 hn
  have hx' : 0 ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) N, Real.pi_gt_three]
  obtain ⟨hg,hi⟩ := h.positive.integrable_coefficients hx'
  refine ray_collision_floor hb hK hx hρ hm ?_ ?_ hg hi
  · intro i hi'
    obtain ⟨f,g,hf,hc,hd⟩ := tests i hi'
    exact ⟨f,g,hf.positive,hf.left_limit,hc,hd⟩
  · filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
      h.equations] with t ht
    exact ht.1

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.TerminalRay.energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalRay.energy_identity

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.TerminalRay.product_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalRay.product_antitone

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.TerminalRay.product_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalRay.product_pos

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.TerminalRay.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalRay.positive

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.PositiveRay.integrable_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PositiveRay.integrable_coefficients

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.TerminalRay.reciprocal_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TerminalRay.reciprocal_bound

/--
info: 'RiemannResearch.Analysis.SuzukiTailMass.terminal_collision_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_collision_floor

end RiemannResearch.Analysis.SuzukiTailMass
