/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GaussianZeroExcess
import RiemannResearch.Analysis.WeightedHorizontalMultiplicity
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.MontgomeryPhysicalGapTransfer
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian deletion at both signs of the actual ordinates

The motivating question is the Gaussian deletion in the Prime Pair Correlation
research log (18 December 2026). The horizontal multiplicities follow
Goldston, Lee, Schettler and Suriajaya, §7, https://arxiv.org/abs/2503.15449.
The finite pair sum below deletes only the label diagonal. Arbitrarily large
bandwidths are allowed. The absolute upper bound is a separate obligation.
-/

noncomputable section
open Filter Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.GaussianDeletion
open ActualZeroOrdinate ActualZeroCollisionCertificate WeightedHorizontalMultiplicity

def mass (g : ℝ → ℝ) (H x : ℝ) : ℝ :=
  g x * (actualOrdinateMultiplicity H x : ℝ)

def pair (g : ℝ → ℝ) (H a x y u : ℝ) : ℝ :=
  mass g H x * mass g H y * Real.exp (-(a * u ^ 2))

/-- Both orientations of the two signs. Subtract one self-pair per occurrence. -/
def reading (g : ℝ → ℝ) (H a : ℝ) : ℝ :=
  2 * ∑ x ∈ actualOrdinateSupport H,
    ((∑ y ∈ actualOrdinateSupport H, (pair g H a x y (x-y) + pair g H a x y (x+y))) -
      g x ^ 2 * (actualOrdinateMultiplicity H x : ℝ))

/-- Ordered pairs at strictly unequal signed ordinates, including opposite signs. -/
def separated (g : ℝ → ℝ) (H a : ℝ) : ℝ :=
  2 * ∑ x ∈ actualOrdinateSupport H,
    ((∑ y ∈ (actualOrdinateSupport H).erase x, pair g H a x y (x-y)) +
      ∑ y ∈ actualOrdinateSupport H, pair g H a x y (x+y))

theorem reading_exact (g : ℝ → ℝ) (H a : ℝ) :
    reading g H a = 2 * defect g H + separated g H a := by
  unfold reading separated defect
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ (fun y => pair g H a x y (x-y)) hx,
      Nat.cast_pow]
  simp only [pair, mass, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero,
    Real.exp_zero, mul_one]
  ring

theorem separated_nonneg {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (H a : ℝ) :
    0 ≤ separated g H a := by
  have hp (x y u : ℝ) : 0 ≤ pair g H a x y u := by
    unfold pair mass
    exact mul_nonneg (mul_nonneg (mul_nonneg (hg x) (by positivity))
      (mul_nonneg (hg y) (by positivity))) (Real.exp_pos _).le
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    add_nonneg (Finset.sum_nonneg fun _ _ => hp _ _ _)
      (Finset.sum_nonneg fun _ _ => hp _ _ _))

theorem repeated_floor {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x)
    {H K x : ℝ} (h : H ≤ K) (hx : x ∈ actualOrdinateSupport H)
    (hm : 2 ≤ actualOrdinateMultiplicity H x) (a : ℝ) :
    4 * g x ^ 2 ≤ reading g K a := by
  rw [reading_exact]
  linarith [two_copies_persist g h hx hm, separated_nonneg hg K a]

private theorem pair_limit (g : ℝ → ℝ) (H x y : ℝ) {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun a => pair g H a x y u) atTop (𝓝 0) := by
  have ht : Tendsto (fun a : ℝ => -(a * u ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (sq_pos_of_ne_zero hu))
  simpa only [pair, Function.comp_apply, mul_zero] using
    (Real.tendsto_exp_atBot.comp ht).const_mul (mass g H x * mass g H y)

private theorem support_pos {H x : ℝ} (hx : x ∈ actualOrdinateSupport H) : 0 < x := by
  rw [← GUEGapRigidity.image_eq_support] at hx
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
  exact (mem_cutoff.mp hρ).2.1

private theorem sum_zero {s : Finset ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ∀ x ∈ s, Tendsto (fun a => f a x) atTop (𝓝 0)) :
    Tendsto (fun a => ∑ x ∈ s, f a x) atTop (𝓝 0) := by
  simpa using (tendsto_finsetSum s hf)

theorem separated_limit (g : ℝ → ℝ) (H : ℝ) :
    Tendsto (separated g H) atTop (𝓝 0) := by
  unfold separated
  rw [show (0 : ℝ) = 2 * 0 by ring]
  apply Tendsto.const_mul
  refine sum_zero fun x hx => ?_
  rw [show (0 : ℝ) = 0 + 0 by ring]
  apply Tendsto.add
  · refine sum_zero fun y hy => pair_limit g H x y ?_
    exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hy).1)
  · exact sum_zero fun y hy =>
      pair_limit g H x y (add_pos (support_pos hx) (support_pos hy)).ne'

theorem reading_limit (g : ℝ → ℝ) (H : ℝ) :
    Tendsto (reading g H) atTop (𝓝 (2 * defect g H)) := by
  simp only [show reading g H = fun a => 2 * defect g H + separated g H a from
    funext (reading_exact g H)]
  simpa only [add_zero] using (separated_limit g H).const_add (2 * defect g H)

/-- Precision may depend on the cutoff. Pointwise recovery of unit weight
at each fixed ordinate suffices, with no uniform control of the high zeros. -/
theorem absolute_iff {g : ℝ → ℝ → ℝ} (hg : ∀ H x, 0 < g H x)
    (hlim : ∀ x, Tendsto (fun H => g H x) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c) (hc4 : c < 4) :
    (∃ᶠ H in atTop, ∃ a : ℝ, 0 < a ∧ reading (g H) H a < c) ↔
      RiemannHypothesis ∧ ∀ ρ : ℂ, IsNontrivialZero ρ → zeroMult ρ = 1 := by
  rw [← MontgomeryFormFactor.all_cutoffs_critical_simple_iff_global]
  constructor
  · intro h H
    apply (defect_zero_iff (g := fun _ => 1) (fun _ => one_pos) H).mp
    rw [defect_eq_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hm : actualOrdinateMultiplicity H x < 2 := by
      by_contra! hm
      have ht : Tendsto (fun K => 4 * g K x ^ 2) atTop (𝓝 4) := by
        simpa using ((hlim x).pow 2).const_mul (4 : ℝ)
      obtain ⟨K, ⟨a, _, ha⟩, hK, hl⟩ :=
        (h.and_eventually ((eventually_ge_atTop H).and (ht.eventually (lt_mem_nhds hc4)))).exists
      exact (not_lt_of_ge (repeated_floor (fun y => (hg K y).le) hK hx hm a)) (ha.trans hl)
    have hz : actualOrdinateMultiplicity H x - 1 = 0 := by omega
    simp [hz]
  · intro h
    apply Eventually.frequently
    refine Eventually.of_forall fun H => ?_
    have ht := reading_limit (g H) H
    rw [(defect_zero_iff (hg H) H).mpr (h H), mul_zero] at ht
    exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hc))).exists

/-- The mixed scales have an exact square correction. For the two Gaussians
take a,b and u,v to be square roots of the two amplitudes at each endpoint. -/
theorem scale_product (a b u v c : ℝ) :
    (a^2 - c * b^2) * (u^2 - c * v^2) =
      a^2 * u^2 - 2 * c * (a*b) * (u*v) + c^2 * b^2 * v^2 -
        c * (a*v - b*u)^2 := by
  ring

/-- Recovery of the original bounded discrepancy from its signed combination
at heights T, T/5 and T/7. No rate of convergence of the combination is needed. -/
theorem scale_recovery {f : ℝ → ℝ} {C : ℝ}
    (hb : ∀ᶠ T in atTop, |f T| ≤ C)
    (hr : Tendsto (fun T => f T - (2/5) * f (T/5) + (1/7) * f (T/7))
      atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hr ⊢
  intro ε he
  have hs := hr (ε/5) (by positivity)
  have hstep (n : ℕ) : ∀ᶠ T in atTop, |f T| ≤ (19/35)^n * C + ε/2 := by
    induction n with
    | zero =>
      filter_upwards [hb] with T hT
      rw [pow_zero, one_mul]
      linarith
    | succ n ih =>
      have t5 : Tendsto (fun x : ℝ => x/5) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      have t7 : Tendsto (fun x : ℝ => x/7) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      filter_upwards [hs, t5.eventually ih, t7.eventually ih] with T hT h5 h7
      rw [Real.dist_eq, sub_zero, abs_lt] at hT
      rw [pow_succ, abs_le]
      rw [abs_le] at h5 h7
      constructor <;> linarith
  have ht : Tendsto (fun n : ℕ => (19/35 : ℝ)^n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 19/35)
      (by norm_num)).mul_const C
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [hstep n] with T hT
  rw [Real.dist_eq, sub_zero]
  linarith

/-- info: 'RiemannResearch.Analysis.GaussianDeletion.scale_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms scale_recovery
/-- info: 'RiemannResearch.Analysis.GaussianDeletion.reading_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reading_exact
/-- info: 'RiemannResearch.Analysis.GaussianDeletion.absolute_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms absolute_iff

end RiemannResearch.Analysis.GaussianDeletion
