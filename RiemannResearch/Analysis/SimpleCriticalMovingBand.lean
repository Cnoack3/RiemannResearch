/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualInghamMovingBand
import RiemannResearch.Analysis.ActualZeroCollisionDensity

/-!
# A moving-band criterion for simple critical-line zeros

The occurrence count in Goldston, Lee, Schettler and Suriajaya,
<https://doi.org/10.1112/mtk.70127>, retains analytic multiplicity.
An off-line zero has a reflected partner at the same ordinate. On the
critical line a zero of order k > 1 contributes all k copies to the
simple-critical deficit. The finite identities separate these charges.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate
open ActualZeroOrdinate

/-- Count all analytic copies of critical-line zeros whose order differs from one. -/
def nonsimpleCriticalMass (T : ℝ) : ℝ :=
  realSum T (fun ρ => if ρ.re = 1/2 ∧ zeroMult ρ ≠ 1 then 1 else 0)

theorem nonsimpleCriticalMass_eq_line_sub_simple (T : ℝ) :
    nonsimpleCriticalMass T = (N0 0 T : ℝ) - (simpleCriticalCount T : ℝ) := by
  classical
  have hs : (simpleCriticalCount T : ℝ) =
      realSum T (fun ρ => if ρ.re = 1/2 ∧ zeroMult ρ = 1 then 1 else 0) := by
    rw [realSum_eq_copies]
    change _ = ∑ i : Copies T, if i.1.1.re = 1/2 ∧ zeroMult i.1.1 = 1 then (1 : ℝ) else 0
    rw [← Finset.sum_filter]
    simp [simpleCriticalCount, simpleCriticalCopies]
  rw [eq_sub_iff_add_eq, hs, onLineCount_eq_realSum, nonsimpleCriticalMass, ← realSum_add]
  apply congrArg (realSum T)
  funext ρ
  by_cases h : ρ.re = 1/2 <;> by_cases hk : zeroMult ρ = 1 <;> simp [h,hk]

/-- Every off-line pair contributes twice its right-hand analytic order.
All copies of multiple zeros on the critical line are accounted for separately. -/
theorem simpleCritical_deficit_eq_right_and_nonsimple (T : ℝ) :
    (Ncount 0 T : ℝ) - (simpleCriticalCount T : ℝ) =
      2 * rightStrictTail T 0 + nonsimpleCriticalMass T := by
  have h := strictTail_zero_add_onLineCount T
  rw [strictTail_eq_twice_right T 0 le_rfl] at h
  rw [nonsimpleCriticalMass_eq_line_sub_simple]
  linarith only [h]

/-- With a positive right displacement, equality at the outer edge belongs to its inclusive tail. -/
theorem simpleCritical_deficit_eq_band_and_nonsimple {T σ : ℝ} (hσ : 1/2 < σ) :
    (Ncount 0 T : ℝ) - (simpleCriticalCount T : ℝ) =
      2 * (rightOpenBandCount T σ + rightInclusiveCount T σ) + nonsimpleCriticalMass T := by
  rw [rightOpenBandCount_add_inclusive hσ, simpleCritical_deficit_eq_right_and_nonsimple]

/-- Joint density one splits into critical-line density one and a negligible
linear mass of multiple roots on that line. -/
theorem simpleCriticalDensity_iff_criticalDensity_and_nonsimpleCritical :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun T : ℝ => nonsimpleCriticalMass T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  let s := fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)
  let l := fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)
  let m := fun T : ℝ => nonsimpleCriticalMass T / (Ncount 0 T : ℝ)
  have hm (T : ℝ) : m T = l T - s T := by
    dsimp only [s,l,m]
    rw [nonsimpleCriticalMass_eq_line_sub_simple, sub_div]
  have hlower (T : ℝ) : s T ≤ l T := by
    have h : 0 ≤ nonsimpleCriticalMass T := realSum_nonneg T _ (fun ρ _ => by
      split_ifs <;> norm_num)
    rw [nonsimpleCriticalMass_eq_line_sub_simple] at h
    exact div_le_div_of_nonneg_right (sub_nonneg.mp h) (Nat.cast_nonneg _)
  have hu : ∀ᶠ T : ℝ in atTop, l T ≤ 1 := by
    filter_upwards [eventually_count_pos] with T hN
    apply (div_le_one (Nat.cast_pos.mpr hN : 0 < (Ncount 0 T : ℝ))).mpr
    linarith only [strictTail_zero_add_onLineCount T, strictTail_nonneg T 0]
  change Tendsto s atTop (𝓝 1) ↔ Tendsto l atTop (𝓝 1) ∧ Tendsto m atTop (𝓝 0)
  constructor
  · intro hs
    have hl : Tendsto l atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      hs tendsto_const_nhds (Eventually.of_forall hlower) hu
    refine ⟨hl, ?_⟩
    simpa only [sub_self] using (hl.sub hs).congr' (Eventually.of_forall fun T => (hm T).symm)
  · rintro ⟨hl, hmass⟩
    have hs := (hl.sub hmass).congr' (Eventually.of_forall fun T =>
      show l T - m T = s T by linarith only [hm T])
    simpa only [sub_zero] using hs

/-- For every edge whose inclusive exterior is o(N), the joint simple-critical
target is equivalent to two linear occurrence counts in the retained strip. -/
theorem simpleCriticalDensity_iff_band_and_nonsimpleCritical (σ : ℝ → ℝ)
    (hσ : ∀ᶠ T : ℝ in atTop, 1/2 < σ T)
    (hfar : Tendsto (fun T : ℝ => rightInclusiveCount T (σ T) / (Ncount 0 T : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ => rightOpenBandCount T (σ T) / (Ncount 0 T : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ => nonsimpleCriticalMass T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  let s := fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)
  let b := fun T : ℝ => rightOpenBandCount T (σ T) / (Ncount 0 T : ℝ)
  let f := fun T : ℝ => rightInclusiveCount T (σ T) / (Ncount 0 T : ℝ)
  let m := fun T : ℝ => nonsimpleCriticalMass T / (Ncount 0 T : ℝ)
  have hb0 (T : ℝ) : 0 ≤ b T := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply realSum_nonneg
    intro ρ _
    split_ifs <;> norm_num
  have hm0 (T : ℝ) : 0 ≤ m T := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply realSum_nonneg
    intro ρ _
    split_ifs <;> norm_num
  have hf0 (T : ℝ) : 0 ≤ f T := div_nonneg (rightInclusiveCount_nonneg _ _) (Nat.cast_nonneg _)
  have he : ∀ᶠ T : ℝ in atTop, 1-s T = 2*(b T+f T)+m T := by
    filter_upwards [hσ,eventually_count_pos] with T hσ hN
    have hn : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have h := simpleCritical_deficit_eq_band_and_nonsimple (T := T) hσ
    dsimp only [s,b,f,m]
    field_simp [hn]
    linarith only [h]
  change Tendsto s atTop (𝓝 1) ↔ Tendsto b atTop (𝓝 0) ∧ Tendsto m atTop (𝓝 0)
  constructor
  · intro hs
    have hd : Tendsto (fun T => 1 - s T) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hs
    refine ⟨squeeze_zero' (Eventually.of_forall hb0) ?_ hd,
      squeeze_zero' (Eventually.of_forall hm0) ?_ hd⟩
    · exact he.mono fun T h => by linarith only [h, hb0 T, hf0 T, hm0 T]
    · exact he.mono fun T h => by linarith only [h, hb0 T, hf0 T]
  · rintro ⟨hb, hm⟩
    have hd : Tendsto (fun T => 2*(b T+f T)+m T) atTop (𝓝 0) := by
      simpa using (((hb.add hfar).const_mul 2).add hm)
    have hs := (tendsto_const_nhds (x := (1:ℝ))).sub hd
    simp only [sub_zero] at hs
    exact hs.congr' (he.mono fun T h => by change 1-(2*(b T+f T)+m T) = s T; linarith only [h])

/-- The formal Ingham density band discharges the inclusive exterior for any diverging margin. -/
theorem simpleCriticalDensity_iff_inghamBand_and_nonsimpleCritical (g : ℝ → ℝ)
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ => rightOpenBandCount T (inghamDensityBandEdge T (g T)) /
        (Ncount 0 T : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ => nonsimpleCriticalMass T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  apply simpleCriticalDensity_iff_band_and_nonsimpleCritical _ _ (tendsto_inclusiveFraction_inghamDensityBandEdge g hg)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, hg.eventually_gt_atTop 0]
    with T hL hmargin
  unfold inghamDensityBandEdge
  exact lt_add_of_pos_right _ (div_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (Real.log_nonneg hL)) (mul_pos (by norm_num) hmargin))
    (zero_lt_one.trans_le hL))

/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.nonsimpleCriticalMass_eq_line_sub_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonsimpleCriticalMass_eq_line_sub_simple
/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.simpleCritical_deficit_eq_right_and_nonsimple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCritical_deficit_eq_right_and_nonsimple
/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.simpleCritical_deficit_eq_band_and_nonsimple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCritical_deficit_eq_band_and_nonsimple
/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.simpleCriticalDensity_iff_criticalDensity_and_nonsimpleCritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCriticalDensity_iff_criticalDensity_and_nonsimpleCritical
/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.simpleCriticalDensity_iff_band_and_nonsimpleCritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCriticalDensity_iff_band_and_nonsimpleCritical
/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.simpleCriticalDensity_iff_inghamBand_and_nonsimpleCritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCriticalDensity_iff_inghamBand_and_nonsimpleCritical

end RiemannResearch.Analysis.ActualZeroCollisionCertificate
