/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualSelbergMicroscopicBands
import RiemannResearch.Analysis.SimpleCriticalMovingBand

/-!
# A single weighted test for the two critical-line density targets

The right half of the punctured strip carries weight exp(−(β−1/2) log T).
It dominates every fixed microscopic band up to a constant depending on
the band. A positive uniform Selberg slope gives the converse through the
fixed-band criterion. The simple-critical test also counts every analytic
copy of each nonsimple zero on the critical line.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

/-- Sum the decaying right-hand weight over every analytic occurrence. -/
def weightedRightMass (T : ℝ) : ℝ :=
  realSum T (fun ρ => if 1 / 2 < ρ.re then Real.exp (-((ρ.re - 1 / 2) * Real.log T)) else 0)

theorem weightedRightMass_nonneg (T : ℝ) : 0 ≤ weightedRightMass T := by
  apply realSum_nonneg
  intro ρ _
  split_ifs <;> positivity

theorem weightedRightMass_le_rightStrictTail {T : ℝ} (hT : 1 < T) :
    weightedRightMass T ≤ rightStrictTail T 0 := by
  unfold weightedRightMass rightStrictTail
  apply realSum_mono
  intro ρ _
  simp only [add_zero]
  by_cases hr : 1 / 2 < ρ.re
  · simp only [if_pos hr]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hr.le) (Real.log_pos hT).le))
  · simp only [if_neg hr, le_refl]

/-- Even for a moving height, an outer edge exactly at the width is excluded. -/
theorem rightOpenBandCount_le_exp_mul_weightedRightMass {T : ℝ} (hT : 1 < T) (M : ℝ) :
    rightOpenBandCount T (1 / 2 + M / Real.log T) ≤ Real.exp M * weightedRightMass T := by
  unfold rightOpenBandCount weightedRightMass
  rw [mul_comm (Real.exp M), ← realSum_mul_const]
  apply realSum_mono
  intro ρ _
  by_cases h : 1 / 2 < ρ.re ∧ ρ.re < 1 / 2 + M / Real.log T
  · simp only [if_pos h, if_pos h.1, ← Real.exp_add]
    apply Real.one_le_exp_iff.mpr
    have hd : ρ.re - 1 / 2 < M / Real.log T := by linarith only [h.2]
    linarith only [(lt_div_iff₀ (Real.log_pos hT)).mp hd]
  · simp only [if_neg h]
    split_ifs <;> positivity

theorem criticalDensity_iff_weightedRightMass {a : ℝ} (ha : 0 < a) (hs : UniformSelbergDensity a) :
    Tendsto (fun T : ℝ => (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ => weightedRightMass T / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hz : Tendsto (fun T : ℝ => 1 - (N0 0 T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    apply squeeze_zero' (Eventually.of_forall fun T =>
      div_nonneg (weightedRightMass_nonneg T) (Nat.cast_nonneg _)) _ hz
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos] with T hT hN
    have hn : (0 : ℝ) < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr hN
    have hd := strictTail_zero_add_onLineCount T
    rw [strictTail_eq_twice_right T 0 le_rfl] at hd
    have hl := weightedRightMass_le_rightStrictTail hT
    have hnw := weightedRightMass_nonneg T
    change weightedRightMass T / (Ncount 0 T : ℝ) ≤ 1 - (N0 0 T : ℝ) / (Ncount 0 T : ℝ)
    have hdiv : 1 - (N0 0 T : ℝ) / (Ncount 0 T : ℝ) =
        ((Ncount 0 T : ℝ) - (N0 0 T : ℝ)) / (Ncount 0 T : ℝ) := by
      rw [sub_div, div_self hn.ne']
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by linarith only [hd, hl, hnw]) hn.le
  · intro h
    apply (criticalDensity_iff_fixedSelbergBands ha hs).mpr
    intro M _
    have hz : Tendsto (fun T : ℝ => Real.exp (M : ℝ) *
        (weightedRightMass T / (Ncount 0 T : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using h.const_mul (Real.exp (M : ℝ))
    apply squeeze_zero' _ _ hz
    · apply Eventually.of_forall
      intro T
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply realSum_nonneg
      intro ρ _
      split_ifs <;> norm_num
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right
        (rightOpenBandCount_le_exp_mul_weightedRightMass hT (M : ℝ))
        (Nat.cast_nonneg (Ncount 0 T) : (0 : ℝ) ≤ _)

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.criticalDensity_iff_weightedRightMass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms criticalDensity_iff_weightedRightMass

end RiemannResearch.Analysis.ActualZeroOrdinate

namespace RiemannResearch.Analysis.ActualZeroCollisionCertificate
open ActualZeroOrdinate

theorem simpleCriticalDensity_iff_weightedDeficit {a : ℝ} (ha : 0 < a)
    (hs : UniformSelbergDensity a) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun T : ℝ => (2 * weightedRightMass T + nonsimpleCriticalMass T) /
        (Ncount 0 T : ℝ)) atTop (𝓝 0) := by
  rw [simpleCriticalDensity_iff_criticalDensity_and_nonsimpleCritical,
    criticalDensity_iff_weightedRightMass ha hs]
  have hm (T : ℝ) : 0 ≤ nonsimpleCriticalMass T :=
    realSum_nonneg T _ (fun ρ _ => by split_ifs <;> norm_num)
  constructor
  · rintro ⟨hr, hc⟩
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using (hr.const_mul 2).add hc
  · intro ht
    constructor
    · apply squeeze_zero' (Eventually.of_forall fun T =>
        div_nonneg (weightedRightMass_nonneg T) (Nat.cast_nonneg _)) _ ht
      exact Eventually.of_forall fun T => div_le_div_of_nonneg_right
        (by linarith only [weightedRightMass_nonneg T, hm T]) (Nat.cast_nonneg _)
    · apply squeeze_zero' (Eventually.of_forall fun T =>
        div_nonneg (hm T) (Nat.cast_nonneg _)) _ ht
      exact Eventually.of_forall fun T => div_le_div_of_nonneg_right
        (by linarith only [weightedRightMass_nonneg T]) (Nat.cast_nonneg _)

/--
info: 'RiemannResearch.Analysis.ActualZeroCollisionCertificate.simpleCriticalDensity_iff_weightedDeficit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms simpleCriticalDensity_iff_weightedDeficit

end RiemannResearch.Analysis.ActualZeroCollisionCertificate
