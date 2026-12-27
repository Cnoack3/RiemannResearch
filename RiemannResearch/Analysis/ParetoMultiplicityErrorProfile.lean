/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityAverage
import RiemannResearch.Analysis.ParetoMultiplicityStrict
import RiemannResearch.Analysis.ParetoMultiplicityRank
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ParetoMultiplicityJumps
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Exact norm profile of the moving average

The error is the upper envelope of the tents centered at multiple
ordinates, with height 1/2 and radius h. A threshold characterization
also handles the case with no multiple ordinate.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open ParetoFlag

/-- Changing the reference flag cannot reduce the error at a jump. -/
theorem tent_lower (rh : RiemannHypothesis) {h γ : ℝ} (hh : 0 < h)
    (hγ : Jump γ) (t : ℝ) :
    (2*h)⁻¹ * (h - |γ - t|) ≤ ‖average h t - gramFlag t‖ := by
  have he := (average_contact_iff rh hh γ).mpr hγ
  have hl : 1/2 ≤ ‖average h γ - gramFlag t‖ := by
    by_cases hj : lost γ + 1 = lost t + 1
    · unfold gramFlag at *
      rw [hj] at he
      exact he.ge
    · have ht := norm_sub_le_norm_sub_add_norm_sub (gramFlag γ) (average h γ) (gramFlag t)
      have hd : ‖gramFlag γ - gramFlag t‖ = 1 := flag_norm_sub hj
      rw [hd,norm_sub_rev (gramFlag γ),he] at ht
      linarith
  have ht := norm_sub_le_norm_sub_add_norm_sub (average h γ) (average h t) (gramFlag t)
  have hc : (2*h)⁻¹ * h = 1/2 := by field_simp
  rw [mul_sub,hc]
  linarith only [hl,ht,average_variation rh hh t γ]

private theorem lost_of_clear (rh : RiemannHypothesis) {t δ : ℝ}
    (hclear : ∀ γ, Jump γ → δ ≤ |γ - t|) (s : ℝ) (hs : |s - t| < δ) : lost s = lost t := by
  obtain ⟨ha,hb⟩ := abs_lt.mp hs
  rcases le_total s t with h|h
  · apply (lost_mono rh h).eq_or_lt.resolve_right
    intro hl
    obtain ⟨γ,⟨hg,hu⟩,hj⟩ := (lost_lt_iff rh h).mp hl
    have he := hclear γ hj
    rw [abs_of_nonpos (sub_nonpos.mpr hu)] at he
    linarith
  · symm
    apply (lost_mono rh h).eq_or_lt.resolve_right
    intro hl
    obtain ⟨γ,⟨hg,hu⟩,hj⟩ := (lost_lt_iff rh h).mp hl
    have he := hclear γ hj
    rw [abs_of_pos (sub_pos.mpr hg)] at he
    linarith

/-- Exact closed sublevel sets. In particular δ = h detects exactly
the heights with zero approximation error, including the endpoints. -/
theorem error_profile (rh : RiemannHypothesis) {h δ : ℝ} (hh : 0 < h)
    (hd : 0 ≤ δ) (hu : δ ≤ h) (t : ℝ) :
    ‖average h t - gramFlag t‖ ≤ (2*h)⁻¹ * (h-δ) ↔ ∀ γ, Jump γ → δ ≤ |γ - t| := by
  constructor
  · intro he γ hj
    have hl := (tent_lower rh hh hj t).trans he
    have hd' := le_of_mul_le_mul_left hl (by positivity)
    linarith only [hd']
  · intro hclear
    by_contra! hn
    rw [inv_mul_eq_div,div_lt_iff₀ (by positivity)] at hn
    let e := ‖average h t - gramFlag t‖
    let r := (δ + (h-e*(2*h)))/2
    have he : e * (2*h) ≤ h := by
      nlinarith [show e ≤ 1/2 from average_half rh hh t]
    change h-δ < e * (2*h) at hn
    have hr : 0 ≤ r := by unfold r; linarith
    have hr' : r < δ := by unfold r; linarith
    have hg := average_gap rh hh hr (hr'.le.trans hu) t
      (fun s hs => lost_of_clear rh hclear s (hs.trans_lt hr'))
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)] at hg
    change e * (2*h) ≤ h-r at hg
    unfold r at hg
    linarith

theorem error_at_nearest (rh : RiemannHypothesis) {h γ t : ℝ} (hh : 0 < h)
    (hj : Jump γ) (hd : |γ - t| ≤ h) (hne : ∀ u, Jump u → |γ - t| ≤ |u - t|) :
    ‖average h t - gramFlag t‖ = (2*h)⁻¹ * (h - |γ - t|) :=
  le_antisymm ((error_profile rh hh (abs_nonneg _) hd t).mpr hne) (tent_lower rh hh hj t)

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.tent_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tent_lower

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.error_profile'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms error_profile

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.error_at_nearest'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms error_at_nearest

end RiemannResearch.Analysis.ParetoMultiplicity
