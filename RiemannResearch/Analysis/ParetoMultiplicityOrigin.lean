/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityErrorProfile
import RiemannResearch.Analysis.ParetoMultiplicityAverage
import RiemannResearch.Analysis.ParetoMultiplicityStrict
import RiemannResearch.Analysis.ParetoMultiplicityRank
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ParetoMultiplicityJumps
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Detecting the first positive multiple ordinate from the origin

One observation point is enough if the window width may vary.
Twice the half-width times the remaining margin is the width
truncated at the first positive multiple ordinate.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open SelbergSharp

/-- Scale the strict margin at height zero by the full window width. -/
def reach (h : ℝ) : ℝ := h * (1 - 2 * ‖average h 0 - gramFlag 0‖)

private theorem jump_pos {t : ℝ} (ht : Jump t) : 0 < t := by
  obtain ⟨_,_,hp,rfl,_⟩ := ht
  exact hp

theorem first_jump (rh : RiemannHypothesis) (hs : ¬ Simple) :
    ∃ γ : ℝ, IsLeast {t | Jump t} γ := by
  obtain ⟨T,hT⟩ := exists_jump rh hs
  have hf := finite_contacts rh one_pos T
  obtain ⟨γ,hmem,hmin⟩ := hf.toFinset.exists_min_image id
    ⟨T,hf.mem_toFinset.mpr ⟨le_rfl,(average_contact_iff rh one_pos T).mpr hT⟩⟩
  have hg := hf.mem_toFinset.mp hmem
  refine ⟨γ,(average_contact_iff rh one_pos γ).mp hg.2,?_⟩
  intro u hu
  rcases le_total u T with h|h
  · exact hmin u (hf.mem_toFinset.mpr ⟨h,(average_contact_iff rh one_pos u).mpr hu⟩)
  · exact hg.1.trans h

theorem reach_iff (rh : RiemannHypothesis) {h δ : ℝ} (hh : 0 < h)
    (hd : 0 ≤ δ) (hu : δ ≤ h) :
    δ ≤ reach h ↔ ∀ γ, Jump γ → δ ≤ γ := by
  have he : δ ≤ reach h ↔ ‖average h 0 - gramFlag 0‖ ≤ (2*h)⁻¹ * (h-δ) := by
    rw [reach, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    constructor <;> intro ha <;> linarith
  rw [he,error_profile rh hh hd hu]
  constructor <;> intro ht γ hj <;> simpa only [sub_zero,abs_of_pos (jump_pos hj)] using ht γ hj

/-- Exact reconstruction, including the point where the width reaches γ. -/
theorem reach_first (rh : RiemannHypothesis) {γ : ℝ} (hg : IsLeast {t | Jump t} γ)
    {h : ℝ} (hh : 0 < h) : reach h = min h γ := by
  have hp := jump_pos hg.1
  have hu : reach h ≤ h := by
    unfold reach
    nlinarith [mul_nonneg hh.le (norm_nonneg (average h 0 - gramFlag 0))]
  have hl : min h γ ≤ reach h :=
    (reach_iff rh hh (le_min hh.le hp.le) (min_le_left h γ)).mpr
      (fun _ ht => (min_le_right h γ).trans (hg.2 ht))
  have hn := (le_min hh.le hp.le).trans hl
  exact le_antisymm (le_min hu ((reach_iff rh hh hn hu).mp le_rfl γ hg.1)) hl

theorem reach_of_simple (rh : RiemannHypothesis) (hs : Simple) {h : ℝ} (hh : 0 < h) :
    reach h = h := by
  have he := average_gap rh hh hh.le le_rfl 0 fun s _ =>
    ((simple_iff_lost rh).mp hs s).trans ((simple_iff_lost rh).mp hs 0).symm
  rw [sub_self,mul_zero] at he
  simp [reach,le_antisymm he (norm_nonneg _)]

theorem simple_iff_reach (rh : RiemannHypothesis) :
    Simple ↔ ∀ B : ℝ, ∃ h : ℝ, 0 < h ∧ B < reach h := by
  constructor
  · intro hs B
    have hh : 0 < |B|+1 := by positivity
    exact ⟨_,hh,by rw [reach_of_simple rh hs hh]; linarith [le_abs_self B]⟩
  · intro he
    by_contra hs
    obtain ⟨γ,hg⟩ := first_jump rh hs
    obtain ⟨h,hh,hu⟩ := he γ
    rw [reach_first rh hg hh] at hu
    exact hu.not_ge (min_le_right _ _)

theorem limit_of_failure (rh : RiemannHypothesis) (hs : ¬ Simple) :
    Tendsto (fun h => ‖average h 0 - gramFlag 0‖) atTop (𝓝 (1/2)) := by
  obtain ⟨γ,hg⟩ := first_jump rh hs
  have hp := jump_pos hg.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop γ,eventually_gt_atTop (γ/ε)] with h hh hl
  have hpos := hp.trans_le hh
  have he := reach_first rh hg hpos
  rw [reach,min_eq_right hh] at he
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (average_half rh hpos 0))]
  apply lt_of_mul_lt_mul_left _ hpos.le
  linarith [(div_lt_iff₀ hε).mp hl]

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.reach'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reach

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.first_jump'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_jump

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.reach_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reach_iff

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.reach_first'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reach_first

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.reach_of_simple'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reach_of_simple

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.simple_iff_reach'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_reach

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.limit_of_failure'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms limit_of_failure

end RiemannResearch.Analysis.ParetoMultiplicity
