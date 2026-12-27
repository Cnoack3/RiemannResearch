/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoMultiplicityRank
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.Analysis.ParetoMultiplicityJumps
import RiemannResearch.Analysis.ParetoFlagMidpoint
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.ProjectionMidpoint
import RiemannResearch.Analysis.ActualZeroOrdinate

/-!
# Forced contact at an actual multiple ordinate

A left limit provides a second closed ball constraint at the same
operator. Together the two constraints fix the operator on the whole
increment of the flag, even without a symmetry assumption.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 RiemannResearch.RH.Pareto ParetoFlag ProjectionMidpoint SelbergSharp
open QuadraticSelbergWindow

local notation "H" => ThresholdHilbert

/-- The left flag loses exactly the excess multiplicity. -/
theorem left_flag (rh : RiemannHypothesis) {ρ : ℂ} (hρ : IsNontrivialZero ρ)
    (hp : 0 < ρ.im) (hm : zeroMult ρ ≠ 1) :
    ∃ k : ℕ, k < lost ρ.im ∧ k + (zeroMult ρ - 1) = lost ρ.im ∧
      ∀ᶠ s in 𝓝[<] ρ.im, gramFlag s = flag (k+1) := by
  have he := lost_jump_exact rh hρ hp
  obtain ⟨s,hs,hl⟩ := (he.and (jump_lost rh ⟨ρ,hρ,hp,rfl,hm⟩)).exists
  refine ⟨lost s,hl,hs.symm,?_⟩
  filter_upwards [he] with u hu
  rw [gramFlag, Nat.add_right_cancel (hu.symm.trans hs)]

variable {F : ℝ → H →L[ℝ] H}

/-- Simultaneous equality in the two half bounds and rigidity on every
direction added at the jump. Continuity is only required at this height. -/
theorem forced_contact (rh : RiemannHypothesis) {ρ : ℂ} (hρ : IsNontrivialZero ρ)
    (hp : 0 < ρ.im) (hm : zeroMult ρ ≠ 1) (hc : ContinuousAt F ρ.im)
    (hf : ∀ s, ‖F s - gramFlag s‖ ≤ 1/2) :
    ∃ k : ℕ, k < lost ρ.im ∧ k + (zeroMult ρ - 1) = lost ρ.im ∧
      ‖F ρ.im - flag (k+1)‖ = 1/2 ∧ ‖F ρ.im - gramFlag ρ.im‖ = 1/2 ∧
      1/4 ≤ ‖F ρ.im - (F ρ.im).comp (F ρ.im)‖ ∧
      ∀ x : H, F ρ.im ((gramFlag ρ.im - flag (k+1)) x) =
        (1/2 : ℝ) • (gramFlag ρ.im - flag (k+1)) x := by
  obtain ⟨k,hk,he,hl⟩ := left_flag rh hρ hp hm
  have ha : ‖F ρ.im - flag (k+1)‖ ≤ 1/2 := by
    have h : ContinuousAt (fun s => ‖F s - flag (k+1)‖) ρ.im :=
      (hc.sub continuousAt_const).norm
    apply le_of_tendsto (h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ρ.im)))
    filter_upwards [hl] with s hs
    rw [← hs]
    exact hf s
  have hb := hf ρ.im
  have hkn : k+1 < lost ρ.im + 1 := Nat.add_lt_add_right hk 1
  have ht := norm_sub_le_norm_sub_add_norm_sub (flag (k+1)) (F ρ.im) (gramFlag ρ.im)
  have hd : ‖flag (k+1) - gramFlag ρ.im‖ = 1 := flag_norm_sub hkn.ne
  rw [hd, norm_sub_rev (flag (k+1))] at ht
  exact ⟨k,hk,he,by linarith only [ha,hb,ht],by linarith only [ha,hb,ht],
    flag_defect hkn ha hb,half_on_band hkn.le ha hb⟩

theorem contact (rh : RiemannHypothesis) {t : ℝ} (ht : Jump t)
    (hc : ContinuousAt F t) (hf : ∀ s, ‖F s - gramFlag s‖ ≤ 1/2) :
    ‖F t - gramFlag t‖ = 1/2 ∧ 1/4 ≤ ‖F t - (F t).comp (F t)‖ := by
  obtain ⟨ρ,hρ,hp,rfl,hm⟩ := ht
  obtain ⟨_,_,_,_,he,hd,_⟩ := forced_contact rh hρ hp hm hc hf
  exact ⟨he,hd⟩

/-- For a closed-half approximation it suffices to beat the defect
threshold, with no uniform margin required. -/
theorem simple_iff_small_defect (rh : RiemannHypothesis) :
    Simple ↔ ∃ G : ℝ → H →L[ℝ] H, Continuous G ∧
      (∀ t, ‖G t - gramFlag t‖ ≤ 1/2) ∧ ∀ t, ‖G t - (G t).comp (G t)‖ < 1/4 := by
  constructor
  · intro hs
    have he : (flag 1).comp (flag 1) = flag 1 := by
      ext x : 1
      exact flag_apply 1 x
    refine ⟨fun _ => flag 1,continuous_const,fun t => ?_,fun _ => ?_⟩
    · simp [gramFlag,(simple_iff_lost rh).mp hs t]
    · simp [he]
  · rintro ⟨G,hc,hf,hd⟩
    by_contra hs
    obtain ⟨t,ht⟩ := exists_jump rh hs
    exact (hd t).not_ge (contact rh ht hc.continuousAt hf).2

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.left_flag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms left_flag

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.forced_contact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forced_contact

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.contact'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contact

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.simple_iff_small_defect'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_small_defect

end RiemannResearch.Analysis.ParetoMultiplicity
