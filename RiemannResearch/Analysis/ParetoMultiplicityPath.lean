/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Continuous interpolation of data at the nontrivial zeros

Use disjoint tents, with radii depending only on the local zero set.
There is no uniform lower bound on gaps in the argument. The interpolant
is a locally finite sum even when the prescribed values are unbounded.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 Metric

private def box (c : ℂ) : Finset ℂ :=
  (zetaSeam.finite_window (c.im - 4) (c.im + 4)).toFinset

private theorem mem_box {ρ c : ℂ} (hρ : IsNontrivialZero ρ) (hd : dist ρ c < 4) :
    ρ ∈ box c := by
  have hi := Complex.abs_im_le_norm (ρ - c)
  rw [Complex.sub_im] at hi
  rw [dist_eq_norm] at hd
  obtain ⟨ha, hb⟩ := abs_lt.mp (hi.trans_lt hd)
  rw [box, Set.Finite.mem_toFinset]
  exact ⟨hρ, by change c.im - 4 < ρ.im ∧ ρ.im ≤ c.im + 4; constructor <;> linarith⟩

private theorem finite_sep (c : ℂ) (s : Finset ℂ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ρ ∈ s, ρ ≠ c → 3*r ≤ dist ρ c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,hr,hu,hs⟩ := ih
    by_cases h : a = c
    · subst a
      exact ⟨r, hr, hu, fun ρ hρ hn => hs ρ ((Finset.mem_insert.mp hρ).resolve_left hn) hn⟩
    refine ⟨min r (dist a c / 3), lt_min hr (by linarith [dist_pos.mpr h]),
      (min_le_left _ _).trans hu, ?_⟩
    intro ρ hρ hn
    rcases Finset.mem_insert.mp hρ with rfl | hin
    · linarith [min_le_right r (dist ρ c / 3)]
    · linarith [hs ρ hin hn, min_le_left r (dist a c / 3)]

/-- A positive local scale at every center. -/
def radius (ρ : ℂ) : ℝ := (finite_sep ρ (box ρ)).choose

theorem radius_bounds (ρ : ℂ) : 0 < radius ρ ∧ radius ρ ≤ 1 :=
  ⟨(finite_sep ρ (box ρ)).choose_spec.1, (finite_sep ρ (box ρ)).choose_spec.2.1⟩

private theorem sep {ρ σ : ℂ} (hσ : IsNontrivialZero σ) (hne : σ ≠ ρ) :
    3 * radius ρ ≤ dist σ ρ := by
  by_cases hd : dist σ ρ < 4
  · exact (finite_sep ρ (box ρ)).choose_spec.2.2 σ (mem_box hσ hd) hne
  · linarith [(radius_bounds ρ).2]

def tent (ρ z : ℂ) : ℝ := max 0 (1 - dist z ρ / radius ρ)

theorem continuous_tent (ρ : ℂ) : Continuous (tent ρ) :=
  continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const _))

theorem tent_self (ρ : ℂ) : tent ρ ρ = 1 := by simp [tent]

theorem tent_bounds (ρ z : ℂ) : 0 ≤ tent ρ z ∧ tent ρ z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one
    (sub_le_self _ (div_nonneg dist_nonneg (radius_bounds ρ).1.le))⟩

private theorem tent_close {ρ z : ℂ} (ht : 0 < tent ρ z) : dist z ρ < radius ρ :=
  (div_lt_one (radius_bounds ρ).1).mp (sub_pos.mp ((lt_max_iff.mp ht).resolve_left
    (lt_irrefl _)))

theorem tent_unique {ρ σ z : ℂ} (hρ : IsNontrivialZero ρ) (hσ : IsNontrivialZero σ)
    (ht : 0 < tent ρ z) (hu : 0 < tent σ z) : ρ = σ := by
  by_contra hn
  have hd := dist_triangle ρ z σ
  rw [dist_comm ρ z] at hd
  have hs := sep hσ (Ne.symm hn)
  rw [dist_comm σ ρ] at hs
  linarith [sep hρ hn, tent_close ht, tent_close hu, show 0 ≤ dist ρ σ from dist_nonneg]

open Classical in
/-- A path through the prescribed data, with value zero outside the tents. -/
def pulse {E : Type*} [NormedAddCommGroup E] (f : ℂ → ℝ → E) (z : ℂ) : E :=
  ∑' ρ : ℂ, if IsNontrivialZero ρ then f ρ (tent ρ z) else 0

variable {E : Type*} [NormedAddCommGroup E] {f : ℂ → ℝ → E}

theorem pulse_at (h0 : ∀ ρ, f ρ 0 = 0) {ρ z : ℂ}
    (hρ : IsNontrivialZero ρ) (ht : 0 < tent ρ z) :
    pulse f z = f ρ (tent ρ z) := by
  classical
  unfold pulse
  rw [tsum_eq_single ρ, if_pos hρ]
  intro σ hn
  split
  next hσ =>
    have hu : tent σ z ≤ 0 := le_of_not_gt fun h => hn (tent_unique hσ hρ h ht)
    rw [le_antisymm hu (tent_bounds σ z).1, h0]
  next => rfl

theorem pulse_outside (h0 : ∀ ρ, f ρ 0 = 0) {z : ℂ}
    (h : ¬ ∃ ρ, IsNontrivialZero ρ ∧ 0 < tent ρ z) : pulse f z = 0 := by
  classical
  unfold pulse
  refine (tsum_congr (g := fun _ : ℂ => (0 : E)) ?_).trans tsum_zero
  intro ρ
  split
  next hρ =>
    have hu : tent ρ z ≤ 0 := le_of_not_gt fun ht => h ⟨ρ,hρ,ht⟩
    rw [le_antisymm hu (tent_bounds ρ z).1, h0]
  next => rfl

theorem continuous_pulse (h0 : ∀ ρ, f ρ 0 = 0) (hc : ∀ ρ, Continuous (f ρ)) :
    Continuous (pulse f) := by
  classical
  rw [continuous_iff_continuousAt]
  intro c
  let g (ρ z : ℂ) := if IsNontrivialZero ρ then f ρ (tent ρ z) else 0
  have hh : Continuous (fun z => ∑ ρ ∈ box c, g ρ z) := by
    apply continuous_finsetSum
    intro ρ _
    by_cases hρ : IsNontrivialZero ρ
    · simpa only [g, if_pos hρ, Function.comp_def] using (hc ρ).comp (continuous_tent ρ)
    · simp only [g, if_neg hρ]
      exact continuous_const
  apply hh.continuousAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds c zero_lt_one] with z hz
  apply tsum_eq_sum
  intro ρ hn
  split
  next hρ =>
    have hu : tent ρ z ≤ 0 := by
      apply le_of_not_gt
      intro ht
      apply hn
      apply mem_box hρ
      have hd := dist_triangle ρ z c
      rw [dist_comm ρ z] at hd
      linarith [mem_ball.mp hz, tent_close ht, (radius_bounds ρ).2]
    rw [le_antisymm hu (tent_bounds ρ z).1, h0]
  next => rfl

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.radius'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radius

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.radius_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radius_bounds

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.tent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tent

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.continuous_tent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_tent

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.tent_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tent_self

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.tent_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tent_bounds

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.tent_unique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tent_unique

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.pulse'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pulse

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.pulse_at'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pulse_at

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.pulse_outside'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pulse_outside

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.continuous_pulse'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_pulse

end RiemannResearch.Analysis.ParetoMultiplicity
