/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergIntegral
import RiemannResearch.Analysis.QuadraticSelbergMain
import RiemannResearch.Analysis.QuadraticSelbergPoles
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import RiemannResearch.RH.WeilExplicitFormula.Statement.SeamClosed
import RiemannResearch.RH.WeilExplicitFormula.WeilEF.XiLogDeriv
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Subtracting the double poles of the weighted second quotient

Once a finite set contains the roots in a fixed closed height interval,
every point of that critical segment has at most a simple pole after
subtraction. The containing finite sets need not be symmetric.
-/

noncomputable section
open Filter Zeta23
open scoped Topology
open LiCriterion (NontrivialZero)

namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- Subtract a finite set of exact quadratic Laurent terms. -/
def deflated (S : Finset NontrivialZero) (s : ℂ) : ℂ :=
  deriv (deriv riemannZeta) s / riemannZeta s * dyadicWeight s -
    ∑ ρ ∈ S, (charge ρ : ℂ) / (s - ρ.val) ^ 2

private theorem analytic_corrections (S : Finset NontrivialZero) {p : ℂ}
    (h : ∀ ρ ∈ S, p ≠ ρ.val) :
    AnalyticAt ℂ (fun z => ∑ ρ ∈ S, (charge ρ : ℂ) / (z - ρ.val) ^ 2) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | @insert ρ S hρ ih =>
    simp only [Finset.sum_insert hρ]
    have hn := h ρ (Finset.mem_insert_self _ _)
    exact (analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow 2)
      (pow_ne_zero 2 (sub_ne_zero.mpr hn))).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The coefficient computed from the real multiplier is exactly the
double-pole coefficient at every nontrivial zero under RH. -/
theorem charge_eq_pole (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    (charge ρ : ℂ) = (zeroMult ρ.val : ℂ) * ((zeroMult ρ.val : ℂ) - 1) * dyadicWeight ρ.val := by
  have he : (1 : ℂ) / 2 + ρ.val.im * Complex.I = ρ.val := by
    apply Complex.ext
    · simp [RH_implies_on_line rh ρ.property]
    · simp
  have hw := weight_critical ρ.val.im
  rw [he] at hw
  rw [charge, hw]
  push_cast
  rfl

theorem deflated_at_zero (rh : RiemannHypothesis) {S : Finset NontrivialZero}
    {ρ : NontrivialZero} (hρ : ρ ∈ S) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ.val ∧
      ∀ᶠ z in 𝓝[≠] ρ.val, (z - ρ.val) * deflated S z = g z := by
  classical
  obtain ⟨b, r, hr, he⟩ := weighted_second_at_zero ρ.property (dyadicWeight_analytic ρ.val)
  let q := fun z : ℂ => ∑ v ∈ S.erase ρ, (charge v : ℂ) / (z - v.val) ^ 2
  have hq : AnalyticAt ℂ q ρ.val := by
    apply analytic_corrections
    intro v hv hv'
    exact (Finset.mem_erase.mp hv).1 (Subtype.ext hv'.symm)
  refine ⟨fun z => b + (z - ρ.val) * (r z - q z),
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul (hr.sub hq)), ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hz hn
  have hd : z - ρ.val ≠ 0 := sub_ne_zero.mpr hn
  rw [deflated, hz, ← charge_eq_pole rh ρ,
    ← Finset.sum_erase_add _ (fun v => (charge v : ℂ) / (z - v.val) ^ 2) hρ]
  change (z - ρ.val) * (_ - (q z + _)) = _
  rw [show ∀ d : ℂ, d + b / (z - ρ.val) + r z - (q z + d) =
    b / (z - ρ.val) + (r z - q z) by intro d; ring]
  rw [mul_add, mul_div_cancel₀ _ hd]

/-- At all points of the given segment, multiplication by the local
coordinate removes the residual singularity for every sufficiently large
finite set of subtracted terms. -/
theorem deflated_local (rh : RiemannHypothesis) (U : ℝ) :
    ∀ᶠ S : Finset NontrivialZero in atTop, ∀ x ∈ Set.Icc (-U) U,
      let p : ℂ := 1 / 2 + (x : ℂ) * Complex.I
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ z in 𝓝[≠] p, (z - p) * deflated S z = g z := by
  classical
  have hf : {ρ : NontrivialZero | ρ.val.im ∈ Set.Icc (-U) U}.Finite := by
    have hi : Function.Injective (fun ρ : NontrivialZero => ρ.val) :=
      fun _ _ h => Subtype.ext h
    apply (Set.Finite.preimage hi.injOn (zetaSeam.finite_window (-U - 1) U)).subset
    intro ρ hρ
    exact ⟨ρ.property, lt_of_lt_of_le (sub_lt_self _ zero_lt_one) hρ.1, hρ.2⟩
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hS
  intro x hx
  let p : ℂ := 1 / 2 + (x : ℂ) * Complex.I
  have hp : p.re = 1 / 2 := by simp [p]
  by_cases hz : riemannZeta p = 0
  · let ρ : NontrivialZero := ⟨p, hz, by rw [hp]; norm_num, by rw [hp]; norm_num⟩
    have hρ : ρ ∈ S := by
      apply hS
      rw [Set.Finite.mem_toFinset]
      change p.im ∈ Set.Icc (-U) U
      simpa [p] using hx
    exact deflated_at_zero rh hρ
  · have hp1 : p ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hp
      norm_num at hp
    have ha := Zeta23.WeilEF.analyticAt_riemannZeta hp1
    have hq := analytic_corrections S (p := p) (fun ρ _ he => hz (he.symm ▸ ρ.property.1))
    have hd : AnalyticAt ℂ (deflated S) p :=
      ((ha.deriv.deriv.div ha hz).mul (dyadicWeight_analytic p)).sub hq
    exact ⟨fun z => (z - p) * deflated S z,
      (analyticAt_id.sub analyticAt_const).mul hd, Eventually.of_forall fun _ => rfl⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.deflated_local' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deflated_local

end RiemannResearch.Analysis.QuadraticSelbergWindow
