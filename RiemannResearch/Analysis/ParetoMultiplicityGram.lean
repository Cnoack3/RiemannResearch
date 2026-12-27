/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.RH.ParetoGramEstimates
import RiemannResearch.RH.ParetoGramTransport
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergVanishing
import RiemannResearch.Analysis.QuadraticSelbergFourierControl
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.QuadraticSelbergRadial
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# From Pareto Gram nullity to the Mellin charges

Each diagonal of the orthogonal projector onto the kernel of the
occurrence Gram matrix gives the exact radial charge of its root.
Its contribution to the sine response includes the reflected phase.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 ActualZeroOrdinate SelbergSharp QuadraticSelbergWindow
open RiemannResearch.RH.Pareto.GramTransport
open LiCriterion (NontrivialZero)

/-- The number of lost directions at a positive-height cutoff. -/
def lost (T : ℝ) : ℕ := Module.finrank ℂ (LinearMap.ker (gram T).mulVecLin)

theorem lost_identity (rh : RiemannHypothesis) (T : ℝ) :
    (lost T : ℝ) = (Ncount 0 T : ℝ) - Fintype.card (Roots T) :=
  (gram_nullity_eq_trace rh T).trans (trace_eq T)

theorem lost_zero_iff (rh : RiemannHypothesis) (T : ℝ) :
    lost T = 0 ↔ ∀ ρ ∈ cutoff T, zeroMult ρ = 1 := by
  rw [← unique_iff rh T, unique_iff_trace rh T, ← gram_nullity_eq_trace rh T]
  change lost T = 0 ↔ (lost T : ℝ) < 1
  rw [← Nat.lt_one_iff]
  norm_cast

theorem lost_base (rh : RiemannHypothesis) : lost 0 = 0 := by
  apply (lost_zero_iff rh 0).mpr
  intro ρ h
  obtain ⟨_,hp,hb⟩ := mem_cutoff.mp h
  exact (hp.not_ge hb).elim

theorem simple_iff_lost (rh : RiemannHypothesis) :
    Simple ↔ ∀ T : ℝ, lost T = 0 := by
  rw [simple_iff_localized rh, localized_iff_simple rh]
  constructor
  · exact fun h T => (lost_zero_iff rh T).mpr fun ρ hρ => h ρ (mem_cutoff.mp hρ).1
  · intro h
    apply (cofinal_trace_iff_simple rh).mp
    apply Frequently.of_forall
    intro T
    exact (unique_iff_trace rh T).mp ((unique_iff rh T).mpr ((lost_zero_iff rh T).mp (h T)))

theorem anchor :
    ∃ ρ : ℂ, IsNontrivialZero ρ ∧ 0 < ρ.im ∧ zeroMult ρ = 1 := by
  obtain ⟨ρ, he, _, _, _, hm⟩ := XiFirstOrdinateCertificate.unique_first_ordinate
  have hz : ρ ∈ cutoff 15 := by rw [he]; simp
  exact ⟨ρ, (mem_cutoff.mp hz).1, (mem_cutoff.mp hz).2.1, hm⟩

variable {T : ℝ}

/-- A diagonal entry determines the full charge, including its multiplicity. -/
theorem charge_diag (i : Copies T) :
    charge ⟨i.1.1, (mem_cutoff.mp i.1.property).1⟩ =
      (zeroMult i.1.1 : ℝ)^2 * diag i * multiplier i.1.1.im := by
  have hm : (zeroMult i.1.1 : ℝ) ≠ 0 := by
    exact_mod_cast (multiplicity_pos i.1.property).ne'
  change (zeroMult i.1.1 : ℝ) * ((zeroMult i.1.1 : ℝ) - 1) * multiplier i.1.1.im = _
  rw [diag_eq]
  field_simp

/-- Quantitative Mellin and Fourier control of every Gram diagonal. -/
theorem diagonal_two (rh : RiemannHypothesis) (i : Copies T) :
    let z : NontrivialZero := ⟨i.1.1, (mem_cutoff.mp i.1.property).1⟩
    let q := (zeroMult i.1.1 : ℝ)^2 * diag i * multiplier i.1.1.im
    Tendsto (fun a : ℝ => (multiplier z.val.im : ℂ) * radial z.val a)
        (𝓝[>] 0) (𝓝 (q : ℂ)) ∧
      47 / 48 * Real.log 2 * (q / 2) ^ 2 ≤
        sineLimit 2 * aliasWeight (angle z) (angle z) := by
  intro z q
  have hq : q = charge z := (charge_diag i).symm
  rw [hq]
  exact radial_two rh z

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_identity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_identity

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_zero_iff

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.lost_base'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lost_base

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.simple_iff_lost'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_iff_lost

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.anchor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchor

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.charge_diag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms charge_diag

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.diagonal_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diagonal_two

end RiemannResearch.Analysis.ParetoMultiplicity
