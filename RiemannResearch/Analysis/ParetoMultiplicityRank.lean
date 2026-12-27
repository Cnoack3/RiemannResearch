/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ProjectionRank
import RiemannResearch.Analysis.ParetoFlag
import RiemannResearch.Analysis.ParetoMultiplicityGram
import RiemannResearch.Analysis.QuadraticSelbergDichotomy
import RiemannResearch.Analysis.QuadraticSelbergEdge
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergVanishing
import RiemannResearch.Analysis.QuadraticSelbergFourierControl
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.RH.ThresholdHilbertSpace
import RiemannResearch.RH.WeilExplicitFormula.Statement
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Constant rank at the actual zeta zeros

A connected family whose *range dimension* records analytic multiplicity
would prove simplicity. There is also an equivalent approximation test
for the flag recording the Pareto Gram kernel dimension at each height.
No rate is needed, but the error must be strictly below one half.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ParetoMultiplicity

open Zeta23 SelbergSharp QuadraticSelbergWindow
open RiemannResearch.RH.Pareto ParetoFlag

/-- No bound on the ambient dimension or regularity of the marking map
is needed. The reference zero is supplied by the first-ordinate certificate. -/
theorem simple_of_family (rh : RiemannHypothesis)
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [PreconnectedSpace X] (mark : ℂ → X) (P : X → E →L[ℝ] E)
    (hc : Continuous P) (hp : ∀ x v, P x (P x v) = P x v)
    (hm : ∀ ρ, IsNontrivialZero ρ → Module.finrank ℝ (P (mark ρ)).range = zeroMult ρ) :
    Simple := by
  obtain ⟨ρ₀, h₀, _, hm₀⟩ := anchor
  rw [simple_iff_localized rh, localized_iff_simple rh]
  intro ρ hρ
  rw [← hm ρ hρ, ProjectionRank.constant_finrank P hc hp (mark ρ) (mark ρ₀), hm ρ₀ h₀, hm₀]

/-- Operator-norm continuity on the entire ordinate line, with ranks
specified only at nontrivial zeros. -/
def RealizesOrders : Prop :=
  ∃ P : ℝ → ThresholdHilbert →L[ℝ] ThresholdHilbert,
    Continuous P ∧ (∀ t v, P t (P t v) = P t v) ∧
    (∀ t v w, inner ℝ (P t v) w = inner ℝ v (P t w)) ∧
    ∀ ρ, IsNontrivialZero ρ → Module.finrank ℝ (P ρ.im).range = zeroMult ρ

theorem family_iff_simple (rh : RiemannHypothesis) : RealizesOrders ↔ Simple := by
  constructor
  · rintro ⟨P,hc,hp,_,hm⟩
    exact simple_of_family rh Complex.im P hc hp hm
  · intro hs
    rw [simple_iff_localized rh, localized_iff_simple rh] at hs
    exact ⟨fun _ => flag 1, continuous_const, fun _ => flag_apply 1,
      fun _ => flag_symmetric 1, fun ρ hρ => (flag_rank 1).trans (hs ρ hρ).symm⟩

/-- Each lost occurrence adds one dimension to the reference line. -/
def gramFlag (T : ℝ) : ThresholdHilbert →L[ℝ] ThresholdHilbert := flag (lost T + 1)

theorem gramFlag_rank (T : ℝ) : Module.finrank ℝ (gramFlag T).range = lost T + 1 :=
  flag_rank _

/-- The approximation is allowed to have nonclosed range and need not
be a projection. -/
def Approximation : Prop :=
  ∃ F : ℝ → ThresholdHilbert →L[ℝ] ThresholdHilbert, Continuous F ∧
    ∀ T, ‖F T - gramFlag T‖ < 1/2

theorem approximation_iff (rh : RiemannHypothesis) : Approximation ↔ Simple := by
  rw [simple_iff_lost rh]
  constructor
  · rintro ⟨F,hc,h⟩
    have hl : IsLocallyConstant lost := by
      intro s
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      have hn : Continuous (fun y => ‖F y - gramFlag x‖) := (hc.sub continuous_const).norm
      filter_upwards [hn.continuousAt.eventually (gt_mem_nhds (h x))] with y hy
      change ‖F y - gramFlag x‖ < 1 / 2 at hy
      change lost y ∈ s
      have hd : ‖gramFlag y - gramFlag x‖ < 1 := by
        apply (norm_sub_le_norm_sub_add_norm_sub _ (F y) _).trans_lt
        rw [norm_sub_rev (gramFlag y)]
        linarith only [hy, h y]
      have hr := ProjectionRank.finrank_eq_of_norm_sub_lt_one
        (gramFlag y) (gramFlag x) (flag_apply _) (flag_apply _) hd
      rw [gramFlag_rank, gramFlag_rank] at hr
      rw [Nat.add_right_cancel hr]
      exact hx
    exact fun T => (hl.apply_eq_of_preconnectedSpace T 0).trans (lost_base rh)
  · intro h
    exact ⟨fun _ => flag 1, continuous_const, fun T => by simp [gramFlag,h T]⟩


/-- The closed radius 1/2 is always attainable for every height, by
one constant operator, regardless of the loss of rank. -/
theorem closed_half :
    ∃ F : ℝ → ThresholdHilbert →L[ℝ] ThresholdHilbert, Continuous F ∧
      ∀ T, ‖F T - gramFlag T‖ ≤ 1/2 := by
  let I : ThresholdHilbert →L[ℝ] ThresholdHilbert := ContinuousLinearMap.id ℝ _
  refine ⟨fun _ => (1/2 : ℝ) • I, continuous_const, fun T => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let n := lost T + 1
  change ‖(1/2 : ℝ) • x - flag n x‖ ≤ 1/2 * ‖x‖
  have hinner : inner ℝ (flag n x) (flag n x) = inner ℝ x (flag n x) := by
    rw [flag_symmetric, flag_apply]
  have he : ‖(1/2 : ℝ) • x - flag n x‖ ^ 2 = (1/2 * ‖x‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hinner, real_inner_comm (flag n x) x]
    ring
  exact le_of_sq_le_sq (le_of_eq he) (by positivity)

theorem gramFlag_continuous_iff (rh : RiemannHypothesis) :
    Continuous gramFlag ↔ Simple := by
  constructor
  · intro hc
    exact (approximation_iff rh).mp ⟨gramFlag,hc,fun T => by simp⟩
  · intro h
    have he : gramFlag = fun _ => flag 1 := by
      funext T
      simp [gramFlag, (simple_iff_lost rh).mp h T]
    rw [he]
    exact continuous_const

theorem family_iff_fourier (rh : RiemannHypothesis) :
    RealizesOrders ↔ ∀ φ, coefficient φ = 0 := by
  rw [family_iff_simple rh, simple_iff_two_nonpositive rh, two_iff_all_coefficients rh]

theorem family_iff_germ (rh : RiemannHypothesis) :
    RealizesOrders ↔ RightGerm sineDirichlet totalCharge := by
  rw [family_iff_simple rh, simple_iff_two_nonpositive rh, two_iff_germ rh]

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.simple_of_family'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_of_family

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.RealizesOrders'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RealizesOrders

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.family_iff_simple'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms family_iff_simple

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.gramFlag'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gramFlag

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.gramFlag_rank'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gramFlag_rank

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.Approximation'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Approximation

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.approximation_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms approximation_iff

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.gramFlag_continuous_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gramFlag_continuous_iff

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.family_iff_fourier'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms family_iff_fourier

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.family_iff_germ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms family_iff_germ

/-- info: 'RiemannResearch.Analysis.ParetoMultiplicity.closed_half'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closed_half

end RiemannResearch.Analysis.ParetoMultiplicity
