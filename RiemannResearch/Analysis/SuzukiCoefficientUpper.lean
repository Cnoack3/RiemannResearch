/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SuzukiCanonicalRay
import RiemannResearch.Analysis.SuzukiTerminalRay
import RiemannResearch.Analysis.SuzukiCommonProduct
import RiemannResearch.Analysis.SuzukiInitialValues
import RiemannResearch.Analysis.SuzukiProbeDensity
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-!
# The independent weighted coefficient upper estimate

Source: Suzuki, https://arxiv.org/html/2612.17242v1, Theorem 4.4 and
section 7.2, for the canonical boundary data and the distinction between
reciprocal-tail estimates and upper bounds for the actual coefficient.

This module proves a conditional reduction. The analytic canonical
provider and the independent weighted upper estimate remain visible
inputs. It proves neither their existence from RH nor simplicity from RH.
The finite floor is the already established terminal_collision_floor.
-/

set_option autoImplicit false
noncomputable section
namespace RiemannResearch.Analysis.SuzukiTailMass

open Real Filter MeasureTheory Set Zeta23 ActualZeroOrdinate
open scoped Topology

def weightedCoefficientMass (γ : ℝ → ℝ) (X : ℝ) : ℝ :=
  ∫ t in Set.Ioc 0 X, γ t * exp (-probeModel (4 * π) t - t)

def collisionConstant (b : ℝ) (ρ : ℂ) : ℝ :=
  exp (-(4 * (max 0 (xiBudget b + log (ρ.im ^ 2)) + 1))) / 20

theorem collisionConstant_pos (b : ℝ) (ρ : ℂ) : 0 < collisionConstant b ρ := by
  unfold collisionConstant
  positivity

theorem family_collision_floor
    {K X b H : ℝ} {N : ℕ} {ρ : ℂ} {γ : ℝ → ℝ}
    (hn : 0 < N) (hb : 0 < b) (hK : 8 * π ≤ K) (hx : K + N ≤ X)
    (hρ : ρ ∈ cutoff H) (hm : 2 ≤ zeroMult ρ)
    (hfamily : CanonicalRayFamily b γ) :
    collisionConstant b ρ * (log (K + N) - log K) ≤
      weightedCoefficientMass γ X := by
  have tests :
      ∀ i : ℕ, i < N →
        ∃ c d : ℝ → ℝ,
          TerminalRay (K + i) (commonProduct (exp (K + i))) c d γ ∧
          c 0 = normalizedXi b (exp (K + i) + 1 / 2) ∧
          d 0 = deriv (normalizedXi b) (exp (K + i) + 1 / 2) := by
    intro i _
    apply hfamily
    exact hK.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))
  simpa only [collisionConstant, weightedCoefficientMass] using
    (terminal_collision_floor hn hb hK hx hρ hm tests)

/-- A finite strict upper bound excludes this particular repeated zero. -/
theorem simple_of_weighted_lt
    {K X b H : ℝ} {N : ℕ} {ρ : ℂ} {γ : ℝ → ℝ}
    (hn : 0 < N) (hb : 0 < b) (hK : 8 * π ≤ K) (hx : K + N ≤ X)
    (hρ : ρ ∈ cutoff H) (hfamily : CanonicalRayFamily b γ)
    (hupper : weightedCoefficientMass γ X <
      collisionConstant b ρ * (log (K + N) - log K)) :
    zeroMult ρ = 1 := by
  have hpos : 0 < zeroMult ρ := multiplicity_pos hρ
  have hnot : ¬ 2 ≤ zeroMult ρ := by
    intro hm
    exact (not_lt_of_ge (family_collision_floor hn hb hK hx hρ hm hfamily)) hupper
  exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hnot)) hpos

/-- A weaker finite-existence condition than a sublogarithmic asymptotic.
A vanishing liminf along unbounded probe counts is also sufficient. -/
def ArbitrarilySmallWeightedMass (γ : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, 0 < N ∧
      weightedCoefficientMass γ (K + N) <
        ε * (log (K + N) - log K)

/-- Conditional simplicity of positive-height actual zeros. -/
theorem simple_of_arbitrarilySmallWeightedMass
    {b K : ℝ} {γ : ℝ → ℝ} (hb : 0 < b) (hK : 8 * π ≤ K)
    (hfamily : CanonicalRayFamily b γ)
    (hupper : ArbitrarilySmallWeightedMass γ K) :
    ∀ (H : ℝ) (ρ : ℂ), ρ ∈ cutoff H → zeroMult ρ = 1 := by
  intro H ρ hρ
  obtain ⟨N, hn, hN⟩ := hupper (collisionConstant b ρ) (collisionConstant_pos b ρ)
  exact simple_of_weighted_lt hn hb hK le_rfl hρ hfamily hN

/-- Assemble the canonical bridge and the independent upper estimate.
This still assumes the external analytic data explicitly. -/
theorem ExternalSuzukiData.simple_of_weighted_upper
    {b K : ℝ} {xi γ : ℝ → ℝ} {C D : ℝ → ℂ → ℂ} {p : ℂ → ℂ}
    (h : ExternalSuzukiData b xi γ C D p) (hK : 8 * π ≤ K)
    (hupper : ArbitrarilySmallWeightedMass γ K) :
    ∀ (H : ℝ) (ρ : ℂ), ρ ∈ cutoff H → zeroMult ρ = 1 :=
  simple_of_arbitrarilySmallWeightedMass h.normalizer_pos hK h.rayFamily hupper

#print axioms family_collision_floor
#print axioms simple_of_weighted_lt
#print axioms simple_of_arbitrarilySmallWeightedMass
#print axioms ExternalSuzukiData.simple_of_weighted_upper

end RiemannResearch.Analysis.SuzukiTailMass
