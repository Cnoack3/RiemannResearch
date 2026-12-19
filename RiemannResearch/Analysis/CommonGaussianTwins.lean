/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.CommonGaussianGram
import RiemannResearch.Analysis.CommonPrimeWindow
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.TwinBlockCut
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Gaussian recovery at the aligned shift-two scale

Source: user-provided Gaussian ordinate proposal, 2026-12-18.
The analytic input is deliberately explicit. The proof requires no
simplicity and makes no assertion that the prime reading is large.
-/
noncomputable section
open Filter Finset
namespace RiemannResearch.Analysis.OneOrdinate.Common.Gaussian
open Real

def width (x : ℝ) := (2/3 : ℝ)*x*√(log x)
def center (x : ℝ) := (2/3 : ℝ)*x*log x
def cutoffHeight (x : ℝ) := 2*center x

/-- The estimate at spacing six. A formal analytic proof is still needed. -/
def AlignedAccuracy : Prop :=
  ∀ᶠ x : ℝ in atTop, Accurate (width x) (center x) (cutoffHeight x) (sites x)

def primeReading (x : ℝ) :=
  reading (width x) (center x) (cutoffHeight x) (lower x) (upper x)

theorem prime_tests (h : AlignedAccuracy) :
    ∀ᶠ x : ℝ in atTop, ∀ b : ℕ,
      (excludes (width x) (center x) (cutoffHeight x) (sites x) (lower x) (upper x) b ↔
        b < (pairStarts (primeRows x)).card) ∧
      ((b:ℝ) + 1/2 < primeReading x ↔ b < (pairStarts (primeRows x)).card) := by
  unfold AlignedAccuracy at h
  filter_upwards [h] with x hx
  intro b
  rw [← aligned_card]
  exact ⟨all_budgets hx (filter_subset _ _) (filter_subset _ _) b,
    threshold hx (filter_subset _ _) (filter_subset _ _) b⟩

theorem unbounded_iff (h : AlignedAccuracy) :
    (∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime) ↔
      ∃ᶠ x : ℝ in atTop, 1/2 < primeReading x := by
  have he : ∀ᶠ x : ℝ in atTop,
      1/2 < primeReading x ↔ 0 < (pairStarts (primeRows x)).card := by
    filter_upwards [prime_tests h] with x hx
    simpa using (hx 0).2
  constructor
  · intro hh
    exact ((frequently_internal hh).and_eventually he).mono (fun _ hx => hx.2.mpr hx.1)
  · intro hh N
    obtain ⟨x,⟨hx,hi⟩,hl⟩ :=
      ((hh.and_eventually he).and_eventually (eventually_ge_atTop (N:ℝ))).exists
    obtain ⟨p,hp⟩ := card_pos.mp (hi.mp hx)
    obtain ⟨ha,_,hb⟩ := mem_filter.mp hp
    exact ⟨p,lt_of_le_of_lt (Nat.le_floor hl) (mem_Ioc.mp (mem_filter.mp ha).1).1,
      (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩

#print axioms unbounded_iff

end RiemannResearch.Analysis.OneOrdinate.Common.Gaussian
