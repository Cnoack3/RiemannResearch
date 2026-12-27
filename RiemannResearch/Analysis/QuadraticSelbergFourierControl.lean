/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergEnergyGap
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.QuadraticSelbergParseval
import RiemannResearch.Analysis.QuadraticSelbergRigidity
import RiemannResearch.Analysis.QuadraticSelbergPrimeDecay
import RiemannResearch.Analysis.QuadraticSelbergSummability
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.QuadraticSelbergRadial
import RiemannResearch.Analysis.SelbergSharp
import RiemannResearch.Analysis.LiCriterionImport.Lc.LiCriterion.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Quantitative Mellin and Fourier rigidity from one prime

The Fourier coefficient in a single direction has a normalization
depending on reflection of its dyadic phase. Keeping that factor gives
a lower bound for the response at two, with every alias retained.
The opposite inequality takes a uniform bound on the coefficients.
-/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

open SelbergSharp
open LiCriterion (NontrivialZero)

private theorem harmonic_square (b : ℕ → ℝ) (φ : ℝ) (M : ℕ) :
    harmonic b φ M ^ 2 ≤ squareMean b M *
      harmonic (fun j => Real.cos (j * φ)) φ M := by
  unfold harmonic squareMean
  rw [div_pow, div_mul_div_comm, ← pow_two]
  simp only [← pow_two]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (M + 1)) b
      (fun j => Real.cos (j * φ))) (sq_nonneg _)

private theorem self_harmonic (φ : ℝ) :
    Tendsto (harmonic (fun j => Real.cos (j * φ)) φ) atTop (𝓝 (aliasWeight φ φ)) := by
  have ht := harmonic_limit (fun _ : Unit => (1 : ℝ)) (fun _ => φ)
    (hasSum_fintype _).summable (fun j => Real.cos (j * φ)) (by simp) φ
  simpa using ht

theorem fourier_coefficient_sq_le (rh : RiemannHypothesis) (φ : ℝ) :
    coefficient φ ^ 2 ≤ energy * aliasWeight φ φ :=
  le_of_tendsto_of_tendsto ((coefficient_limit rh φ).pow 2)
    ((energy_limit rh).mul (self_harmonic φ))
    (Eventually.of_forall (harmonic_square residual φ))

/-- The reflected phase is counted with its exact limiting norm. -/
theorem coefficient_two (rh : RiemannHypothesis) (φ : ℝ) :
    47 / 48 * Real.log 2 * coefficient φ ^ 2 ≤ sineLimit 2 * aliasWeight φ φ := by
  obtain ⟨_, _, _, _, hl, _⟩ := two_gap rh
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (mul_le_mul_of_nonneg_left (fourier_coefficient_sq_le rh φ) (by positivity :
    0 ≤ 47 / 48 * Real.log 2)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hl (alias_nonneg _ _))

/-- Control of all coefficients bounds the response without an
assumption on the number of nonzero modes. -/
theorem two_of_coefficients (rh : RiemannHypothesis) {C : ℝ} (hc : ∀ φ, coefficient φ ≤ C) :
    sineLimit 2 ≤ Real.log 2 * (totalCharge * C) := by
  obtain ⟨_, _, _, _, _, hu⟩ := two_gap rh
  have h := (square_mass_summable charge angle summable_charge).tsum_le_tsum
    (fun ρ => mul_le_mul_of_nonneg_left (hc (angle ρ)) (charge_nonneg ρ))
    (summable_charge.mul_right C)
  rw [tsum_mul_right] at h
  exact hu.trans (mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num)))

/-- The same bound holds for the radial principal part of zeta''/zeta,
with the smoothing multiplier retained. -/
theorem radial_two (rh : RiemannHypothesis) (ρ : NontrivialZero) :
    Tendsto (fun a : ℝ => (multiplier ρ.val.im : ℂ) * radial ρ.val a)
        (𝓝[>] 0) (𝓝 (charge ρ : ℂ)) ∧
    47 / 48 * Real.log 2 * (charge ρ / 2) ^ 2 ≤
      sineLimit 2 * aliasWeight (angle ρ) (angle ρ) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨weighted_radial_limit ρ, le_trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (charge_nonneg ρ) (by norm_num))
        (coefficient_lower ρ) 2)
      (by positivity)) (coefficient_two rh _)⟩

/-- A sign at a single prime is equivalent to the vanishing of every
Fourier coefficient, including all reflected and coincident phases. -/
theorem two_iff_all_coefficients (rh : RiemannHypothesis) :
    sineLimit 2 ≤ 0 ↔ ∀ φ : ℝ, coefficient φ = 0 := by
  constructor
  · intro hs φ
    have hz := (coefficient_two rh φ).trans
      (mul_nonpos_of_nonpos_of_nonneg hs (alias_nonneg φ φ))
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_contra h
    exact hz.not_gt (mul_pos (by positivity) (sq_pos_of_ne_zero h))
  · intro hz
    simpa using two_of_coefficients rh (C := 0) (fun φ => (hz φ).le)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.fourier_coefficient_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourier_coefficient_sq_le

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.coefficient_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coefficient_two

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_of_coefficients'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_of_coefficients

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.radial_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radial_two

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.two_iff_all_coefficients'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_iff_all_coefficients

end RiemannResearch.Analysis.QuadraticSelbergWindow
