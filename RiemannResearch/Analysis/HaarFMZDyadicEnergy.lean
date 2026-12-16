/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.HaarFMZActualEnergy
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Averaging Haar–FMZ prime energies over integer dyadic windows

Source: user-provided Haar–FMZ note, section 2, for the prime weight.
Count the integer centers in [M,2M) satisfying k < p ≤ 2k exactly.
The analytic sign target is a separate obligation.
-/

noncomputable section
open Filter
open scoped BigOperators
namespace RiemannResearch.Analysis.HaarFMZEnergy

def hits (M p : ℕ) :=
  ((Finset.Ico M (2*M)).filter (fun k => k < p ∧ p ≤ 2*k)).card

theorem hits_eq (M p : ℕ) :
    hits M p = min (2*M) p - max M ((p+1)/2) := by
  have h : (Finset.Ico M (2*M)).filter (fun k => k < p ∧ p ≤ 2*k) =
      Finset.Ico (max M ((p+1)/2)) (min (2*M) p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hits, h, Nat.card_Ico]

/-- Keep the half-unit upper-interval boundary loss, including at p = 4M−1. -/
theorem hits_parity (M p : ℕ) :
    2*hits M p + (if 2*M < p ∧ p ≤ 4*M then p%2 else 0) =
      2*min (2*M) p - max (2*M) p := by
  rw [hits_eq]
  split <;> omega

def blockWeight (M p : ℕ) : ℝ := (hits M p : ℝ) * ((p:ℝ) - 1) / (p:ℝ)^2

def blockSum (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico M (2*M), ∑ p ∈ primes (4*(M:ℝ)),
    if k < p ∧ p ≤ 2*k then ((p:ℝ)-1) * Real.log p / (p:ℝ)^2 else 0

theorem blockSum_eq (M : ℕ) :
    blockSum M = ∑ p ∈ primes (4*(M:ℝ)), blockWeight M p * Real.log p := by
  rw [blockSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, blockWeight, hits]
  ring

theorem blockWeight_mem (M p : ℕ) (hp : 1 < (p:ℝ)) :
    0 ≤ blockWeight M p ∧ blockWeight M p ≤ 1 := by
  have hh : hits M p ≤ p := by rw [hits_eq]; omega
  have hu : (hits M p : ℝ) ≤ p := by exact_mod_cast hh
  unfold blockWeight
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)
  · refine div_le_one_of_le₀ ?_ (sq_nonneg _)
    rw [sq]
    exact mul_le_mul hu (by linarith) (by linarith) (Nat.cast_nonneg _)

/-- One finite ordinate sample for the entire dyadic sum, including its endpoint loss. -/
theorem blockEnergy_bound :
    ∀ᶠ M : ℕ in atTop,
      |energy (height (4*(M:ℝ))) (4*(M:ℝ)) (blockWeight M) - blockSum M| ≤
        3 * weightCap / (4*(M:ℝ))^2 := by
  have h : Tendsto (fun M : ℕ => 4*(M:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 4)
  filter_upwards [h.eventually energy_uniform, h.eventually_ge_atTop 1] with M he hm
  rw [blockSum_eq]
  exact he _ hm le_rfl _ (fun p hp => blockWeight_mem M p (prime_bounds hm hp).2.1)

end RiemannResearch.Analysis.HaarFMZEnergy
