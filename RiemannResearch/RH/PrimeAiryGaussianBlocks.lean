/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.GaussianPrimeBlocks
import RiemannResearch.Analysis.GaussianPrimePowerTest
import RiemannResearch.Analysis.HeatPrimeGrowth
import RiemannResearch.RH.PrimeAiryGrid
import Mathlib.Tactic.Linarith

/-!
# Sparse Gaussian blocks and the continuous prime Airy grid

A deterministic equivalence. Both sides use their own arithmetic
schedule and are compared via the existing RH characterizations.
No stochastic assumption or joint coupling is needed.
-/

noncomputable section
open Filter
open scoped Topology
open RiemannResearch.Analysis.GaussianPrimePowerTest
namespace RiemannResearch.RH.Burnol.PrimeAiryGrid

/-- At zero slope the half correction gives exactly the interval [0,1]. -/
theorem prime_interval_iff (k M d L : ℕ) :
    (∀ j < L, primeReading k (d*(M+j)) ∈ Set.Icc (0:ℝ) 1) ↔
      GaussianBlock 0 k M d L := by
  unfold GaussianBlock
  simp only [heatScale, zero_mul, Real.exp_zero, abs_le, Set.mem_Icc]
  constructor <;> intro h j hj <;> obtain ⟨ha,hb⟩ := h j hj <;>
    constructor <;> linarith only [ha,hb]

/-- One cofinal sequence of successes on a fixed logarithmically
shortened schedule is equivalent to cofinal pinning for any one
continuous path. Whether these arithmetic successes occur is open. -/
theorem gaussian_blocks_iff_path (A : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∃ᶠ k : ℕ in atTop, ∃ M d : ℕ, 0 < M ∧ 0 < d ∧
      ∀ j < sparseWidth 1 A k, primeReading k (d*(M+j)) ∈ Set.Icc (0:ℝ) 1) ↔
    (∀ B : ℕ, ∃ s ≥ B, 3 ≤ s ∧ Tendsto (fun n => grid s n f) atTop (𝓝 (f 0))) := by
  simp only [prime_interval_iff]
  exact (cofinal_gaussian_blocks_iff_RH A).trans (path_iff_RH hf).symm

#print axioms gaussian_blocks_iff_path

end RiemannResearch.RH.Burnol.PrimeAiryGrid
