/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InterlacedXiKernels
import RiemannResearch.Analysis.RealXiPrimeCountBudget
import RiemannResearch.Analysis.XiResolventDividedDifferences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact layers for divided differences on even abscissae

A height certificate can share the intermediate differences at every fixed
order k instead of expanding a binary subtraction tree down to the readings.
-/

noncomputable section
namespace RiemannResearch.Analysis.XiEvenGridCertificate
open InterlacedXiKernels RealXiPrimeCountBudget

/-- Even abscissae in the centered coordinate q = σ − 1/2. -/
def evenGrid (s : ℕ) (i : ℕ) : ℝ := (s : ℝ) - 1 / 2 + 2 * (i : ℝ)

theorem evenGrid_separated {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : Separated (evenGrid s) n := by
  constructor
  · intro i _
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    unfold evenGrid
    linarith only [hs', Nat.cast_nonneg (α := ℝ) i]
  · intro i j hij _
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
    unfold evenGrid
    linarith only [h]

/-- The signed order-n difference at the even abscissae beginning with s. -/
def evenDifference (s n : ℕ) : ℝ :=
  dividedDifference n (evenGrid s) (fun i => xiReading (evenGrid s i))

theorem evenDifference_zero (s : ℕ) :
    evenDifference s 0 = xiReading (evenGrid s 0) := by
  simp only [evenDifference, dividedDifference]

theorem evenDifference_succ (s n : ℕ) :
    evenDifference s (n+1) = (evenDifference s n - evenDifference (s+2) n) /
      ((evenGrid s (n+1))^2 - (evenGrid s 0)^2) := by
  have shift (i : ℕ) : evenGrid s (i + 1) = evenGrid (s + 2) i := by
    simp only [evenGrid, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  unfold evenDifference
  rw [dividedDifference]
  have hf : (fun i => evenGrid s (i+1)) = evenGrid (s+2) := funext shift
  have hg : (fun i => xiReading (evenGrid s (i+1))) =
      (fun i => xiReading (evenGrid (s+2) i)) := funext fun i => congrArg xiReading (shift i)
  rw [hf, hg]

/-- Expand only the last n orders, retaining the shared order-k differences. -/
def evenLayer (s k : ℕ) : ℕ → ℝ
  | 0 => evenDifference s k
  | n+1 => (evenLayer s k n - evenLayer (s+2) k n) /
      ((evenGrid s (k+n+1))^2 - (evenGrid s 0)^2)

theorem evenDifference_layer (s k n : ℕ) : evenDifference s (k+n) = evenLayer s k n := by
  induction n generalizing s with
  | zero => rw [Nat.add_zero, evenLayer]
  | succ n ih =>
    rw [Nat.add_succ, evenDifference_succ, evenLayer, ih s, ih (s+2)]

#print axioms evenDifference_layer

end RiemannResearch.Analysis.XiEvenGridCertificate
