/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinVaughanFibers
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith

/-!
# Shift two with the signed tail restricted by factor count

For an upper partner with all prime factors above the sixth root of
the block endpoint, the two composite classes have 2 or 3 and 4 or 5
prime factors respectively. Count factors with multiplicity. The finite
identity allows any screen and retains prime powers on both sides.
The quadratic majorant is motivated by Tao, 254A Notes 4, Theorem 30,
https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/
The analytic inequalities, including the signed estimate, are inputs.
-/

noncomputable section
open Finset ArithmeticFunction
namespace RiemannResearch.Analysis.OneOrdinate.RoughVaughan

def fewFactors (s : Finset ℕ) : Finset ℕ :=
  s.filter fun n => ¬ n.Prime ∧ n.primeFactorsList.length ≤ 3

def manyFactors (s : Finset ℕ) : Finset ℕ :=
  s.filter fun n => ¬ n.Prime ∧ ¬ n.primeFactorsList.length ≤ 3

def screenMass (s : Finset ℕ) (D : ℕ) : ℝ :=
  ∑ n ∈ s, largeWeight D n * vonMangoldt (n - 2)

def screenShort (s : Finset ℕ) (A B D : ℕ) : ℝ :=
  ∑ n ∈ s, largeWeight D n * shortPart A B (n - 2)

theorem factor_split (s : Finset ℕ) (D : ℕ) :
    screenMass s D = primeMass s D + screenMass (fewFactors s) D +
      screenMass (manyFactors s) D := by
  unfold screenMass primeMass fewFactors manyFactors
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · simp [hp]
  · by_cases h : n.primeFactorsList.length ≤ 3 <;> simp [hp, h]

/-- Only the smaller factor counts enter the signed remainder. -/
theorem factor_balance (s : Finset ℕ) (A B D : ℕ)
    (hs : ∀ n ∈ fewFactors s, B < n - 2) :
    screenMass s D = primeMass s D + (screenShort (fewFactors s) A B D +
      allTail (fewFactors s) A B D) + screenMass (manyFactors s) D := by
  have h : screenMass (fewFactors s) D =
      screenShort (fewFactors s) A B D + allTail (fewFactors s) A B D := by
    unfold screenMass screenShort allTail
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [split_at (A := A) (hs n hn), mul_add]
  rw [factor_split s D, h]

def squareCost (s : Finset ℕ) (D : ℕ) (L : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ s, largeWeight D n * (L * (f n)^2)

def squareLoss (s : Finset ℕ) (D : ℕ) (L : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ s, largeWeight D n * max (vonMangoldt (n - 2) - L * (f n)^2) 0

theorem square_cap (s : Finset ℕ) (D : ℕ) (L : ℝ) (f : ℕ → ℝ) :
    screenMass s D ≤ squareCost s D L f + squareLoss s D L f := by
  unfold screenMass squareCost squareLoss
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have h : 0 ≤ largeWeight D n := by
    unfold largeWeight
    exact sum_nonneg fun d _ => by
      split
      · exact vonMangoldt_nonneg
      · exact le_rfl
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ h
  linarith only [le_max_left (vonMangoldt (n - 2) - L * (f n)^2) 0]

theorem mass_of_factor_split (s : Finset ℕ) (A B D : ℕ) (L : ℝ) (f : ℕ → ℝ)
    (hs : ∀ n ∈ fewFactors s, B < n - 2) {M : ℝ}
    (hlo : 277 / 100 * M ≤ screenMass s D)
    (hshort : screenShort (fewFactors s) A B D ≤ 2311 / 1000 * M)
    (hsq : squareCost (manyFactors s) D L f ≤ 338 / 1000 * M)
    (herr : squareLoss (manyFactors s) D L f + powerError s D ≤ M / 1000)
    (ht : allTail (fewFactors s) A B D ≤ M / 10) :
    M / 50 ≤ primeMass s D - powerError s D := by
  linarith only [factor_balance s A B D hs, square_cap (manyFactors s) D L f,
    hlo, hshort, hsq, herr, ht]

theorem pair_of_factor_split (s : Finset ℕ) (A B D : ℕ) (L : ℝ) (f : ℕ → ℝ)
    (hs : ∀ n ∈ fewFactors s, B < n - 2) {M : ℝ} (hM : 0 < M)
    (hlo : 277 / 100 * M ≤ screenMass s D)
    (hshort : screenShort (fewFactors s) A B D ≤ 2311 / 1000 * M)
    (hsq : squareCost (manyFactors s) D L f ≤ 338 / 1000 * M)
    (herr : squareLoss (manyFactors s) D L f + powerError s D ≤ M / 1000)
    (ht : allTail (fewFactors s) A B D ≤ M / 10) :
    ∃ n ∈ s, n.Prime ∧ (n - 2).Prime := by
  have hgain := mass_of_factor_split s A B D L f hs hlo hshort hsq herr ht
  by_contra hn
  have heq : primeMass s D = powerError s D := by
    unfold primeMass powerError
    refine sum_congr rfl fun n h => ?_
    by_cases hprime : n.Prime
    · have hn' : ¬ (n - 2).Prime := fun hq => hn ⟨n, h, hprime, hq⟩
      simp [hprime, hn']
    · simp [hprime]
  linarith only [hgain, hM, heq]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.factor_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms factor_split

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.factor_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms factor_balance

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.square_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms square_cap

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.mass_of_factor_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mass_of_factor_split

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.pair_of_factor_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_of_factor_split

end RiemannResearch.Analysis.OneOrdinate.RoughVaughan
