/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinVaughanFactorSplit
import RiemannResearch.Analysis.TwinVaughanFibers
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith

/-!
# Screening both partners of the shift-two signed remainder

Möbius inversion uses ArithmeticFunction.moebius_mul_log_eq_vonMangoldt.
On the discarded lower rows we retain exactly the prime powers and the
short divisor contribution. No distribution bound is assumed in the identities.
-/
noncomputable section
open Finset ArithmeticFunction
namespace RiemannResearch.Analysis.OneOrdinate.RoughVaughan

def divisorPiece (Q m : ℕ) (small : Bool) : ℝ :=
  ∑ d ∈ m.divisors, if decide (d ≤ Q) = small then
    (moebius d : ℝ) * Real.log (m / d : ℕ) else 0

theorem divisor_split (Q m : ℕ) :
    divisorPiece Q m true + divisorPiece Q m false = vonMangoldt m := by
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => (moebius : AF) i * ArithmeticFunction.log j)]
  unfold divisorPiece
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ Q <;> simp [hd, intCoe_apply, log_apply]

def divisorBlock (s : Finset ℕ) (D Q : ℕ) (small : Bool) : ℝ :=
  ∑ n ∈ s, largeWeight D n * divisorPiece Q (n - 2) small

theorem divisor_balance (s : Finset ℕ) (D Q : ℕ) :
    divisorBlock s D Q true + divisorBlock s D Q false = screenMass s D := by
  unfold divisorBlock screenMass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun n _ => by rw [← mul_add, divisor_split]

def lowerRough (s : Finset ℕ) (Y : ℕ) : Finset ℕ :=
  s.filter fun n => ((n - 2).primeFactors.filter (fun p => p ≤ Y)) = ∅

def lowerPowers (s : Finset ℕ) (Y : ℕ) : Finset ℕ :=
  (s \ lowerRough s Y).filter fun n => IsPrimePow (n - 2)

theorem lower_screen_exact (s : Finset ℕ) (D Y : ℕ) :
    screenMass s D = screenMass (lowerRough s Y) D + screenMass (lowerPowers s Y) D := by
  classical
  have hsub : lowerRough s Y ⊆ s := by
    intro n hn
    simp only [lowerRough, mem_filter] at hn
    exact hn.1
  unfold screenMass lowerPowers
  rw [sum_filter, ← sum_sdiff hsub, add_comm]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases h : IsPrimePow (n - 2)
  · rw [if_pos h]
  · rw [if_neg h, vonMangoldt_eq_zero_iff.mpr h, mul_zero]

theorem discarded_exact (s : Finset ℕ) (D Q Y : ℕ) :
    divisorBlock s D Q false - divisorBlock (lowerRough s Y) D Q false =
      screenMass (lowerPowers s Y) D -
        (divisorBlock s D Q true - divisorBlock (lowerRough s Y) D Q true) := by
  linarith only [divisor_balance s D Q, divisor_balance (lowerRough s Y) D Q,
    lower_screen_exact s D Y]

theorem double_balance (s : Finset ℕ) (D Q Y : ℕ) :
    screenMass s D = primeMass s D +
      (divisorBlock (lowerRough (fewFactors s) Y) D Q true +
       divisorBlock (lowerRough (fewFactors s) Y) D Q false) +
      screenMass (lowerPowers (fewFactors s) Y) D + screenMass (manyFactors s) D := by
  rw [divisor_balance, factor_split s D, lower_screen_exact (fewFactors s) D Y,
    ← add_assoc]

theorem mass_of_double_screen (s : Finset ℕ) (D Q Y : ℕ) {M : ℝ}
    (hs : 31055 / 10000 * M ≤ screenMass s D)
    (hh : divisorBlock (lowerRough (fewFactors s) Y) D Q true ≤ 22935 / 10000 * M)
    (ht : divisorBlock (lowerRough (fewFactors s) Y) D Q false ≤ M / 2)
    (hb : screenMass (manyFactors s) D ≤ 3028 / 10000 * M)
    (he : screenMass (lowerPowers (fewFactors s) Y) D + powerError s D ≤ M / 5000) :
    9 / 1000 * M ≤ primeMass s D - powerError s D := by
  linarith only [double_balance s D Q Y, hs, hh, ht, hb, he]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.divisor_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divisor_split

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.divisor_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divisor_balance

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.lower_screen_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lower_screen_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.discarded_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms discarded_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.double_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms double_balance

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.mass_of_double_screen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mass_of_double_screen

end RiemannResearch.Analysis.OneOrdinate.RoughVaughan
