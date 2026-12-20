/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSquareMask
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The signed expansion after masking perfect-square partners

Source: the user's square-mask argument and `signed_log_expansion` at commit
d0e5010bfb0efd54a34f72998e845408850cd3ca. These are finite identities. They
make no RH, simplicity, or cancellation assumption. In particular, the
Möbius progression sums below remain explicit signed terms.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical

namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

/-- Every perfect-square partner is larger than one, so its Möbius value is zero. -/
theorem moebius_square_partner {p : ℕ}
    (hs : ∃ a : ℕ, p + 2 = a * a) : μ (p + 2) = 0 := by
  obtain ⟨a, ha⟩ := hs
  have ha1 : a ≠ 1 := by
    intro h
    rw [h] at ha
    omega
  have hq : a.minFac.Prime := Nat.minFac_prime ha1
  have hd : a.minFac * a.minFac ∣ p + 2 := by
    rw [ha]
    exact mul_dvd_mul (Nat.minFac_dvd a) (Nat.minFac_dvd a)
  by_contra hne
  exact Nat.squarefree_iff_prime_squarefree.mp
    (moebius_ne_zero_iff_squarefree.mp hne) a.minFac hq hd

/-- The perfect-square mask does not alter any weighted Möbius summand. -/
theorem squareMask_mul_moebius (y : ℕ → ℝ) (p : ℕ) :
    squareMask y p * (μ (p + 2) : ℝ) = y p * (μ (p + 2) : ℝ) := by
  classical
  by_cases hs : ∃ a : ℕ, p + 2 = a * a
  · simp [squareMask, hs, moebius_square_partner hs]
  · simp [squareMask, hs]

/-- The masked sign reading is prime-row mass minus square mass minus the
original signed Möbius reading. -/
theorem squareMask_signed_row (y : ℕ → ℝ) (p : ℕ) :
    squareMask y p * (1 - (μ (p + 2) : ℝ)) =
      y p - (if ∃ a : ℕ, p + 2 = a * a then y p else 0) -
        y p * (μ (p + 2) : ℝ) := by
  classical
  by_cases hs : ∃ a : ℕ, p + 2 = a * a
  · simp [squareMask, hs, moebius_square_partner hs]
  · simp only [squareMask, hs, if_false, sub_zero]
    ring

/-- Prime-row mass on a shifted progression, with the outer sieve retained. -/
def roughProgressionMass (x : ℝ) (z d : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primeRows x, if hits z p = 0 ∧ d ∣ p + 2 then y p else 0

/-- Perfect-square partners on the same shifted progression. -/
def roughSquareMass (x : ℝ) (z d : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primeRows x,
    if hits z p = 0 ∧ d ∣ p + 2 ∧ (∃ a : ℕ, p + 2 = a * a) then y p else 0

/-- The signed shifted Möbius correlation on the same progression. -/
def roughMobiusMass (x : ℝ) (z d : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primeRows x,
    if hits z p = 0 ∧ d ∣ p + 2 then y p * (μ (p + 2) : ℝ) else 0

/-- Exact masked progression identity. The Möbius mass is unmasked. -/
theorem masked_progression_exact (x : ℝ) (z d : ℕ) (y : ℕ → ℝ) :
    signedRough x z (fun p => if d ∣ p + 2 then squareMask y p else 0) =
      roughProgressionMass x z d y - roughSquareMass x z d y -
        roughMobiusMass x z d y := by
  classical
  unfold signedRough roughProgressionMass roughSquareMass roughMobiusMass
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hk : hits z p = 0
  · by_cases hd : d ∣ p + 2
    · simpa only [hk, hd, if_true, true_and] using squareMask_signed_row y p
    · simp [hk, hd]
  · simp [hk]

theorem signedRough_squareMask_mobius_exact (x : ℝ) (z : ℕ) (y : ℕ → ℝ) :
    signedRough x z (squareMask y) =
      roughProgressionMass x z 1 y - roughSquareMass x z 1 y -
        roughMobiusMass x z 1 y := by
  simpa only [one_dvd, if_true] using masked_progression_exact x z 1 y

/-- The complete logarithmic expansion, preserving the sign of every Möbius
progression term and the exact perfect-square subtraction. -/
theorem squareMaskedSigned_mobius_expansion
    (x : ℝ) (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) :
    squareMaskedSigned x z u L y =
      (roughProgressionMass x z 1 y - roughSquareMass x z 1 y -
        roughMobiusMass x z 1 y) -
      ∑ q ∈ band 1 u, (Real.log u - Real.log q) / L *
        (roughProgressionMass x z q y - roughSquareMass x z q y -
          roughMobiusMass x z q y) := by
  rw [squareMaskedSigned_expansion, signedRough_squareMask_mobius_exact]
  simp_rw [masked_progression_exact]

/-- Linear logarithmic reading commutes with deleting square partners. -/
theorem logReading_squareMask (u : ℕ) (L : ℝ) (y : ℕ → ℝ) (p : ℕ) :
    logReading u L (squareMask y) p = squareMask (logReading u L y) p := by
  classical
  by_cases hs : ∃ a : ℕ, p + 2 = a * a <;>
    simp [logReading, squareMask, hs]

/-- Deleting square partners removes precisely their signed reading;
on a square partner the factor `1 - μ` is exactly one. -/
theorem signedRough_squareMask_subtraction (x : ℝ) (z : ℕ) (y : ℕ → ℝ) :
    signedRough x z (squareMask y) = signedRough x z y -
      ∑ p ∈ primeRows x,
        if hits z p = 0 ∧ (∃ a : ℕ, p + 2 = a * a) then y p else 0 := by
  classical
  unfold signedRough
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hk : hits z p = 0
  · by_cases hs : ∃ a : ℕ, p + 2 = a * a
    · simp [hk, hs, squareMask, moebius_square_partner hs]
    · simp [hk, hs, squareMask]
  · simp [hk]

/-- An exact comparison with the original signed statistic. The square
correction remains signed; negative square readings are also removed. -/
theorem squareMaskedSigned_square_subtraction
    (x : ℝ) (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) :
    squareMaskedSigned x z u L y = signedRough x z (logReading u L y) -
      ∑ p ∈ primeRows x,
        if hits z p = 0 ∧ (∃ a : ℕ, p + 2 = a * a)
          then logReading u L y p else 0 := by
  unfold squareMaskedSigned
  have he : logReading u L (squareMask y) = squareMask (logReading u L y) :=
    funext (logReading_squareMask u L y)
  rw [he]
  exact signedRough_squareMask_subtraction x z (logReading u L y)

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.moebius_square_partner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms moebius_square_partner
/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMask_mul_moebius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMask_mul_moebius
/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_mobius_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_mobius_expansion
/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_square_subtraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_square_subtraction

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
