/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSquareMaskExpansion
import RiemannResearch.Analysis.TwinSquareMask
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.NumberTheory.Primorial

/-!
# Removing the outer sieve in the signed square-mask expansion

Source: the user-provided square-mask argument and equation (19) of
`TwinSquareMask.md`. Every progression below is over the original prime
window. The charge prime exceeds z, so the modulus is the product d*q.
-/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

/-- Detect survival using the divisors of the primorial, even at z = 0 or 1. -/
theorem hits_mobius_indicator (z p : ℕ) :
    (∑ d ∈ (primorial z).divisors, if d ∣ p + 2 then (μ d : ℝ) else 0) =
      if hits z p = 0 then 1 else 0 := by
  have hprim := (primorial_pos z).ne'
  have hg := (Nat.gcd_pos_of_pos_left (p + 2) (primorial_pos z)).ne'
  have he : (primorial z).divisors.filter (fun d => d ∣ p + 2) =
      (Nat.gcd (primorial z) (p + 2)).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, hprim, hg, ne_eq, not_false_eq_true,
      and_true, Nat.dvd_gcd_iff]
  have hk : hits z p = 0 ↔ Nat.gcd (primorial z) (p + 2) = 1 := by
    rw [← Nat.coprime_iff_gcd_eq_one]
    constructor
    · intro h
      apply Nat.coprime_of_dvd
      intro q hq hd hd'
      have hx : 0 < hits z p := card_pos.mpr ⟨q, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hq.two_le, hq.dvd_primorial_iff.mp hd⟩, hq, hd'⟩⟩
      omega
    · intro h
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hi, hp, hd⟩ := mem_filter.mp hq
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨q, hp, hp.dvd_primorial_iff.mpr (mem_Icc.mp hi).2, hd⟩ h
  rw [← sum_filter, he, ← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  by_cases h : Nat.gcd (primorial z) (p + 2) = 1 <;> simp [hk, h]

/-- An unsieved shifted progression for any real row function. -/
def shiftedProgression (x : ℝ) (e : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primeRows x, if e ∣ p + 2 then f p else 0

/-- Signed combination of ordinary progressions. There is no hidden
roughness condition in the inner sums. -/
def outerProgressions (x : ℝ) (z u : ℕ) (L : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (primorial z).divisors, (μ d : ℝ) *
    (shiftedProgression x d f - ∑ q ∈ band z u, (Real.log u - Real.log q) / L *
      shiftedProgression x (d * q) f)

private theorem band_charge_of_survival {p z u : ℕ} (hk : hits z p = 0) :
    ((band z u).filter fun q => q ∣ p + 2) =
      ((band 1 u).filter fun q => q ∣ p + 2) := by
  ext q
  simp only [band, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨_, hle⟩, hq⟩, hd⟩
    exact ⟨⟨⟨hq.one_lt, hle⟩, hq⟩, hd⟩
  · rintro ⟨⟨⟨_, hle⟩, hq⟩, hd⟩
    refine ⟨⟨⟨?_, hle⟩, hq⟩, hd⟩
    by_contra! hz
    have hh : 0 < hits z p := card_pos.mpr ⟨q, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hq.two_le, hz⟩, hq, hd⟩⟩
    omega

private theorem one_divisor_sum {d z : ℕ} (hd : d ∣ primorial z)
    (x : ℝ) (u : ℕ) (L : ℝ) (f : ℕ → ℝ) :
    shiftedProgression x d f -
      (∑ q ∈ band z u, (Real.log u - Real.log q) / L * shiftedProgression x (d*q) f) =
      ∑ p ∈ primeRows x, if d ∣ p + 2 then
        f p * (1 - (∑ q ∈ (band z u).filter (fun q => q ∣ p + 2),
          (Real.log u - Real.log q)) / L) else 0 := by
  unfold shiftedProgression
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := band z u), ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hdp : d ∣ p + 2
  · rw [if_pos hdp, if_pos hdp, mul_sub, mul_one, sum_filter, Finset.sum_div, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro q hq
    obtain ⟨hi, hp⟩ := mem_filter.mp hq
    have hcop : d.Coprime q := (hp.coprime_iff_not_dvd.mpr (fun h =>
      (not_le_of_gt (mem_Ioc.mp hi).1) (hp.dvd_primorial_iff.mp (h.trans hd)))).symm
    have hiff : d * q ∣ p + 2 ↔ q ∣ p + 2 :=
      ⟨fun h => (dvd_mul_left q d).trans h, hcop.mul_dvd_of_dvd_of_dvd hdp⟩
    by_cases hqp : q ∣ p + 2 <;> simp [hiff, hqp, mul_comm]
  · have hno (q : ℕ) : ¬ d * q ∣ p + 2 := fun h => hdp ((dvd_mul_right d q).trans h)
    simp [hdp, hno]

/-- Fully unsieved inclusion-exclusion, valid for arbitrary real weights,
including the signed ones. -/
theorem outerProgressions_exact (x : ℝ) (z u : ℕ) (L : ℝ) (f : ℕ → ℝ) :
    outerProgressions x z u L f =
      ∑ p ∈ primeRows x, if hits z p = 0 then logReading u L f p else 0 := by
  let g (p : ℕ) := f p * (1 - (∑ q ∈ (band z u).filter (fun q => q ∣ p + 2),
    (Real.log u - Real.log q)) / L)
  calc
    _ = ∑ d ∈ (primorial z).divisors, (μ d : ℝ) *
        ∑ p ∈ primeRows x, if d ∣ p + 2 then g p else 0 := by
      apply sum_congr rfl
      intro d hd
      exact congrArg ((μ d : ℝ) * ·) (one_divisor_sum (Nat.mem_divisors.mp hd).1 x u L f)
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      calc
        _ = (∑ d ∈ (primorial z).divisors,
            if d ∣ p + 2 then (μ d : ℝ) else 0) * g p := by
          rw [sum_mul]
          apply sum_congr rfl
          intro d _
          split <;> simp
        _ = _ := by
          rw [hits_mobius_indicator]
          by_cases hk : hits z p = 0
          · simp only [hk, if_true, one_mul, g, band_charge_of_survival hk, logReading,
              factorCharge]
          · simp [hk]

open Classical in
/-- Exact identity with three ordinary progression transforms. The Möbius
correlation is unchanged by deleting the squares. -/
theorem squareMaskedSigned_outer_expansion (x : ℝ) (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) :
    squareMaskedSigned x z u L y =
      outerProgressions x z u L y -
        outerProgressions x z u L (fun p => if ∃ a : ℕ, p + 2 = a * a then y p else 0) -
        outerProgressions x z u L (fun p => y p * (μ (p + 2) : ℝ)) := by
  unfold squareMaskedSigned signedRough
  simp only [outerProgressions_exact, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hk : hits z p = 0
  · simp only [hk, if_true, logReading]
    rw [mul_right_comm, squareMask_signed_row, sub_mul, sub_mul]
  · simp [hk]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.hits_mobius_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hits_mobius_indicator

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.outerProgressions_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms outerProgressions_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_outer_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_outer_expansion

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
