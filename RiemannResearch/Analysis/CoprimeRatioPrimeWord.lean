/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimePowerFMZParseval
import Mathlib.Data.Nat.Factors

/-! # Reduced mixed rational frequencies

The positive prime factors of a numerator and the negative prime factors of
its coprime denominator give a canonical word in the infinite prime torus.
Exact recovery of both integers connects the rational FMZ multiplier to the
diagonal-Haar Parseval theorem. -/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus

/-- Reduced ratios in which both integers exceed one. -/
abbrev MixedRatio := {s : ℕ × ℕ // 1 < s.1 ∧ 1 < s.2 ∧ s.1.Coprime s.2}

private def positiveFactorWord :
    (l : List ℕ) → (∀ p ∈ l, p.Prime) → PrimeWord
  | [], _ => []
  | p :: l, h =>
    (⟨p, h p (by simp)⟩, 1) :: positiveFactorWord l (fun q hq => h q (by simp [hq]))

private theorem exp_frequency_factorWord (l : List ℕ) (h : ∀ p ∈ l, p.Prime) :
    Real.exp (wordFrequency (positiveFactorWord l h)) = (l.prod : ℝ) := by
  induction l with
  | nil => simp [positiveFactorWord, wordFrequency]
  | cons p l ih =>
    have hp : (0 : ℝ) < p := by exact_mod_cast (h p (by simp)).pos
    simp [positiveFactorWord, wordFrequency, Real.exp_add, Real.exp_log hp, ih]

/-- The integer word with one positive letter per prime factor, including repetitions. -/
def positiveFactors (n : ℕ) : PrimeWord :=
  positiveFactorWord n.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h)

theorem positiveFactors_frequency (n : ℕ) (hn : 0 < n) :
    wordFrequency (positiveFactors n) = Real.log (n : ℝ) := by
  apply Real.exp_injective
  rw [positiveFactors, exp_frequency_factorWord, Nat.prod_primeFactorsList hn.ne',
    Real.exp_log (by exact_mod_cast hn)]

/-- The ascending prime factors of the numerator with exponent +1, followed
by the ascending prime factors of the denominator with exponent −1. -/
def mixedRatioWord (i : MixedRatio) : PrimeWord :=
  positiveFactors i.1.1 ++ (positiveFactors i.1.2).map fun a => (a.1, -a.2)

@[simp] theorem mixedRatioWord_frequency (i : MixedRatio) :
    wordFrequency (mixedRatioWord i) = Real.log ((i.val.1 : ℝ) / (i.val.2 : ℝ)) := by
  obtain ⟨hn, hm, _⟩ := i.property
  have hn0 : 0 < i.val.1 := by omega
  have hm0 : 0 < i.val.2 := by omega
  rw [mixedRatioWord, wordFrequency_append, wordFrequency_neg,
    positiveFactors_frequency _ hn0, positiveFactors_frequency _ hm0,
    Real.log_div (by exact_mod_cast hn0.ne') (by exact_mod_cast hm0.ne')]
  ring

private theorem reduced_pair_eq_of_log_eq {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a.Coprime b) (hcd : c.Coprime d)
    (h : Real.log ((a : ℝ) / b) = Real.log ((c : ℝ) / d)) :
    a = c ∧ b = d := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hratio := congrArg Real.exp h
  rw [Real.exp_log (div_pos (by exact_mod_cast ha) hb'),
    Real.exp_log (div_pos (by exact_mod_cast hc) hd')] at hratio
  have hcross : a * d = c * b := by
    exact_mod_cast (div_eq_div_iff hb'.ne' hd'.ne').mp hratio
  have hac : a = c := Nat.dvd_antisymm
    (hab.dvd_of_dvd_mul_right ⟨d, hcross.symm⟩)
    (hcd.dvd_of_dvd_mul_right ⟨b, hcross⟩)
  subst c
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left ha hcross).symm⟩

theorem mixedRatioWord_frequency_injective :
    Function.Injective (fun i : MixedRatio => wordFrequency (mixedRatioWord i)) := by
  intro i j h
  simp only [mixedRatioWord_frequency] at h
  obtain ⟨hin, him, hi⟩ := i.property
  obtain ⟨hjn, hjm, hj⟩ := j.property
  obtain ⟨h₁, h₂⟩ := reduced_pair_eq_of_log_eq
    (by omega : 0 < i.val.1) (by omega : 0 < i.val.2)
    (by omega : 0 < j.val.1) (by omega : 0 < j.val.2) hi hj h
  exact Subtype.ext (Prod.ext h₁ h₂)

private theorem word_frequency_log_ratio (w : PrimeWord) :
    wordFrequency w = Real.log ((wordNumerator w : ℝ) / (wordDenominator w : ℝ)) := by
  exact (wordFrequency_eq_sum w (wordPrimes w) (fun a ha =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))).trans
    (PrimePhaseTorus.prime_log_ratio_eq_frequency _ _ (wordPrimes_prime w)).symm

private theorem mixedRatioWord_recovery (i : MixedRatio) :
    wordNumerator (mixedRatioWord i) = i.val.1 ∧
      wordDenominator (mixedRatioWord i) = i.val.2 := by
  obtain ⟨hn, hm, hi⟩ := i.property
  let w := mixedRatioWord i
  exact reduced_pair_eq_of_log_eq (wordNumerator_one_le w) (wordDenominator_one_le w)
    (by omega) (by omega)
    (PrimePhaseTorus.primeNumerator_denominator_coprime _ _ (wordPrimes_prime w))
    hi ((word_frequency_log_ratio w).symm.trans (mixedRatioWord_frequency i))

@[simp] theorem mixedRatioWord_numerator (i : MixedRatio) :
    wordNumerator (mixedRatioWord i) = i.val.1 := (mixedRatioWord_recovery i).1

@[simp] theorem mixedRatioWord_denominator (i : MixedRatio) :
    wordDenominator (mixedRatioWord i) = i.val.2 := (mixedRatioWord_recovery i).2

theorem mixedRatioWord_height (i : MixedRatio) :
    wordWeight (mixedRatioWord i) = 1 + Real.log ((i.val.1 : ℝ) * i.val.2) := by
  obtain ⟨hn, hm, _⟩ := i.property
  have hn' : (1 : ℝ) ≤ i.val.1 := by exact_mod_cast hn.le
  have hm' : (1 : ℝ) ≤ i.val.2 := by exact_mod_cast hm.le
  rw [wordWeight, mixedRatioWord_numerator, mixedRatioWord_denominator,
    ActualZeroOrdinate.rationalModeWeight, abs_of_nonneg (add_nonneg
      (Real.log_nonneg hn') (Real.log_nonneg hm')), Real.log_mul (by linarith) (by linarith)]

@[simp] theorem mixedRatio_fmzMain (i : MixedRatio) :
    ActualZeroOrdinate.rationalFMZMain i.val.1 i.val.2 = 0 := by
  obtain ⟨hn, hm, hcop⟩ := i.property
  have hnd : ¬i.val.1 ∣ i.val.2 := fun h => (ne_of_gt hn) (hcop.eq_one_of_dvd h)
  have hmd : ¬i.val.2 ∣ i.val.1 := fun h => (ne_of_gt hm) (hcop.symm.eq_one_of_dvd h)
  unfold ActualZeroOrdinate.rationalFMZMain
  split_ifs with hmn hnm
  · simp [ActualZeroOrdinate.rationalLandauMain_eq_vonMangoldt_div_sqrt hm.le hmn, hmd]
  · simp [ActualZeroOrdinate.rationalLandauMain_eq_vonMangoldt_div_sqrt hn.le hnm, hnd]
  · rfl

theorem mixedRatioWord_remainder_eq_ordinate (i : MixedRatio) (T : ℝ) :
    wordRemainder T (mixedRatioWord i) =
      ActualZeroOrdinate.ordinateSum T (Real.log ((i.val.1 : ℝ) / i.val.2)) / (T : ℂ) := by
  obtain ⟨hn, _, hi⟩ := i.property
  have hne : i.val.1 ≠ i.val.2 := by
    intro he
    have hd : i.val.1 ∣ i.val.2 := he ▸ dvd_refl _
    exact (ne_of_gt hn) (hi.eq_one_of_dvd hd)
  simp [wordRemainder, ActualZeroOrdinate.centeredRationalOrdinate, hne]

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
