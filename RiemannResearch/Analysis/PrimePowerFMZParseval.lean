/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InfiniteDiagonalFMZ
import Mathlib.Tactic

/-! # Prime-power weighted FMZ Parseval

This module isolates the one-prime words p^(k+1), proves their frequency
injectivity, and specializes the repository's actual-ordinate FMZ remainder
bounds and countable diagonal-Haar Parseval theorem.

The unconditional rate is (log log T)^2 / log T, obtained from the
repository's horizontal-energy transfer. The sharper 1/log T estimate is
retained as a conditional theorem with a positive uniform density slope explicit.
The mixed-word extension is recorded separately; its reduced-frequency
injectivity and weighted coefficient summability remain explicit inputs.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus

abbrev PrimePowerIndex := Nat.Primes × ℕ

/-- Canonical one-prime word for p^(k+1). -/
def primePowerWord (i : PrimePowerIndex) : PrimeWord :=
  [(i.1, Int.ofNat (i.2 + 1))]

theorem primePowerWord_frequency (p : Nat.Primes) (k : ℕ) :
    wordFrequency (primePowerWord (p,k)) =
      ((k+1 : ℕ) : ℝ) * Real.log (p : ℕ) := by
  simp [primePowerWord, wordFrequency]

private theorem wordMode_zero_of_frequency_zero (w : PrimeWord)
    (hw : wordFrequency w = 0) :
    ∀ p ∈ wordPrimes w, wordMode w p = 0 := by
  have hfreq : wordFrequency w =
      PrimePhaseTorus.primeFrequency (wordPrimes w) (wordMode w) :=
    wordFrequency_eq_sum w (wordPrimes w) (fun a ha =>
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have hz : PrimePhaseTorus.primeFrequency (wordPrimes w) (wordMode w) = 0 := by
    rw [← hfreq]
    exact hw
  exact (PrimePhaseTorus.primeFrequency_eq_zero_iff _ _ (wordPrimes_prime w)).mp hz

/-- Unique factorization makes the prime-power word frequencies injective. -/
theorem primePowerWord_frequency_injective :
    Function.Injective (fun i : PrimePowerIndex => wordFrequency (primePowerWord i)) := by
  intro i j hij
  rcases i with ⟨p,k⟩
  rcases j with ⟨q,l⟩
  simp only [primePowerWord_frequency] at hij
  have hw : wordFrequency
      (primePowerWord (p,k) ++ (primePowerWord (q,l)).map fun a => (a.1, -a.2)) = 0 := by
    rw [wordFrequency_append, wordFrequency_neg]
    simp only [primePowerWord_frequency]
    linarith
  let w : PrimeWord := [(p, Int.ofNat (k+1)), (q, -Int.ofNat (l+1))]
  have hw' : wordFrequency w = 0 := by
    simpa [w, primePowerWord, wordFrequency] using hw
  have hmode := wordMode_zero_of_frequency_zero w hw'
  have hp : (p : ℕ) ∈ wordPrimes w := by simp [w, wordPrimes]
  by_cases hpq : p = q
  · subst q
    have hm := hmode (p : ℕ) hp
    simp [w, wordMode] at hm
    have hkl : k = l := by omega
    subst l
    rfl
  · have hm := hmode (p : ℕ) hp
    have hpqNat : (p : ℕ) ≠ (q : ℕ) := fun h => hpq (Subtype.ext h)
    simp [w, wordMode, hpqNat] at hm
    omega

/-- The actual logarithmic weight of the prime-power word. -/
def primePowerHeight (i : PrimePowerIndex) : ℝ :=
  wordWeight (primePowerWord i)

/-- Exact height formula in terms of the prime and exponent. -/
theorem primePowerHeight_eq (p : Nat.Primes) (k : ℕ) :
    primePowerHeight (p,k) = 1 + ((k+1 : ℕ) : ℝ) * Real.log (p : ℕ) := by
  have hn : wordNumerator (primePowerWord (p,k)) = (p : ℕ)^(k+1) := by
    simp [wordNumerator, primePowerWord, wordPrimes, wordMode,
      PrimePhaseTorus.primeNumerator, PrimePhaseTorus.primeProduct]
  have hm : wordDenominator (primePowerWord (p,k)) = 1 := by
    simp [wordDenominator, primePowerWord, wordPrimes, wordMode,
      PrimePhaseTorus.primeDenominator, PrimePhaseTorus.primeProduct]
  rw [primePowerHeight, wordWeight, hn, hm]
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (Nat.Prime.two_le p.property))
  have hp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hk : 0 ≤ (k : ℝ) + 1 := by positivity
  simp [ActualZeroOrdinate.rationalModeWeight, Real.log_pow, Real.log_one,
    abs_of_nonneg hk, abs_of_nonneg hp]

/-- Actual normalized discrepancy from the FMZ coefficient of p^(k+1).
Analytic multiplicities are retained in wordRemainder. -/
def primePowerRemainder (T : ℝ) (i : PrimePowerIndex) : ℂ :=
  wordRemainder T (primePowerWord i)

/-- Unconditional pointwise estimate, uniform over every prime and exponent.
The explicit dependence is through the squared height 1+(k+1)log p and the
horizontal-energy rate (log log T)^2/log T. -/
theorem eventually_primePower_remainder_loglog :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ i : PrimePowerIndex,
      ‖primePowerRemainder T i‖ ≤
        K * ActualZeroOrdinate.fmzWienerRate 2 T *
          primePowerHeight i ^ (2 : ℝ) := by
  obtain ⟨K,hK,h⟩ := ActualZeroOrdinate.eventually_centeredRationalOrdinate_fractional
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T hT
  intro i
  simpa [wordRemainder, primePowerRemainder, primePowerHeight, wordWeight] using
    hT 2 (by norm_num) (by norm_num)
      (wordNumerator (primePowerWord i)) (wordDenominator (primePowerWord i))
      (wordNumerator_one_le (primePowerWord i))
      (wordDenominator_one_le (primePowerWord i))

/-- Weighted L2 estimate for all prime powers. This is the prime-power
specialization of diagonal Haar Parseval plus the unconditional FMZ envelope.
The coefficient mass records the exact height dependence. -/
theorem eventually_primePower_fmz_L2_rate :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ a : PrimePowerIndex → ℂ,
      Summable (fun i => (‖a i‖ * primePowerHeight i ^ (2 : ℝ)) ^ 2) →
      ‖∑' i, (a i * primePowerRemainder T i) •
          pairWordL2 (primePowerWord i) []‖ ^ 2 ≤
        (K * ActualZeroOrdinate.fmzWienerRate 2 T) ^ 2 *
          ∑' i, (‖a i‖ * primePowerHeight i ^ (2 : ℝ)) ^ 2 := by
  obtain ⟨K,hK,h⟩ := ActualZeroOrdinate.eventually_centeredRationalOrdinate_fractional
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T hT
  intro a ha
  have henv : ∀ i, ‖wordRemainder T (primePowerWord i)‖ ≤
      K * ActualZeroOrdinate.fmzWienerRate 2 T *
        wordWeight (primePowerWord i) ^ (2 : ℝ) := by
    intro i
    exact hT 2 (by norm_num) (by norm_num)
      (wordNumerator (primePowerWord i)) (wordDenominator (primePowerWord i))
      (wordNumerator_one_le (primePowerWord i))
      (wordDenominator_one_le (primePowerWord i))
  exact (diagonal_fmz_sq_le_of_envelope T primePowerWord (fun _ => [])
    primePowerWord_frequency_injective a
    (fun i => wordWeight (primePowerWord i) ^ (2 : ℝ))
    (K * ActualZeroOrdinate.fmzWienerRate 2 T)
    (by simpa [primePowerHeight] using ha) henv).2

/-- Sharper one-log pointwise estimate, conditional on the explicit
Selberg-density provider. The provider is not discharged by this theorem. -/
theorem eventually_primePower_remainder_selberg
    {slope : ℝ} (hslope : 0 < slope) (hD : ActualZeroOrdinate.UniformSelbergDensity slope) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ i : PrimePowerIndex,
      ‖primePowerRemainder T i‖ ≤
        (K / Real.log T) * primePowerHeight i ^ 2 := by
  obtain ⟨K,hK,h⟩ :=
    ActualZeroOrdinate.eventually_centeredRationalOrdinate_remainder_rate hslope hD
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T hT
  intro i
  exact hT (wordNumerator (primePowerWord i)) (wordDenominator (primePowerWord i))
    (wordNumerator_one_le (primePowerWord i))
    (wordDenominator_one_le (primePowerWord i))

/-- Under the same explicit Selberg provider, every fixed weighted
prime-power test converges in diagonal-Haar L2. -/
theorem tendsto_primePower_fmz_L2_selberg
    {slope : ℝ} (hslope : 0 < slope) (hD : ActualZeroOrdinate.UniformSelbergDensity slope)
    (a : PrimePowerIndex → ℂ)
    (ha : Summable (fun i => (‖a i‖ * primePowerHeight i) ^ 2)) :
    (∀ᶠ T : ℝ in atTop,
      Summable (fun i => (a i * primePowerRemainder T i) •
        pairWordL2 (primePowerWord i) [])) ∧
    Tendsto (fun T : ℝ =>
      ∑' i, (a i * primePowerRemainder T i) • pairWordL2 (primePowerWord i) [])
      atTop (𝓝 0) := by
  apply tendsto_diagonal_fmz_L2_of_one_log hslope hD primePowerWord (fun _ => [])
    primePowerWord_frequency_injective a
  simpa [primePowerHeight] using ha

/-- Quantitative mixed-word weighted L2 estimate. The family must enumerate
reduced rational words without frequency collisions; the summability condition
is the explicit logarithmic-height coefficient budget. -/
theorem eventually_mixedWord_fmz_L2_rate {ι : Type*}
    (s t : ι → PrimeWord)
    (hinj : Function.Injective (fun i => wordFrequency (s i ++ t i))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ι → ℂ,
      Summable (fun i => (‖a i‖ * wordWeight (s i ++ t i) ^ (2 : ℝ)) ^ 2) →
      ‖∑' i, (a i * wordRemainder T (s i ++ t i)) •
        pairWordL2 (s i) (t i)‖ ^ 2 ≤
        (K * ActualZeroOrdinate.fmzWienerRate 2 T) ^ 2 *
          ∑' i, (‖a i‖ * wordWeight (s i ++ t i) ^ (2 : ℝ)) ^ 2 := by
  obtain ⟨K,hK,h⟩ := eventually_diagonal_fmz_fractional
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with T hT
  intro a ha
  exact hT 2 (by norm_num) (by norm_num) s t hinj a ha

#print axioms primePowerWord_frequency_injective
#print axioms primePowerHeight_eq
#print axioms eventually_primePower_remainder_loglog
#print axioms eventually_primePower_fmz_L2_rate
#print axioms eventually_primePower_remainder_selberg
#print axioms tendsto_primePower_fmz_L2_selberg
#print axioms eventually_mixedWord_fmz_L2_rate

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
