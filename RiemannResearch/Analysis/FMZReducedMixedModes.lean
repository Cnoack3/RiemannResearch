import RiemannResearch.Analysis.PrimeOrbitJointCharacters
import RiemannResearch.Analysis.PrimePowerFMZParseval

/-!
# Reduced mixed modes on the full prime torus

Net exponent vectors classify exactly the frequency collisions of arbitrary
finite prime words. All finitely supported integer vectors therefore give a
single orthonormal mixed family, including the constant character.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualInfinitePrimeTorus
open CompactCharacter

theorem wordFrequency_zero_iff_exponents_zero (w : PrimeWord) :
    wordFrequency w = 0 ↔ wordExponents w = 0 := by
  have hf := wordFrequency_eq_sum w (wordPrimes w) (fun a ha =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))
  have hz := (ActualPrimeTorusFMZ.restrictedMode_eq_zero_iff (wordPrimes w) (wordMode w)).trans
    (PrimePhaseTorus.primeFrequency_eq_zero_iff _ _ (wordPrimes_prime w)).symm
  rw [hf]
  exact hz.symm.trans (CompactOrbitJointTests.restricted_wordMode_zero_iff w)

private theorem append_exponents (v w : PrimeWord) :
    wordExponents (v++w) = wordExponents v + wordExponents w := by
  induction v with
  | nil => simp [wordExponents]
  | cons a v ih => simp [wordExponents, ih, add_assoc]

private theorem negate_exponents (w : PrimeWord) :
    wordExponents (w.map (fun a => (a.1,-a.2))) = -wordExponents w := by
  induction w with
  | nil => simp [wordExponents]
  | cons a w ih => simp [wordExponents, ih, Finsupp.single_neg, add_comm]

/-- Two words have the same real frequency exactly when their net integer
exponents agree at every prime. This includes words with internal cancellation. -/
theorem wordFrequency_eq_iff_exponents_eq (v w : PrimeWord) :
    wordFrequency v = wordFrequency w ↔ wordExponents v = wordExponents w := by
  simpa only [wordFrequency_append,wordFrequency_neg,append_exponents,negate_exponents,
    ← sub_eq_add_neg,sub_eq_zero] using
    wordFrequency_zero_iff_exponents_zero (v ++ w.map (fun a => (a.1,-a.2)))

/-- A representative for every net exponent vector. Any choice has the same frequency. -/
def reducedModeWord (k : Nat.Primes →₀ ℤ) : PrimeWord := (exists_wordExponents k).choose

@[simp] theorem reducedModeWord_exponents (k : Nat.Primes →₀ ℤ) :
    wordExponents (reducedModeWord k) = k := (exists_wordExponents k).choose_spec

theorem reducedModeWord_frequency_injective :
    Function.Injective (fun k => wordFrequency (reducedModeWord k)) := by
  intro i j hij
  simpa only [reducedModeWord_exponents] using (wordFrequency_eq_iff_exponents_eq _ _).mp hij

/-- Diagonal-Haar Parseval on the entire dual of the prime torus. -/
theorem reduced_mixed_mode_parseval (c : (Nat.Primes →₀ ℤ) → ℂ)
    (hc : Summable (fun k => ‖c k‖ ^ 2)) :
    Summable (fun k => c k • pairWordL2 (reducedModeWord k) []) ∧
      ‖∑' k, c k • pairWordL2 (reducedModeWord k) []‖ ^ 2 = ∑' k, ‖c k‖ ^ 2 := by
  apply diagonalHaar_parseval _ _ _ c hc
  simpa only [List.append_nil] using reducedModeWord_frequency_injective

/-- One unconditional envelope for every reduced mixed mode, including
height-dependent tests with the displayed weighted square mass. -/
theorem eventually_reduced_mixed_mode_fmz_L2 :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ a : (Nat.Primes →₀ ℤ) → ℂ,
      Summable (fun k => (‖a k‖ * wordWeight (reducedModeWord k) ^ (2:ℝ))^2) →
      ‖∑' k, (a k * wordRemainder T (reducedModeWord k)) •
          pairWordL2 (reducedModeWord k) []‖ ^ 2 ≤
        (K * ActualZeroOrdinate.fmzWienerRate 2 T) ^ 2 *
          ∑' k, (‖a k‖ * wordWeight (reducedModeWord k) ^ (2:ℝ)) ^ 2 := by
  have hi : Function.Injective (fun k => wordFrequency (reducedModeWord k ++ [])) := by
    simpa only [List.append_nil] using reducedModeWord_frequency_injective
  simpa only [List.append_nil] using
    eventually_mixedWord_fmz_L2_rate reducedModeWord (fun _ => []) hi

end RiemannResearch.Analysis.ActualInfinitePrimeTorus
