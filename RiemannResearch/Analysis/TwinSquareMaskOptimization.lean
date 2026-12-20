import RiemannResearch.Analysis.TwinSquareMask
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! # Monotonicity and optimal cutoffs for the square-masked vote
Source: the user-provided square-mask argument and its finite parameter optimization.
These finite algebraic inequalities do not provide positivity. The maximizing
cube-root sieve reproduces the weighted twin count exactly.
-/
noncomputable section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

private theorem screen_survival {z₁ z₂ p : ℕ} (hz : z₁ ≤ z₂)
    (hk : hits z₂ p = 0) : hits z₁ p = 0 := by
  have hle : hits z₁ p ≤ hits z₂ p := card_le_card (by
    intro q hq
    obtain ⟨hi, hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      (mem_Icc.mp hi).2.trans hz⟩, hp⟩)
  omega

theorem squareMask_vote_mono_cutoff {z₁ z₂ u t p : ℕ} {L : ℝ} {y : ℕ → ℝ}
    (hz : z₁ ≤ z₂) (hzt : z₂ ≤ t) (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t) (hnlo : t < p + 2)
    (hn : p + 2 ≤ t * t * t)
    (hnL : L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : 0 ≤ y p ∧ y p ≤ 1) :
    logVote z₁ u L (squareMask y) p ≤ logVote z₂ u L (squareMask y) p := by
  by_cases hk : hits z₂ p = 0
  · simp [logVote, hk, screen_survival hz hk]
  · have hc : ¬ (p + 2).Prime := fun hp => hk (hits_zero (hzt.trans_lt hnlo) hp)
    have h := squareMask_vote_le_primeBit (z := z₁) ht hu hL htL hn hnL hy
    simpa [logVote, hk, primeBit, hc] using h

theorem squareMaskedSigned_mono_cutoff {x : ℝ} {z₁ z₂ u t : ℕ} {L : ℝ} {y : ℕ → ℝ}
    (hz : z₁ ≤ z₂) (hzt : z₂ ≤ t) (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, t < p + 2 ∧ p + 2 ≤ t * t * t)
    (hnL : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    squareMaskedSigned x z₁ u L y ≤ squareMaskedSigned x z₂ u L y := by
  rw [← squareMaskedSigned_credit, ← squareMaskedSigned_credit]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun p hp => squareMask_vote_mono_cutoff hz hzt ht hu hL htL
    (hn p hp).1 (hn p hp).2 (hnL p hp) (hy p hp)

/-- No outer sieve cutoff improves on the cube-root cutoff under these size
conditions. At that cutoff the statistic is exactly twice the weighted twins. -/
theorem squareMaskedSigned_le_cube_cutoff {x : ℝ} {z u t : ℕ} {L : ℝ} {y : ℕ → ℝ}
    (ht : 2 ≤ t) (hu : 0 < u) (htu : t ≤ u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, u < p + 2 ∧ p + 2 ≤ t * t * t)
    (hnL : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    squareMaskedSigned x z u L y ≤ squareMaskedSigned x t u L y := by
  rw [← squareMaskedSigned_credit, ← squareMaskedSigned_credit]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro p hp
  rw [squareMask_logVote_cube_exact y htu (hn p hp).1 (hn p hp).2]
  by_cases hprime : (p + 2).Prime
  · rw [if_pos hprime]
    by_cases hk : hits z p = 0
    · rw [logVote, if_pos hk, logReading_prime (squareMask y) (hn p hp).1 hprime,
        squareMask_prime y hprime, moebius_apply_prime hprime]
      push_cast
      linarith
    · simpa [logVote, hk] using (hy p hp).1
  · rw [if_neg hprime]
    simpa [primeBit, hprime] using
      squareMask_vote_le_primeBit (z := z) ht hu hL htL (hn p hp).2 (hnL p hp) (hy p hp)

/-- For fixed charge cutoff, increasing a positive normalization improves every
masked signed vote. Admissible upper endpoints still depend on the size bound. -/
theorem squareMask_vote_mono_height {z u p : ℕ} {L₁ L₂ : ℝ} {y : ℕ → ℝ}
    (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) (hy : 0 ≤ y p ∧ y p ≤ 1) :
    logVote z u L₁ (squareMask y) p ≤ logVote z u L₂ (squareMask y) p := by
  have hdiv := div_le_div_of_nonneg_left (charge_nonneg u (p + 2)) hL₁ hL
  have hmu : 0 ≤ 1 - (μ (p + 2) : ℝ) := by
    rcases moebius_eq_or (p + 2) with h | h | h <;> norm_num [h]
  by_cases hk : hits z p = 0
  · simp only [logVote, hk, if_true, logReading]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) (squareMask_bounds hy).1) hmu
  · simp [logVote, hk]

theorem squareMaskedSigned_mono_height {x : ℝ} {z u : ℕ} {L₁ L₂ : ℝ} {y : ℕ → ℝ}
    (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    squareMaskedSigned x z u L₁ y ≤ squareMaskedSigned x z u L₂ y := by
  rw [← squareMaskedSigned_credit, ← squareMaskedSigned_credit]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun p hp => squareMask_vote_mono_height hL₁ hL (hy p hp)

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_mono_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_mono_cutoff

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_le_cube_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_le_cube_cutoff

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_mono_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_mono_height

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
