/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSignedRough
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A perfect-square partner mask for the logarithmic twin vote

Source: the user's square-only masking argument, applied to the exact
square correction at commit d0e5010bfb0efd54a34f72998e845408850cd3ca.
The imported `logVote_excess_pure_square` is the row-level consequence of
that correction in the cubic range. No analytic estimate, RH hypothesis,
or simplicity hypothesis is used here. Frequent positivity remains an
explicit arithmetic input to `twins_of_squareMasked_positive`.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

/-- Delete a row exactly when its shifted partner is a perfect square.
This is weaker than a squarefree-partner restriction. -/
def squareMask (y : ℕ → ℝ) (p : ℕ) : ℝ := by
  classical
  exact if ∃ a : ℕ, p + 2 = a * a then 0 else y p

theorem squareMask_bounds {y : ℕ → ℝ} {p : ℕ}
    (hy : 0 ≤ y p ∧ y p ≤ 1) :
    0 ≤ squareMask y p ∧ squareMask y p ≤ 1 := by
  classical
  by_cases hs : ∃ a : ℕ, p + 2 = a * a
  · simp [squareMask, hs]
  · simpa [squareMask, hs] using hy

theorem prime_partner_not_square {p : ℕ} (hp : (p + 2).Prime) :
    ¬ ∃ a : ℕ, p + 2 = a * a := by
  rintro ⟨a, ha⟩
  have had : a ∣ p + 2 := ⟨a, ha⟩
  rcases hp.eq_one_or_self_of_dvd a had with h | h
  · rw [h] at ha
    omega
  · have htwo := hp.two_le
    nlinarith

/-- In particular, the mask deletes no genuine twin. -/
theorem squareMask_prime (y : ℕ → ℝ) {p : ℕ} (hp : (p + 2).Prime) :
    squareMask y p = y p := by
  classical
  simp [squareMask, prime_partner_not_square hp]

/-- Multiplication by the square mask commutes with the complete signed vote. -/
theorem logVote_squareMask (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) (p : ℕ) :
    logVote z u L (squareMask y) p = squareMask (logVote z u L y) p := by
  classical
  by_cases hs : ∃ a : ℕ, p + 2 = a * a <;>
    simp [squareMask, hs, logVote, logReading]

theorem squareMask_logVote_prime {z u p : ℕ} {L : ℝ} (y : ℕ → ℝ)
    (hz : z < p + 2) (hu : u < p + 2) (hp : (p + 2).Prime) :
    logVote z u L (squareMask y) p = y p := by
  rw [logVote, if_pos (hits_zero hz hp),
    logReading_prime (squareMask y) hu hp, squareMask_prime y hp,
    moebius_apply_prime hp]
  push_cast
  ring

/-- Every positive unmasked excess is a pure prime square in the cubic range;
the mask therefore makes the excess exactly zero, including on prime rows. -/
theorem squareMask_excess_zero {z u t p : ℕ} {L : ℝ} {y : ℕ → ℝ}
    (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : p + 2 ≤ t * t * t)
    (hnL : L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : 0 ≤ y p ∧ y p ≤ 1) :
    excess (logVote z u L (squareMask y)) p = 0 := by
  classical
  apply le_antisymm ?_ (le_max_right _ _)
  by_contra! he
  obtain ⟨q, _, _, heq⟩ := logVote_excess_pure_square ht hu hL htL hn hnL
    (squareMask_bounds hy) he
  have hs : ∃ a : ℕ, p + 2 = a * a := ⟨q, heq⟩
  have hz : logVote z u L (squareMask y) p = 0 := by
    simp [logVote, logReading, squareMask, hs]
  have hb : 0 ≤ primeBit (p + 2) := by
    unfold primeBit
    split <;> norm_num
  change 0 < max (logVote z u L (squareMask y) p - primeBit (p + 2)) 0 at he
  rw [hz, max_eq_right (sub_nonpos.mpr hb)] at he
  exact (lt_irrefl _ he)

theorem squareMask_vote_le_primeBit {z u t p : ℕ} {L : ℝ} {y : ℕ → ℝ}
    (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : p + 2 ≤ t * t * t)
    (hnL : L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : 0 ≤ y p ∧ y p ≤ 1) :
    logVote z u L (squareMask y) p ≤ primeBit (p + 2) := by
  have he := squareMask_excess_zero (z := z) ht hu hL htL hn hnL hy
  have h := le_max_left (logVote z u L (squareMask y) p - primeBit (p + 2)) 0
  change excess (logVote z u L (squareMask y)) p = 0 at he
  change logVote z u L (squareMask y) p - primeBit (p + 2) ≤
    excess (logVote z u L (squareMask y)) p at h
  rw [he] at h
  linarith only [h]

/-- At the cubic threshold, the committed truncated square correction is exact.
The row-level square classification shows that only its pure-square payments
can be positive. -/
theorem logVote_cost_cubic_exact {x : ℝ} {z u t B : ℕ} {L : ℝ} {y : ℕ → ℝ}
    (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t) (hB : t * t * t ≤ B * B)
    (hn : ∀ p ∈ primeRows x,
      p + 2 ≤ t * t * t ∧ L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    2 * L * cost x (logVote z u L y) = squareDebit x z u B t L y := by
  have h := logVote_cost_truncated (z := z) (D := t) (M := t * t * t)
    ht le_rfl hu hL htL hB hn hy
  exact sub_eq_zero.mp (h.2.2 le_rfl)

/-- Complete elimination of the positive leakage allowance. -/
theorem squareMask_cost_zero {x : ℝ} {z u t : ℕ} {L : ℝ} {y : ℕ → ℝ}
    (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ t * t * t)
    (hnL : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (logVote z u L (squareMask y)) = 0 := by
  unfold cost
  exact sum_eq_zero fun p hp =>
    squareMask_excess_zero ht hu hL htL (hn p hp) (hnL p hp) (hy p hp)

/-- The signed statistic, with the square mask applied before the log reading. -/
def squareMaskedSigned (x : ℝ) (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) : ℝ :=
  signedRough x z (logReading u L (squareMask y))

theorem squareMaskedSigned_credit (x : ℝ) (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) :
    2 * credit x (logVote z u L (squareMask y)) = squareMaskedSigned x z u L y :=
  logVote_credit x z u L (squareMask y)

/-- No term is replaced by an absolute value or an unsigned upper bound. -/
theorem squareMaskedSigned_expansion (x : ℝ) (z u : ℕ) (L : ℝ) (y : ℕ → ℝ) :
    squareMaskedSigned x z u L y = signedRough x z (squareMask y) -
      ∑ q ∈ band 1 u, (Real.log u - Real.log q) / L *
        signedRough x z (fun p => if q ∣ p + 2 then squareMask y p else 0) :=
  signed_log_expansion x z u L (squareMask y)

/-- A positive masked signed statistic forces a genuine twin in the block.
The prime-preservation size conditions are unnecessary for this implication. -/
theorem squareMaskedSigned_le_block {x : ℝ} {z u t : ℕ} {L : ℝ} {y : ℕ → ℝ}
    (hx : 0 ≤ x) (ht : 2 ≤ t) (hu : 0 < u) (hL : 0 < L)
    (htL : L ≤ Real.log u - Real.log t)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ t * t * t)
    (hnL : ∀ p ∈ primeRows x, L ≤ 3 * Real.log u - Real.log (p + 2 : ℕ))
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    squareMaskedSigned x z u L y ≤ 2 * (twins (2*x) - twins x) := by
  rw [← squareMaskedSigned_credit]
  have h := surplus_le_block hx (logVote z u L (squareMask y))
  rw [squareMask_cost_zero ht hu hL htL hn hnL hy, sub_zero] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Conditional research reduction: positivity is an independent input. -/
theorem twins_of_squareMasked_positive (y : ℝ → ℕ → ℝ)
    (z u t : ℝ → ℕ) (L : ℝ → ℝ)
    (h : ∃ᶠ x in atTop,
      2 ≤ t x ∧ 0 < u x ∧ 0 < L x ∧
      L x ≤ Real.log (u x) - Real.log (t x) ∧
      (∀ p ∈ primeRows x, p + 2 ≤ t x * t x * t x) ∧
      (∀ p ∈ primeRows x, L x ≤ 3 * Real.log (u x) - Real.log (p + 2 : ℕ)) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧
      0 < squareMaskedSigned x (z x) (u x) (L x) (y x)) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply frequent_surplus (fun x => logVote (z x) (u x) (L x) (squareMask (y x)))
  apply h.mono
  rintro x ⟨ht, hu, hL, htL, hn, hnL, hy, hpos⟩
  rw [squareMask_cost_zero ht hu hL htL hn hnL hy]
  rw [← squareMaskedSigned_credit] at hpos
  linarith only [hpos]

/-- The user's integer-power choice satisfies all zero-leakage conditions. -/
theorem sixth_power_squareMask_cost_zero {x : ℝ} {z m : ℕ} {y : ℕ → ℝ}
    (hm : 2 ≤ m)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ m ^ 6)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (logVote z (m ^ 3) (Real.log m) (squareMask y)) = 0 := by
  have hm0 : 0 < m := by omega
  have hmR : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hl := Real.log_pos hmR
  have h2 : Real.log (↑(m ^ 2) : ℝ) = 2 * Real.log m := by
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have h3 : Real.log (↑(m ^ 3) : ℝ) = 3 * Real.log m := by
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have h6 : Real.log (↑(m ^ 6) : ℝ) = 6 * Real.log m := by
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  apply squareMask_cost_zero (t := m ^ 2) (by nlinarith) (by positivity) hl
  · rw [h3, h2]
    linarith
  · intro p hp
    exact (hn p hp).trans_eq (by ring)
  · intro p hp
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < p + 2))
      (Nat.cast_le.mpr (hn p hp))
    rw [h6] at hlog
    rw [h3]
    linarith only [hl, hlog]
  · exact hy

private theorem square_of_zero_moebius_rough {t p : ℕ}
    (hn : p + 2 ≤ t * t * t) (hk : hits t p = 0) (hm : μ (p + 2) = 0) :
    ∃ a : ℕ, p + 2 = a * a := by
  have hs : ¬ Squarefree (p + 2) := fun h => moebius_ne_zero_iff_squarefree.mpr h hm
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨q, hq, hd⟩ := hs
  have large (a : ℕ) (ha : a.Prime) (had : a ∣ p + 2) : t < a := by
    by_contra! h
    have hh : 0 < hits t p := card_pos.mpr ⟨a, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨ha.two_le, h⟩, ha, had⟩⟩
    omega
  have htq := large q hq ((dvd_mul_right q q).trans hd)
  obtain ⟨k, he⟩ := hd
  by_cases h1 : k = 1
  · exact ⟨q, by simpa [h1] using he⟩
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at he; omega
  have hkp : k.minFac.Prime := Nat.minFac_prime h1
  have hkd : k ∣ p + 2 := by rw [he]; exact dvd_mul_left _ _
  have htk := (large _ hkp ((Nat.minFac_dvd k).trans hkd)).trans_le
    (Nat.le_of_dvd (by omega : 0 < k) (Nat.minFac_dvd k))
  have hgt : t * t * t < q * q * k := lt_of_le_of_lt
    (Nat.mul_le_mul_right t (Nat.mul_le_mul htq.le htq.le))
    (Nat.mul_lt_mul_of_pos_left htk (Nat.mul_pos hq.pos hq.pos))
  omega

/-- At the cube-root sieve cutoff the masked vote is exactly the weighted
twin indicator. This is an identity, not an independent positivity estimate. -/
theorem squareMask_logVote_cube_exact {t u p : ℕ} {L : ℝ} (y : ℕ → ℝ)
    (htu : t ≤ u) (hu : u < p + 2) (hn : p + 2 ≤ t * t * t) :
    logVote t u L (squareMask y) p = if (p + 2).Prime then y p else 0 := by
  classical
  by_cases hp : (p + 2).Prime
  · rw [if_pos hp]
    exact squareMask_logVote_prime y (htu.trans_lt hu) hu hp
  rw [if_neg hp]
  by_cases hk : hits t p = 0
  · rcases moebius_eq_or (p + 2) with hm | hm | hm
    · have hs := square_of_zero_moebius_rough hn hk hm
      simp [logVote, logReading, squareMask, hs]
    · simp [logVote, hk, hm]
    · have hh := hits_pos (z := t) (hn.trans_eq (by ring)) hp hm
      omega
  · simp [logVote, hk]

theorem squareMaskedSigned_cube_exact {x : ℝ} {t u : ℕ} {L : ℝ} (y : ℕ → ℝ)
    (htu : t ≤ u)
    (hn : ∀ p ∈ primeRows x, u < p + 2 ∧ p + 2 ≤ t * t * t) :
    squareMaskedSigned x t u L y =
      2 * ∑ p ∈ primeRows x, if (p + 2).Prime then y p else 0 := by
  rw [← squareMaskedSigned_credit, credit]
  congr 1
  apply sum_congr rfl
  intro p hp
  exact squareMask_logVote_cube_exact y htu (hn p hp).1 (hn p hp).2

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.factorCharge_deficit_rough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms factorCharge_deficit_rough

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_excess_pure_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_excess_pure_square

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.logVote_cost_cubic_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logVote_cost_cubic_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMask_cost_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMask_cost_zero

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.sixth_power_squareMask_cost_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sixth_power_squareMask_cost_zero

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_expansion

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.twins_of_squareMasked_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twins_of_squareMasked_positive

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.squareMaskedSigned_cube_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms squareMaskedSigned_cube_exact

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
