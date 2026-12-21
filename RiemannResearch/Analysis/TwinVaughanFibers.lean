/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.OneSidedTwin
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Shift two on rough composite partners
A finite identity for arbitrary cutoffs and the one-sided transfer.
The split follows Vaughan’s identity as in Tao, 254A Notes 3, Lemma 18 (32),
https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/
The analytic estimates for sums of the two terms are separate inputs.
-/

noncomputable section
open Finset ArithmeticFunction
namespace RiemannResearch.Analysis.OneOrdinate.RoughVaughan

abbrev AF := ArithmeticFunction ℝ

def cut (B : ℕ) (f : AF) : AF :=
  ⟨fun n => if n ≤ B then f n else 0, by simp [ArithmeticFunction.map_zero]⟩

def shortPart (A B : ℕ) : AF :=
  cut A (moebius : AF) * ArithmeticFunction.log -
  (cut A (moebius : AF) * cut B vonMangoldt) * (zeta : AF)

def coeff (A : ℕ) : AF := 1 - cut A (moebius : AF) * (zeta : AF)

def tail (A B : ℕ) : AF := coeff A * (vonMangoldt - cut B vonMangoldt)

theorem coeff_eq (A : ℕ) :
    coeff A = ((moebius : AF) - cut A (moebius : AF)) * (zeta : AF) := by
  rw [coeff, sub_mul, coe_moebius_mul_coe_zeta]

theorem coeff_zero {A d : ℕ} (hd : d ≤ A) : coeff A d = 0 := by
  rw [coeff_eq, coe_mul_zeta_apply]
  refine sum_eq_zero fun i hi => ?_
  have hiA := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2)
    (Nat.mem_divisors.mp hi).1).trans hd
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  change (moebius : AF) i + -(if i ≤ A then (moebius : AF) i else 0) = 0
  rw [if_pos hiA, add_neg_cancel]

theorem split_exact (A B : ℕ) :
    vonMangoldt = cut B vonMangoldt + shortPart A B + tail A B := by
  unfold shortPart tail coeff
  rw [← vonMangoldt_mul_zeta]
  ring

theorem split_at {n A B : ℕ} (hn : B < n) :
    vonMangoldt n = shortPart A B n + tail A B n := by
  have h := congrArg (fun f : AF => f n) (split_exact A B)
  have hz : cut B vonMangoldt n = 0 := by
    change (if n ≤ B then vonMangoldt n else 0) = 0
    exact if_neg (not_le.mpr hn)
  change vonMangoldt n = (cut B vonMangoldt + shortPart A B + tail A B) n at h
  simpa only [ArithmeticFunction.add_apply, hz, zero_add] using h

theorem shifted_exact (s : Finset ℕ) (A B : ℕ) (hs : ∀ n ∈ s, B < n - 2) :
    (∑ n ∈ s, vonMangoldt (n - 2)) =
      (∑ n ∈ s, shortPart A B (n - 2)) + ∑ n ∈ s, tail A B (n - 2) := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun n hn => split_at (hs n hn)

/-- Moving the two cutoffs transfers the exact difference to the short terms. -/
theorem tail_difference (s : Finset ℕ) (A B C D : ℕ)
    (hs : ∀ n ∈ s, B < n - 2) (ht : ∀ n ∈ s, D < n - 2) :
    (∑ n ∈ s, tail A B (n - 2)) - (∑ n ∈ s, tail C D (n - 2)) =
      (∑ n ∈ s, shortPart C D (n - 2)) - (∑ n ∈ s, shortPart A B (n - 2)) := by
  linarith only [shifted_exact s A B hs, shifted_exact s C D ht]

/-- Logarithmic weight of divisors above the cutoff. Prime powers are included. -/
def largeWeight (D n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if D < d then vonMangoldt d else 0

def allTail (s : Finset ℕ) (A B D : ℕ) : ℝ :=
  ∑ n ∈ s, largeWeight D n * tail A B (n - 2)

def compositeTail (s : Finset ℕ) (A B D : ℕ) : ℝ :=
  ∑ n ∈ s, if n.Prime then 0 else largeWeight D n * tail A B (n - 2)

def primeShort (s : Finset ℕ) (A B D : ℕ) : ℝ :=
  ∑ n ∈ s, if n.Prime then largeWeight D n * shortPart A B (n - 2) else 0

def primeMass (s : Finset ℕ) (D : ℕ) : ℝ :=
  ∑ n ∈ s, if n.Prime then largeWeight D n * vonMangoldt (n - 2) else 0

/-- Exact signed identity. The prime mass still includes proper powers at n-2. -/
theorem large_balance (s : Finset ℕ) (A B D : ℕ) (hs : ∀ n ∈ s, B < n - 2) :
    compositeTail s A B D + primeMass s D = allTail s A B D + primeShort s A B D := by
  unfold compositeTail primeMass allTail primeShort
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  by_cases hp : n.Prime
  · rw [if_pos hp, if_pos hp, if_pos hp, zero_add, split_at (A := A) (hs n hn),
      mul_add, add_comm]
  · simp only [if_neg hp, add_zero]

/-- Exact change across two screens containing the same prime partners. -/
theorem screen_difference (s t : Finset ℕ) (A B D : ℕ)
    (hs : ∀ n ∈ s, B < n - 2) (ht : ∀ n ∈ t, B < n - 2)
    (hp : s.filter Nat.Prime = t.filter Nat.Prime) :
    compositeTail s A B D - compositeTail t A B D =
      allTail s A B D - allTail t A B D := by
  have hm : primeMass s D = primeMass t D := by
    unfold primeMass
    rw [← sum_filter, ← sum_filter, hp]
  have hv : primeShort s A B D = primeShort t A B D := by
    unfold primeShort
    rw [← sum_filter, ← sum_filter, hp]
  linarith only [large_balance s A B D hs, large_balance t A B D ht, hm, hv]

def powerError (s : Finset ℕ) (D : ℕ) : ℝ :=
  ∑ n ∈ s, if n.Prime ∧ ¬ (n - 2).Prime then
    largeWeight D n * vonMangoldt (n - 2) else 0

/-- A strict signed saving larger than the error budget forces a pair. -/
theorem pair_of_saving (s : Finset ℕ) (A B D : ℕ) (hs : ∀ n ∈ s, B < n - 2)
    {M E : ℝ} (hv : M - E ≤ primeShort s A B D) (hw : -E ≤ allTail s A B D)
    (he : powerError s D ≤ E) (hc : compositeTail s A B D < M - 3 * E) :
    ∃ n ∈ s, n.Prime ∧ (n - 2).Prime := by
  by_contra h
  have hm : primeMass s D = powerError s D := by
    unfold primeMass powerError
    refine sum_congr rfl fun n hn => ?_
    by_cases hp : n.Prime
    · have hn' : ¬ (n - 2).Prime := fun hq => h ⟨n, hn, hp, hq⟩
      simp only [if_pos hp, if_pos (And.intro hp hn')]
    · simp [hp]
  linarith only [large_balance s A B D hs, hm, hv, hw, he, hc]

/-- Partition composite partners by a key such as their full smooth part.
The multiplier may be chosen after seeing the signed fiber sums. -/
theorem fiber_test (s u : Finset ℕ) (A B D : ℕ) (key : ℕ → ℕ)
    (hu : ∀ n ∈ s, key n ∈ u) (f : ℕ → ℝ) :
    (∑ h ∈ u, f h * compositeTail (s.filter fun n => key n = h) A B D) =
    ∑ n ∈ s, f (key n) * (if n.Prime then 0 else largeWeight D n * tail A B (n - 2)) := by
  unfold compositeTail
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  simp [hu n hn]

/-- An upper bound for all signed tests gives simultaneous absolute
control of every nonunit fiber. -/
theorem nonunit_variation (s u : Finset ℕ) (A B D : ℕ) (key : ℕ → ℕ)
    (hu : ∀ n ∈ s, key n ∈ u) {E : ℝ}
    (ht : ∀ f : ℕ → ℝ, f 1 = 0 → (∀ h, |f h| ≤ 1) →
      (∑ n ∈ s, f (key n) * (if n.Prime then 0 else largeWeight D n * tail A B (n - 2))) ≤ E) :
    (∑ h ∈ u.erase 1, |compositeTail (s.filter fun n => key n = h) A B D|) ≤ E := by
  let w := fun h => compositeTail (s.filter fun n => key n = h) A B D
  let f : ℕ → ℝ := fun h => if h = 1 then 0 else if 0 ≤ w h then 1 else -1
  have hf : ∀ h, |f h| ≤ 1 := by
    intro h
    by_cases h1 : h = 1
    · simp [f, h1]
    · by_cases hw : 0 ≤ w h <;> simp [f, h1, hw]
  have htest := ht f (by simp [f]) hf
  rw [← fiber_test s u A B D key hu f] at htest
  change (∑ h ∈ u, f h * w h) ≤ E at htest
  have heq : (∑ h ∈ u.erase 1, |w h|) = ∑ h ∈ u, f h * w h := by
    have herase : u.erase 1 = u.filter (fun h => h ≠ 1) := by
      ext h
      simp [and_comm]
    rw [herase, sum_filter]
    refine sum_congr rfl fun h _ => ?_
    by_cases h1 : h = 1
    · simp [f, h1]
    · by_cases hw : 0 ≤ w h
      · simp [f, h1, hw, abs_of_nonneg hw]
      · simp [f, h1, hw, abs_of_neg (lt_of_not_ge hw)]
  exact heq.le.trans htest

/-- The unit fiber cap remains a separate arithmetic obligation. -/
theorem pair_of_unit_fiber (s u : Finset ℕ) (A B D : ℕ) (key : ℕ → ℕ)
    (hu : ∀ n ∈ s, key n ∈ u) (h1 : 1 ∈ u) (hs : ∀ n ∈ s, B < n - 2)
    {M E : ℝ} (hv : M - E ≤ primeShort s A B D) (hw : -E ≤ allTail s A B D)
    (he : powerError s D ≤ E)
    (ht : (∑ h ∈ u.erase 1, |compositeTail (s.filter fun n => key n = h) A B D|) ≤ E)
    (hc : compositeTail (s.filter fun n => key n = 1) A B D < M - 4 * E) :
    ∃ n ∈ s, n.Prime ∧ (n - 2).Prime := by
  apply pair_of_saving s A B D hs hv hw he
  let w := fun h => compositeTail (s.filter fun n => key n = h) A B D
  have hsum : (∑ h ∈ u, w h) = compositeTail s A B D := by
    simpa only [one_mul, w, compositeTail] using fiber_test s u A B D key hu (fun _ => 1)
  have hb : (∑ h ∈ u.erase 1, w h) ≤ E :=
    (sum_le_sum fun h _ => le_abs_self (w h)).trans ht
  rw [← hsum, ← sum_erase_add _ _ h1]
  change w 1 < M - 4 * E at hc
  linarith only [hb, hc]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coeff_eq

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.coeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coeff_zero

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.split_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms split_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.split_at' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms split_at

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.shifted_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shifted_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.tail_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tail_difference

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.large_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms large_balance

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.screen_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms screen_difference

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.pair_of_saving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_of_saving

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.fiber_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fiber_test

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.nonunit_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonunit_variation

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.pair_of_unit_fiber' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_of_unit_fiber

private theorem cut_mul_on_rough (f g : AF) {m z : ℕ}
    (hm : m ≠ 0) (hz : 1 ≤ z) (hr : ∀ d : ℕ, d ∣ m → d ≤ z → d = 1) :
    (cut z f * g) m = f 1 * g m := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (1, m)]
  · simp [cut, hz]
  · intro a ha hne
    obtain ⟨i,j⟩ := a
    have hij : i * j = m := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have hi : ¬ i ≤ z := by
      intro hiz
      have hi1 := hr i ⟨j, hij.symm⟩ hiz
      subst i
      simp only [one_mul] at hij
      exact hne (by simp [hij])
    simp [cut, hi]
  · simp [Nat.mem_divisorsAntidiagonal, hm]

/-- On a lower partner with no nonunit divisor at most z, the short
Vaughan term is exactly its logarithm. -/
theorem shortPart_on_rough {m z : ℕ} (hm : m ≠ 0) (hz : 1 ≤ z)
    (hr : ∀ d : ℕ, d ∣ m → d ≤ z → d = 1) :
    shortPart z z m = Real.log m := by
  unfold shortPart
  rw [mul_assoc, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    cut_mul_on_rough _ _ hm hz hr, cut_mul_on_rough _ _ hm hz hr,
    cut_mul_on_rough _ _ hm hz hr]
  simp [ArithmeticFunction.log]

/-- This signed deficit vanishes on primes and is negative on rough
composite lower partners. -/
theorem tail_on_rough {m z : ℕ} (hm : z < m) (hz : 1 ≤ z)
    (hr : ∀ d : ℕ, d ∣ m → d ≤ z → d = 1) :
    tail z z m = vonMangoldt m - Real.log m := by
  have hs := split_at (A := z) hm
  rw [shortPart_on_rough (by omega) hz hr] at hs
  linarith

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.shortPart_on_rough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shortPart_on_rough

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.tail_on_rough' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tail_on_rough

end RiemannResearch.Analysis.OneOrdinate.RoughVaughan
