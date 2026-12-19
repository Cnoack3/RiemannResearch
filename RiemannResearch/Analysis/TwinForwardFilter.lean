/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinLocalSurplus
import RiemannResearch.Analysis.TwinMobiusThree
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.TwinWeightedLeakage
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Forward shifts on the cubic screen

Use the sign convention of FMZArcMargin.md, with only forward lags.
Delete cubic starts but keep every partner, including endpoint partners.
The second estimate samples an arbitrary approximation error on disjoint
translates. Neither estimate assumes a positive fixed-gap correlation.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {m p : ℕ} {D : Finset ℕ} {y k : ℕ → ℝ}

theorem cubic_start_composite (hp : p ∈ singleRows m) : ¬ (p + 2).Prime := by
  obtain ⟨a,ha,e⟩ := mem_image.mp (mem_filter.mp hp).2
  have ha2 := (mem_filter.mp ha).2.two_le
  have hlt : a < a * ((a+2) * (a+6)) := by
    have h := Nat.mul_le_mul_left a
      (Nat.mul_le_mul (show 2 ≤ a+2 by omega) (show 1 ≤ a+6 by omega))
    omega
  unfold cubicSix at e
  intro h
  have he : p + 2 = a * ((a+2) * (a+6)) := by omega
  have hd : a ∣ p + 2 := by rw [he]; exact dvd_mul_right _ _
  rcases h.eq_one_or_self_of_dvd a hd with h' | h' <;> omega

/-- The right factor may be an endpoint-truncated sequence. -/
def forwardSum (A D : Finset ℕ) (y k b : ℕ → ℝ) : ℝ :=
  ∑ p ∈ A, ∑ d ∈ D, y p * k d * b (p+d)

theorem forward_split (m : ℕ) (D : Finset ℕ) (y k b : ℕ → ℝ) :
    forwardSum (primeRows (cubeWindow m)) D y k b =
      forwardSum (outsideCubic m) D y k b + forwardSum (singleRows m) D y k b := by
  exact (sum_sdiff (show singleRows m ⊆ primeRows (cubeWindow m) from filter_subset _ _)
    (f := fun p => ∑ d ∈ D, y p * k d * b (p+d))).symm

/-- Exact coefficient of lag two, keeping the entire competing sum. -/
theorem forward_exact (hD : 2 ∈ D)
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1)
    (k b : ℕ → ℝ) (hb : ∀ p ∈ primeRows (cubeWindow m), b (p + 2) = primeBit (p + 2)) :
    forwardSum (outsideCubic m) D y k b =
      k 2 * (credit (cubeWindow m) y - cost (cubeWindow m) y) +
      forwardSum (outsideCubic m) (D.erase 2) y k b := by
  have hs : singleRows m ⊆ primeRows (cubeWindow m) := filter_subset _ _
  have hz : (∑ p ∈ singleRows m, y p * primeBit (p + 2)) = 0 := by
    apply sum_eq_zero
    intro p hp
    simp [primeBit, cubic_start_composite hp]
  have hu : (∑ p ∈ outsideCubic m, y p * primeBit (p + 2)) =
      credit (cubeWindow m) y - cost (cubeWindow m) y := by
    rw [screen_bit_sum _ _ hy]
    have hsplit : (∑ p ∈ outsideCubic m, y p * primeBit (p + 2)) +
        (∑ p ∈ singleRows m, y p * primeBit (p + 2)) =
        ∑ p ∈ primeRows (cubeWindow m), y p * primeBit (p + 2) := sum_sdiff hs
    rwa [hz, add_zero] at hsplit
  rw [← hu, mul_sum, forwardSum, forwardSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [← sum_erase_add _ _ hD, hb p (mem_sdiff.mp hp).1]
  ring

/-- Deleting starts improves the score and the surviving score is a
lower bound for scaled surplus. No sign condition on k 2 is needed. -/
theorem forward_sandwich (hD : 2 ∈ D)
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1)
    (hk : ∀ d ∈ D, d ≠ 2 → k d ≤ 0)
    (b : ℕ → ℝ) (hn : ∀ n, 0 ≤ b n)
    (hb : ∀ p ∈ primeRows (cubeWindow m), b (p + 2) = primeBit (p + 2)) :
    forwardSum (primeRows (cubeWindow m)) D y k b ≤ forwardSum (outsideCubic m) D y k b ∧
    forwardSum (outsideCubic m) D y k b ≤
      k 2 * (credit (cubeWindow m) y - cost (cubeWindow m) y) := by
  have neg (p : ℕ) (hp : p ∈ primeRows (cubeWindow m)) (d : ℕ) (hd : d ∈ D)
      (hne : d ≠ 2) : y p * k d * b (p+d) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hy p hp).1 (hk d hd hne)) (hn _)
  constructor
  · rw [forward_split]
    apply add_le_of_nonpos_right
    apply sum_nonpos
    intro p hp
    have h := (mem_filter.mp hp).1
    apply sum_nonpos
    intro d hd
    by_cases he : d = 2
    · subst d
      rw [hb p h, primeBit, if_neg (cubic_start_composite hp), mul_zero]
    exact neg p h d hd he
  · rw [forward_exact hD hy k b hb]
    apply add_le_of_nonpos_right
    apply sum_nonpos
    intro p hp
    apply sum_nonpos
    intro d hd
    exact neg p (mem_sdiff.mp hp).1 d (mem_erase.mp hd).2 (mem_erase.mp hd).1

/-- All sampled endpoints are distinct across cubic starts for short shifts. -/
theorem cubic_translate_inj (hd : ∀ d ∈ D, d ≤ 3 * m ^ 2) :
    Set.InjOn (fun u : ℕ × ℕ => u.1 + u.2) (↑(singleRows m ×ˢ D) : Set (ℕ × ℕ)) := by
  rintro ⟨p,d⟩ hu ⟨q,e⟩ hv he
  obtain ⟨hp,hpd⟩ := mem_product.mp hu
  obtain ⟨hq,hqe⟩ := mem_product.mp hv
  change p+d = q+e at he
  have hd₁ : d ≤ 3 * m ^ 2 := hd d hpd
  have hd₂ : e ≤ 3 * m ^ 2 := hd e hqe
  rcases lt_trichotomy p q with h | h | h
  · have := singleRows_gap hp hq h
    omega
  · exact Prod.ext h (by change d = e; omega)
  · have := singleRows_gap hq hp h
    omega

/-- Bound the change in the deletion correction by a single copy of
the endpoint error energy. No independence or uniform row bound. -/
theorem cubic_error_energy (hd : ∀ d ∈ D, d ≤ 3 * m ^ 2) (y k b g : ℕ → ℝ) :
    (forwardSum (singleRows m) D y k g - forwardSum (singleRows m) D y k b)^2 ≤
      ((∑ p ∈ singleRows m, y p ^ 2) * ∑ d ∈ D, k d ^ 2) *
      ∑ n ∈ (singleRows m ×ˢ D).image (fun u => u.1 + u.2), (g n - b n)^2 := by
  let A := singleRows m ×ˢ D
  let w := fun u : ℕ × ℕ => y u.1 * k u.2
  let r := fun u : ℕ × ℕ => g (u.1+u.2) - b (u.1+u.2)
  have he : forwardSum (singleRows m) D y k g - forwardSum (singleRows m) D y k b =
      ∑ u ∈ A, w u * r u := by
    simp only [A, w, r, sum_product, mul_sub, sum_sub_distrib, forwardSum]
  have hw : (∑ u ∈ A, (w u)^2) = (∑ p ∈ singleRows m, y p ^ 2) * ∑ d ∈ D, k d ^ 2 := by
    simp only [A, w, sum_product, mul_pow, sum_mul, mul_sum]
    exact sum_comm
  rw [he, ← hw, sum_image (cubic_translate_inj hd)]
  exact Finset.sum_mul_sq_le_sq_mul_sq A w r

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
