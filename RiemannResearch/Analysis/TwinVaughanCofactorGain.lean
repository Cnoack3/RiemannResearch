/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinVaughanFibers
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith

/-!
# Removing cofactor ranges in the shift-two signed Vaughan sum

We retain every prime power in the sum. An arbitrary finite selection of
cofactors can be charged against its reciprocal mass and a positive excess.
The excess bound and the estimate for the complementary rows are separate
arithmetic inputs. For the sieve motivating the coefficient 3 + 1/1000 see
Tao, 254A Notes 4, Theorem 30 (36),
https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/
-/

noncomputable section
open Finset ArithmeticFunction
namespace RiemannResearch.Analysis.OneOrdinate.RoughVaughan

def cofactorRow (s : Finset ℕ) (A B D r : ℕ) : ℝ :=
  ∑ n ∈ s, ∑ d ∈ n.divisors, if n / d = r then
    (if n.Prime then 0 else
      (if D < d then vonMangoldt d else 0) * tail A B (n - 2)) else 0

/-- An envelope for all quotients is enough. No uniqueness of a large prime
factor is assumed. -/
theorem sum_cofactorRow (s u : Finset ℕ) (A B D : ℕ)
    (hu : ∀ n ∈ s, ∀ d ∈ n.divisors, n / d ∈ u) :
    (∑ r ∈ u, cofactorRow s A B D r) = compositeTail s A B D := by
  unfold cofactorRow compositeTail
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm]
  have h : ∀ d ∈ n.divisors, n / d ∈ u := hu n hn
  by_cases hp : n.Prime
  · simp [hp]
  · rw [if_neg hp, largeWeight, sum_mul]
    refine sum_congr rfl fun d hd => ?_
    simp [hp, h d hd]

def reciprocalMass (v : Finset ℕ) : ℝ := ∑ r ∈ v, (1 : ℝ) / r

/-- Charge the selected cofactors to factor pairs. The second coordinate
can run through a different set for each first coordinate. -/
theorem mass_le_pairs (v : Finset ℕ) (boxes : Finset (ℕ × ℕ))
    (pick : ℕ → ℕ × ℕ) (hb : ∀ r ∈ v, pick r ∈ boxes)
    (hm : ∀ r ∈ v, (pick r).1 * (pick r).2 = r) :
    reciprocalMass v ≤ ∑ a ∈ boxes, (1 : ℝ) / ↑(a.1 * a.2) := by
  have hi : Set.InjOn pick (↑v : Set ℕ) := by
    intro r hr t ht he
    exact (hm r hr).symm.trans (by rw [he, hm t ht])
  have hs : v.image pick ⊆ boxes := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    exact hb r hr
  calc
    reciprocalMass v = ∑ a ∈ v.image pick, (1 : ℝ) / ↑(a.1 * a.2) := by
      rw [sum_image hi]
      exact sum_congr rfl fun r hr => by rw [hm r hr]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun a _ _ =>
      div_nonneg zero_le_one (Nat.cast_nonneg _))

def excessCharge (v : Finset ℕ) (J : ℕ → ℝ) (K : ℝ) : ℝ :=
  ∑ r ∈ v, max (J r - K * (1 / (r : ℝ))) 0

theorem selected_cap (v : Finset ℕ) (J : ℕ → ℝ) (K : ℝ) :
    (∑ r ∈ v, J r) ≤ K * reciprocalMass v + excessCharge v J K := by
  rw [reciprocalMass, excessCharge, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  linarith only [le_max_left (J r - K * (1 / (r : ℝ))) 0]

/-- Quantitative margin with all prime powers of the lower partner
subtracted. The complement cap is an explicit arithmetic input. -/
theorem mass_of_cofactor_cut (s u v : Finset ℕ) (A B D : ℕ)
    (hu : ∀ n ∈ s, ∀ d ∈ n.divisors, n / d ∈ u) (hv : v ⊆ u)
    (hs : ∀ n ∈ s, B < n - 2) {M E : ℝ}
    (hM : 0 < M) (hE : E ≤ M / 10000)
    (hp : M - E ≤ primeShort s A B D) (ha : -E ≤ allTail s A B D)
    (he : powerError s D ≤ E) (hm : reciprocalMass v ≤ 221 / 1000)
    (hx : excessCharge v (cofactorRow s A B D) (3001 / 1000 * M) ≤ E)
    (hc : (∑ r ∈ u \ v, cofactorRow s A B D r) ≤ M / 3 + E) :
    (29 / 10000 : ℝ) * M ≤ primeMass s D - powerError s D := by
  have hbal := large_balance s A B D hs
  rw [← sum_cofactorRow s u A B D hu, ← sum_sdiff hv] at hbal
  have hmass := mul_le_mul_of_nonneg_left hm hM.le
  have hcap := selected_cap v (cofactorRow s A B D) (3001 / 1000 * M)
  linarith only [hmass, hcap, hx, hc, hM, hE, hp, ha, he, hbal]

/-- The complementary signed sum may reach one third of the main term plus the error.
The analytic input on the selected rows concerns only positive excess. -/
theorem pair_of_cofactor_cut (s u v : Finset ℕ) (A B D : ℕ)
    (hu : ∀ n ∈ s, ∀ d ∈ n.divisors, n / d ∈ u) (hv : v ⊆ u)
    (hs : ∀ n ∈ s, B < n - 2) {M E : ℝ}
    (hM : 0 < M) (hE : E ≤ M / 10000)
    (hp : M - E ≤ primeShort s A B D) (ha : -E ≤ allTail s A B D)
    (he : powerError s D ≤ E) (hm : reciprocalMass v ≤ 221 / 1000)
    (hx : excessCharge v (cofactorRow s A B D) (3001 / 1000 * M) ≤ E)
    (hc : (∑ r ∈ u \ v, cofactorRow s A B D r) ≤ M / 3 + E) :
    ∃ n ∈ s, n.Prime ∧ (n - 2).Prime := by
  have hgain := mass_of_cofactor_cut s u v A B D hu hv hs hM hE hp ha he hm hx hc
  by_contra hn
  have heq : primeMass s D = powerError s D := by
    unfold primeMass powerError
    refine sum_congr rfl fun n h => ?_
    by_cases hprime : n.Prime
    · have hn' : ¬ (n - 2).Prime := fun hq => hn ⟨n, h, hprime, hq⟩
      simp [hprime, hn']
    · simp [hprime]
  linarith only [hgain, hM, heq]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.mass_of_cofactor_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mass_of_cofactor_cut

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.sum_cofactorRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_cofactorRow

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.mass_le_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mass_le_pairs

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.selected_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selected_cap

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.pair_of_cofactor_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pair_of_cofactor_cut

/-- Select any set of quotients, keeping the sign of the Vaughan tail. -/
theorem cofactor_selection (s v : Finset ℕ) (A B D : ℕ) :
    (∑ r ∈ v, cofactorRow s A B D r) =
      ∑ n ∈ s, ∑ d ∈ n.divisors, if n / d ∈ v then
        (if n.Prime then 0 else
          (if D < d then vonMangoldt d else 0) * tail A B (n - 2)) else 0 := by
  unfold cofactorRow
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  simp

/-- Removing nonprime divisor legs costs at most their Mangoldt weight times
the absolute shifted tail, even when the quotient selection depends on the data. -/
theorem cofactor_prime_leg_error (s v : Finset ℕ) (A B D : ℕ) :
    |(∑ r ∈ v, cofactorRow s A B D r) -
      ∑ n ∈ s, ∑ d ∈ n.divisors,
        if n / d ∈ v ∧ ¬ n.Prime ∧ D < d ∧ d.Prime then
          vonMangoldt d * tail A B (n - 2) else 0| ≤
    ∑ n ∈ s, ∑ d ∈ n.divisors, if D < d ∧ ¬ d.Prime then
      vonMangoldt d * |tail A B (n - 2)| else 0 := by
  rw [cofactor_selection, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  by_cases hv : n / d ∈ v <;> by_cases hn : n.Prime <;>
    by_cases hd : D < d <;> by_cases hp : d.Prime <;>
    simp [hv, hn, hd, hp, abs_mul, abs_of_nonneg (vonMangoldt_nonneg (n := d)),
      mul_nonneg vonMangoldt_nonneg (abs_nonneg _)]

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.cofactor_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofactor_selection

/--
info: 'RiemannResearch.Analysis.OneOrdinate.RoughVaughan.cofactor_prime_leg_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cofactor_prime_leg_error

end RiemannResearch.Analysis.OneOrdinate.RoughVaughan
