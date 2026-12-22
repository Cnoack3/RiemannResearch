/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TiltedPrimorial
import RiemannResearch.Analysis.TiltedSieve
import RiemannResearch.Analysis.TiltedPrimeOrdinate
import RiemannResearch.Analysis.CalibratedTwins
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Section 5 of the tilted catalog at the moving primorial

All three actual comparisons use the same sieve. The arithmetic hypotheses
concern only intersections through the truncation order. The rows already
include the varying logarithms and the division by the whole block length.
-/
noncomputable section
open Filter Finset
namespace RiemannResearch.Analysis.TiltedPrimorial
open TiltedPrimeOrdinate TiltedSieve CalibratedTwins

inductive Side where
  | left
  | right
  | both

def primes (X : ℕ) := (Icc 2 ⌊y X⌋₊).filter Nat.Prime

def bad (s : Side) (p n : ℕ) : ℝ :=
  match s with
  | .left => if Nat.Coprime (n+2) p then 0 else 1
  | .right => if Nat.Coprime n p then 0 else 1
  | .both => if Nat.Coprime n p ∧ Nat.Coprime (n+2) p then 0 else 1

def rows (s : Side) (X n : ℕ) : ℝ :=
  match s with
  | .left => primeWeight X n * (a X (n+2) * V X) / X
  | .right => (a X n * V X) * primeWeight X (n+2) / X
  | .both => (a X n * V X) * (a X (n+2) * V X) / X

def term (s : Side) (X : ℕ) : ℝ :=
  match s with
  | .left => corr X (primeWeight X) (g X)
  | .right => corr X (g X) (primeWeight X)
  | .both => corr X (g X) (g X)

def nu (p : ℕ) : ℝ := if p = 2 then 1 else 2

def density (s : Side) (p : ℕ) : ℝ :=
  match s with
  | .left | .right => (nu p - 1) / ((p:ℝ) - 1)
  | .both => nu p / p

def total (s : Side) (X : ℕ) : ℝ :=
  match s with
  | .left | .right => J X * V X
  | .both => J X * V X ^ 2

theorem survives (P : Finset ℕ) (s : Side) (n : ℕ) :
    (∏ p ∈ P, (1 - bad s p n)) = 1 - bad s (∏ p ∈ P, p) n := by
  induction P using Finset.induction_on with
  | empty => cases s <;> simp [bad]
  | @insert p P hp ih =>
    rw [prod_insert hp, ih, prod_insert hp]
    cases s <;> simp only [bad, Nat.coprime_mul_iff_right] <;>
      split_ifs <;> (first | (exfalso; tauto) | norm_num)

theorem actual_survivors (s : Side) {X : ℕ} (hx : 1 < X) :
    survivors (Ioc X (2 * X)) (bad s) (rows s X) (primes X) = term s X := by
  have he (n : ℕ) (hn : n ∈ Ioc X (2 * X)) : 1 < n := hx.trans (mem_Ioc.mp hn).1
  cases s <;> simp only [term, corr, sum_div, survivors] <;>
    refine sum_congr rfl fun n hn => ?_ <;>
    have ht := he n hn <;>
    have ht' : 1 < n+2 := by omega
  all_goals
    rw [survives, show (∏ p ∈ primes X, p) = W X from rfl]
    simp only [rows,bad,g,ht,ht',true_and,Nat.cast_add,Nat.cast_ofNat]
    split_ifs <;> first | (exfalso; tauto) | simp

theorem rows_nonneg (s : Side) {X n : ℕ} (hx : 1 < X) (hn : n ∈ Ioc X (2 * X)) :
    0 ≤ rows s X n := by
  have ht := hx.trans (mem_Ioc.mp hn).1
  have hl : 0 ≤ Real.log X := (Real.log_pos (by exact_mod_cast hx)).le
  have hl' : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast ht)).le
  have ht' : 1 < (n:ℝ) := by exact_mod_cast ht
  have hl'' : 0 ≤ Real.log ((n:ℝ)+2) := (Real.log_pos (by linarith)).le
  cases s <;> simp only [rows, primeWeight,indicator,a,V] <;> try split_ifs
  all_goals positivity

theorem density_bounds (s : Side) {X p : ℕ} (hp : p ∈ primes X) :
    0 ≤ density s p ∧ density s p ≤ 1 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have hp' : 0 < (p:ℝ) := by linarith
  have hd : 0 < (p:ℝ) - 1 := by linarith
  cases s <;> simp only [density,nu] <;> split <;> constructor
  all_goals first
    | apply div_nonneg <;> linarith
    | rw [div_le_one hd]; linarith
    | rw [div_le_one hp']; linarith

private theorem coprime_product {p : ℕ} (hp : p.Prime) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) (hn : p ∉ P) : Nat.Coprime p (∏ q ∈ P, q) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P h ih =>
    have hq := hP q (mem_insert_self _ _)
    rw [prod_insert h, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_primes hp hq).mpr (fun e => hn (by simp [e])),
      ih (fun r hr => hP r (mem_insert_of_mem hr)) (fun hh => hn (mem_insert_of_mem hh))⟩

theorem ratio_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((∏ p ∈ P, p : ℕ) : ℝ) / Nat.totient (∏ p ∈ P, p) =
      ∏ p ∈ P, ((p:ℝ) / ((p:ℝ)-1)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hQ : ∀ q ∈ P, q.Prime := fun q h => hP q (mem_insert_of_mem h)
    rw [prod_insert hn, prod_insert hn, Nat.totient_mul (coprime_product hp P hQ hn),
      Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_lt.le,
      Nat.cast_one, ← ih hQ, div_mul_div_comm]

def sigmaY (X : ℕ) := (V X)^2 * ∏ p ∈ primes X, (1 - density .both p)

theorem main_common (s : Side) (X : ℕ) :
    total s X * ∏ p ∈ primes X, (1 - density s p) = J X * sigmaY X := by
  have hv : V X = ∏ p ∈ primes X, ((p:ℝ) / ((p:ℝ)-1)) :=
    ratio_product _ fun _ h => (mem_filter.mp h).2
  have hm := local_product (primes X) (fun p h => (mem_filter.mp h).2.one_lt) nu
  rw [← hv] at hm
  cases s <;> simp only [total, sigmaY, density, mul_assoc] <;> first | rfl | rw [hm]

/-- Finite, normalized reduction of each actual bracket. The intersection
errors include the endpoints and the varying logarithmic weight. -/
theorem term_bound (s : Side) {X : ℕ} (hx : 1 < X) (K : ℕ) {e R : ℝ}
    (he : 0 ≤ e) (hr : 0 ≤ R) (ht : 0 ≤ total s X)
    (h : ∀ D ⊆ primes X, D.card ≤ K →
      |intersection (Ioc X (2 * X)) (bad s) (rows s X) D -
        total s X * ∏ p ∈ D, density s p| ≤ e * R ^ D.card) :
    |term s X - J X * sigmaY X| ≤ e * (1 + R * ((primes X).card : ℝ))^K +
      total s X * tail (∑ p ∈ primes X, density s p) K := by
  rw [← actual_survivors s hx, ← main_common s]
  refine (comparison _ _ _ _ K _ _ (fun D => e * R ^ D.card)
    (fun _ hn => rows_nonneg s hx hn) ht ?_ (fun _ hp => density_bounds s hp) h).trans
      (add_le_add (budget_le _ _ hr _ _ _ he (fun _ _ _ => le_rfl)) le_rfl)
  intro p hp n hn
  cases s <;> simp only [bad] <;> split <;> norm_num

/-- From low-order arithmetic data to equation (3). The first hypothesis
bounds individual intersections and the second controls the explicit
combinatorial and Euler-product losses. Neither uses the prime-prime sum. -/
theorem comparison_of_intersections {c B : ℝ} (hB : 0 < B)
    (K : ℕ → ℕ) (e : Side → ℕ → ℝ)
    (hap : ∀ᶠ X : ℕ in atTop, ∀ s : Side, 0 ≤ e s X ∧
      ∀ D ⊆ primes X, D.card ≤ K X →
      |intersection (Ioc X (2 * X)) (bad s) (rows s X) D -
        total s X * ∏ p ∈ D, density s p| ≤ e s X * 2^D.card)
    (hcost : ∀ᶠ X : ℕ in atTop, ∀ s : Side,
      e s X * (1 + 2 * ((primes X).card : ℝ))^(K X) +
      total s X * tail (∑ p ∈ primes X, density s p) (K X) +
      |J X * sigmaY X - mainTerm X| ≤ B * Real.exp (-c * M X)) :
    Comparison c := by
  refine ⟨B,hB,?_⟩
  filter_upwards [hap,hcost,eventually_gt_atTop 1,
    J_limit.eventually (lt_mem_nhds zero_lt_one)] with X h h' hx hj
  have ht (s : Side) : 0 ≤ total s X := by
    cases s <;> simp only [total,V] <;> positivity
  have hu (s : Side) : |term s X - mainTerm X| ≤ B * Real.exp (-c * M X) :=
    (abs_sub_le _ (J X * sigmaY X) _).trans ((add_le_add
      (term_bound s hx (K X) (h s).1 (by norm_num : (0:ℝ) ≤ 2) (ht s) (h s).2)
      le_rfl).trans (h' s))
  exact ⟨hu .left,hu .right,hu .both⟩

end RiemannResearch.Analysis.TiltedPrimorial
