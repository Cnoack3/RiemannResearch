/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Liouville on rough partners at exponent 9/35

Source: the user's shift-two target and the accompanying Twin_Prime_Projection
calculation. The numerical sieve inputs come from the paper argument using
R. Li, Math. Reports 28 (2026), equations (38), (49), and the switching
method of J. D. Lichtman, Algebra Number Theory 19 (2025), section 6.
They are hypotheses here, as are the estimates on signed arcs. No
distribution estimate is inferred just from the location of zeros.
-/

noncomputable section
open Finset Filter
open scoped Real

namespace RiemannResearch.Analysis.TwinRoughLiouville

/-- The exact comparison r ≥ x^(9/35) without fractional powers or rounding. -/
def Rough (x m : ℕ) : Prop :=
  ∀ r ∈ m.primeFactorsList, x ^ 9 ≤ r ^ 35

def starts (x : ℕ) : Finset ℕ := (range (x+1)).filter Nat.Prime

open Classical in
def rows (x : ℕ) : Finset ℕ := (starts x).filter fun p => Rough x (p+2)

def twins (x : ℕ) : Finset ℕ := (rows x).filter fun p => (p+2).Prime

def triples (x : ℕ) : Finset ℕ :=
  (rows x).filter fun p => (p+2).primeFactorsList.length = 3

/-- Multiplicity is retained, including on squares and cubes. -/
def sign (m : ℕ) : ℝ := (-1 : ℝ) ^ m.primeFactorsList.length

open Classical in
def test (x m : ℕ) : ℝ := if Rough x m then sign m else 0

def signedSum (x : ℕ) : ℝ := ∑ p ∈ starts x, test x (p+2)

/-- For the intended application take C to be twice the twin prime constant. -/
def scale (C : ℝ) (x : ℕ) : ℝ := C * x / (Real.log x)^2

def bias (C : ℝ) (x : ℕ) : ℝ := signedSum x / scale C x

private theorem list_bound {x : ℕ} (l : List ℕ)
    (h : ∀ r ∈ l, x ^ 9 ≤ r ^ 35) :
    (x ^ 9) ^ l.length ≤ l.prod ^ 35 := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.length_cons, pow_succ, mul_comm, List.prod_cons, mul_pow]
    exact Nat.mul_le_mul (h r (by simp)) (ih fun s hs => h s (by simp [hs]))

/-- At most three factors: x^36 would otherwise be at most (2x)^35. -/
theorem length_bound {x p : ℕ} (hx : 2 ^ 35 < x) (hp : p ∈ rows x) :
    (p+2).primeFactorsList.length ≤ 3 := by
  classical
  obtain ⟨h, hr⟩ := mem_filter.mp hp
  have hpx := mem_range.mp (mem_filter.mp h).1
  have hb := list_bound (x := x) (p+2).primeFactorsList hr
  rw [Nat.prod_primeFactorsList (by omega : p+2 ≠ 0)] at hb
  by_contra! hn
  have h4 : 4 ≤ (p+2).primeFactorsList.length := by omega
  have hx0 : 0 < x := by omega
  have hpow : (x ^ 9)^4 ≤ (x ^ 9)^(p+2).primeFactorsList.length :=
    Nat.pow_le_pow_right (by positivity) h4
  have he : (x ^ 9)^4 ≤ (2*x)^35 :=
    hpow.trans (hb.trans (Nat.pow_le_pow_left (by omega) 35))
  rw [← pow_mul, show 9 * 4 = 35 + 1 by decide, pow_succ, mul_comm, mul_pow] at he
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hx (by positivity : 0 < x^35))) he

private theorem prime_iff_one (p : ℕ) :
    (p+2).Prime ↔ (p+2).primeFactorsList.length = 1 := by
  constructor
  · intro hp
    rw [Nat.primeFactorsList_prime hp, List.length_singleton]
  · intro h
    obtain ⟨r,hr⟩ := List.length_eq_one_iff.mp h
    have hp := Nat.prime_of_mem_primeFactorsList
      (show r ∈ (p+2).primeFactorsList by simp [hr])
    have he := Nat.prod_primeFactorsList (by omega : p+2 ≠ 0)
    simp only [hr, List.prod_cons, List.prod_nil, mul_one] at he
    exact he ▸ hp

/-- No exceptional term for nonsquarefree partners. -/
theorem sign_row {x p : ℕ} (hx : 2 ^ 35 < x) (hp : p ∈ rows x) :
    sign (p+2) = 1 - 2 * (if (p+2).Prime then (1:ℝ) else 0) -
      2 * (if (p+2).primeFactorsList.length = 3 then (1:ℝ) else 0) := by
  have hu := length_bound hx hp
  have hn : (p+2).primeFactorsList.length ≠ 0 := by
    rw [Ne, List.length_eq_zero_iff, Nat.primeFactorsList_eq_nil]
    omega
  simp only [sign, prime_iff_one]
  have hd : (p+2).primeFactorsList.length = 1 ∨
      (p+2).primeFactorsList.length = 2 ∨ (p+2).primeFactorsList.length = 3 := by omega
  rcases hd with h | h | h <;> rw [h] <;> norm_num

/-- The exact arithmetic identity S − 2T − L = 2N on rough rows. -/
theorem balance {x : ℕ} (hx : 2 ^ 35 < x) :
    signedSum x = ((rows x).card : ℝ) - 2 * (twins x).card - 2 * (triples x).card := by
  classical
  have he : signedSum x = ∑ p ∈ rows x, sign (p+2) := by
    simp only [signedSum, test, rows, sum_filter]
  rw [he, sum_congr rfl (fun p hp => sign_row hx hp), sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum]
  simp [twins, triples]

/-- Only the two sieve inequalities are inputs. They refer to the actual counts. -/
def SieveBounds (C : ℝ) : Prop :=
  ∀ᶠ x in atTop, (95362 / 100000 : ℝ) * scale C x ≤ ((rows x).card : ℝ) ∧
    ((triples x).card : ℝ) ≤ (3266 / 1000) * (1222 / 10000) * scale C x

theorem scale_pos {C : ℝ} (hC : 0 < C) {x : ℕ} (hx : 2 ^ 35 < x) :
    0 < scale C x := by
  have hx0 : 0 < x := by omega
  have hl := Real.log_pos (show 1 < (x : ℝ) by exact_mod_cast (show 1 < x by omega))
  unfold scale
  positivity

theorem finite_gain {C : ℝ} {x : ℕ} (hx : 2 ^ 35 < x)
    (hs : (95362 / 100000 : ℝ) * scale C x ≤ ((rows x).card : ℝ))
    (ht : ((triples x).card : ℝ) ≤ (3266 / 1000) * (1222 / 10000) * scale C x) :
    (1554096 / 10000000 : ℝ) * scale C x ≤ signedSum x + 2 * (twins x).card := by
  linarith only [hs, ht, balance hx]

/-- In particular a non-strict crossing at 0.155 still leaves a fixed gain. -/
theorem frequent_gain {C : ℝ} (hC : 0 < C) (hs : SieveBounds C)
    (hl : ∃ᶠ x in atTop, bias C x ≤ 155 / 1000) :
    ∃ᶠ x in atTop, (2048 / 10000000 : ℝ) * scale C x ≤ ((twins x).card : ℝ) := by
  apply (hl.and_eventually (hs.and (eventually_gt_atTop (2^35)))).mono
  rintro x ⟨hb, ⟨hsx,htx⟩,hx⟩
  have hd := (div_le_iff₀ (scale_pos hC hx)).mp hb
  linarith only [hd, finite_gain hx hsx htx]

/-- A single surviving twin already has a partner tending to infinity with x. -/
theorem unbounded_of_frequent {C : ℝ} (hC : 0 < C) (hs : SieveBounds C)
    (hl : ∃ᶠ x in atTop, bias C x ≤ 155 / 1000) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+2).Prime := by
  classical
  intro B
  obtain ⟨x, hg, hx, hb⟩ := ((frequent_gain hC hs hl).and_eventually
    ((eventually_gt_atTop (2^35)).and (eventually_gt_atTop ((B+2)^35)))).exists
  have hpos := scale_pos hC hx
  have ht : 0 < ((twins x).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hg
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (twins x).card by exact_mod_cast ht)
  obtain ⟨hr, hpp⟩ := mem_filter.mp hp
  obtain ⟨hp', hrough⟩ := mem_filter.mp hr
  refine ⟨p, ?_, (mem_filter.mp hp').2, hpp⟩
  have hm := hrough (p+2) (by simp [Nat.primeFactorsList_prime hpp])
  have hle : x ≤ x^9 := by
    simpa using Nat.pow_le_pow_right (show 0 < x by omega) (by decide : 1 ≤ 9)
  by_contra! h
  exact (not_le_of_gt (hb.trans_le (hle.trans hm))) (Nat.pow_le_pow_left (by omega) 35)

/-- Real liminf is conditionally complete. The coboundedness requirement
follows, for instance, from the ordinary upper sieve for the row count. -/
theorem unbounded_of_liminf {C : ℝ} (hC : 0 < C) (hs : SieveBounds C)
    (hc : IsCoboundedUnder (· ≥ ·) atTop (bias C))
    (hl : liminf (bias C) atTop < 155 / 1000) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+2).Prime :=
  unbounded_of_frequent hC hs ((frequently_lt_of_liminf_lt hc hl).mono fun _ h => h.le)

end RiemannResearch.Analysis.TwinRoughLiouville
