/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Pareto jump energy on shift-two windows

Source: user-provided *Twin primes in the Pareto process*, pp. 1–2,
especially (1) and (3). We use the unweighted rows, before rescaling
the four coordinates by their positive Pareto weights.
-/
noncomputable section
open Finset
namespace RiemannResearch.Analysis.ParetoTwin

/-- The Pareto evaluation row, in atom coordinate j. -/
def row (j k : ℕ) : ℝ := (↑(k % j) : ℝ) / j

/-- Difference of the two jumps on a block starting at n - 1. -/
def contrast (n j : ℕ) : ℝ :=
  (row j n - row j (n - 1)) - (row j (n + 2) - row j (n + 1))

/-- First divisor of either endpoint. -/
def first (n : ℕ) : ℕ := min n.minFac (n + 2).minFac

theorem row_jump {n j : ℕ} (hn : 0 < n) (hj : 2 ≤ j) :
    row j n - row j (n - 1) = 1 / (j : ℝ) - if j ∣ n then 1 else 0 := by
  have hj' : 0 < j := by omega
  have hjr : (0 : ℝ) < j := by positivity
  have h : n % j = ((n - 1) % j + 1) % j := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hn]
  have ha := Nat.mod_lt (n - 1) hj'
  unfold row
  by_cases hc : (n - 1) % j + 1 = j
  · rw [hc, Nat.mod_self] at h
    have he : (↑((n - 1) % j) : ℝ) + 1 = j := by exact_mod_cast hc
    rw [if_pos (Nat.dvd_of_mod_eq_zero h), h]
    push_cast
    field_simp
    linarith
  · rw [Nat.mod_eq_of_lt (by omega : (n - 1) % j + 1 < j)] at h
    have hnd : ¬ j ∣ n := fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega
    rw [if_neg hnd, h]
    push_cast
    ring

theorem contrast_eq {n j : ℕ} (hn : 0 < n) (hj : 2 ≤ j) :
    contrast n j = (if j ∣ n + 2 then (1 : ℝ) else 0) - if j ∣ n then 1 else 0 := by
  unfold contrast
  rw [row_jump hn hj, show n + 1 = n + 2 - 1 by omega, row_jump (by omega : 0 < n + 2) hj]
  ring

theorem first_spec {n : ℕ} (hn : 7 ≤ n) :
    (first n).Prime ∧ (first n ∣ n ∨ first n ∣ n + 2) := by
  unfold first
  rcases le_total n.minFac (n + 2).minFac with h | h
  · rw [min_eq_left h]
    exact ⟨Nat.minFac_prime (by omega), Or.inl (Nat.minFac_dvd _)⟩
  · rw [min_eq_right h]
    exact ⟨Nat.minFac_prime (by omega), Or.inr (Nat.minFac_dvd _)⟩

theorem before_first {n j : ℕ} (hn : 7 ≤ n) (hj : 2 ≤ j) (h : j < first n) :
    contrast n j = 0 := by
  change j < min n.minFac (n + 2).minFac at h
  have ha : ¬ j ∣ n := fun hd => (not_le_of_gt (lt_min_iff.mp h).1)
    (Nat.minFac_le_of_dvd hj hd)
  have hb : ¬ j ∣ n + 2 := fun hd => (not_le_of_gt (lt_min_iff.mp h).2)
    (Nat.minFac_le_of_dvd hj hd)
  rw [contrast_eq (by omega) hj, if_neg ha, if_neg hb, sub_zero]

theorem at_first {n : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1) :
    contrast n (first n) ^ 2 = 1 := by
  obtain ⟨hp, hd⟩ := first_spec hn
  have he : ¬ (first n ∣ n ∧ first n ∣ n + 2) := by
    rintro ⟨ha,hb⟩
    have htwo : first n ∣ 2 := by simpa using Nat.dvd_sub hb ha
    have h := Nat.dvd_trans (show 2 ∣ first n from by
      have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      exact dvd_of_eq (by have := hp.two_le; omega)) ha
    have := Nat.mod_eq_zero_of_dvd h
    omega
  rw [contrast_eq (by omega) hp.two_le]
  rcases hd with h | h
  · rw [if_pos h, if_neg (fun h' => he ⟨h,h'⟩)]
    norm_num
  · rw [if_pos h, if_neg (fun h' => he ⟨h',h⟩)]
    norm_num

/-- A Pareto contrast vanishing at all the columns through z. -/
def Silent (n z : ℕ) : Prop := ∀ j, 2 ≤ j → j ≤ z → contrast n j = 0

theorem silent_iff {n z : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1) :
    Silent n z ↔ z < first n := by
  constructor
  · intro h
    by_contra! he
    have hs := at_first hn ho
    rw [h _ (first_spec hn).1.two_le he] at hs
    norm_num at hs
  · exact fun h _ hj hz => before_first hn hj (lt_of_le_of_lt hz h)

/-- Order the two even sites by their residue modulo four. -/
def a (n : ℕ) := if n % 4 = 1 then n + 1 else n - 1
def b (n : ℕ) := if n % 4 = 1 then n - 1 else n + 1

/-- Full row rank in the coordinates Δv(n), v(a), v(b), L of p.1.
These coordinates differ from the four site rows by invertible row operations. -/
def Full (n N : ℕ) : Prop :=
  ∀ x y u v : ℝ, (∀ j : ℕ, 2 ≤ j → j ≤ N →
    x * (row j n - row j (n - 1)) + y * row j (a n) + u * row j (b n) +
    v * contrast n j = 0) → x = 0 ∧ y = 0 ∧ u = 0 ∧ v = 0

open Classical in
/-- The support threshold, computed from the four evaluation rows. -/
def arrival (n : ℕ) : ℕ :=
  if h : ∃ N, Full n N then Nat.find h else 0

private theorem even_zero {n j : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1)
    (hj : 2 ≤ j) (he : 2 ∣ j) : contrast n j = 0 := by
  have ha : ¬ j ∣ n := fun h => by have := Nat.mod_eq_zero_of_dvd (dvd_trans he h); omega
  have hb : ¬ j ∣ n + 2 := fun h => by have := Nat.mod_eq_zero_of_dvd (dvd_trans he h); omega
  rw [contrast_eq (by omega) hj, if_neg ha, if_neg hb, sub_zero]

theorem full_of_columns {n N e : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1)
    (h4 : 4 ≤ N) (hr : first n ≤ N) (he : 2 ≤ e) (heN : e ≤ N)
    (hev : 2 ∣ e) (heb : ¬ e ∣ b n) : Full n N := by
  have ha : a n % 4 = 2 := by unfold a; split <;> omega
  have hb : b n % 4 = 0 := by unfold b; split <;> omega
  intro x y u v h
  have hx : x = 0 := by
    have hk := h 2 (by decide) (by omega)
    rw [even_zero hn ho (by decide) (by decide)] at hk
    norm_num [row, ho, show (n - 1) % 2 = 0 by omega,
      show a n % 2 = 0 by omega, show b n % 2 = 0 by omega] at hk
    linarith
  have hy : y = 0 := by
    have hk := h 4 (by decide) h4
    rw [even_zero hn ho (by decide) (by decide), hx] at hk
    norm_num [row, ha, hb] at hk
    linarith
  have hu : u = 0 := by
    have hk := h e he heN
    rw [even_zero hn ho he hev, hx, hy] at hk
    have hne : b n % e ≠ 0 := fun h' => heb (Nat.dvd_of_mod_eq_zero h')
    have hp : 0 < row e (b n) := by
      have : 0 < b n % e := Nat.pos_of_ne_zero hne
      unfold row
      positivity
    simp only [zero_mul, zero_add, mul_zero, add_zero] at hk
    exact (mul_eq_zero.mp hk).resolve_right hp.ne'
  have hk := h _ (first_spec hn).1.two_le hr
  simp only [hx, hy, hu, zero_mul, zero_add] at hk
  refine ⟨hx,hy,hu,(mul_eq_zero.mp hk).resolve_right ?_⟩
  intro heq
  have hs := at_first hn ho
  rw [heq] at hs
  norm_num at hs

private theorem exists_full {n : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1) :
    ∃ N, Full n N := by
  have hb : 0 < b n ∧ b n < n + 3 := by unfold b; split <;> omega
  refine ⟨max (n + 3) (first n), full_of_columns (e := n + 3) hn ho (by omega)
    (le_max_right _ _) (by omega) (le_max_left _ _) (by omega) ?_⟩
  exact fun h => (not_le_of_gt hb.2) (Nat.le_of_dvd hb.1 h)

theorem arrival_full {n : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1) : Full n (arrival n) := by
  classical
  rw [arrival, dif_pos (exists_full hn ho)]
  exact Nat.find_spec _

theorem arrival_le {n N : ℕ} (h : Full n N) : arrival n ≤ N := by
  classical
  rw [arrival, dif_pos (show ∃ N, Full n N from ⟨N,h⟩)]
  exact Nat.find_min' _ h

theorem first_le_arrival {n : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1) :
    first n ≤ arrival n := by
  by_contra! h
  have hz := (silent_iff hn ho).mpr h
  have he := arrival_full hn ho 0 0 0 1 (by
    intro j hj hj'
    simp [hz j hj hj'])
  exact one_ne_zero he.2.2.2

private theorem triple_dvd {k m : ℕ} (h : k ∣ m) (h' : k + 1 ∣ m) (h'' : 2 * k + 1 ∣ m) :
    k * (k + 1) * (2 * k + 1) ∣ m := by
  have cop (s t : ℕ) (he : s + 1 = t) : Nat.Coprime s t := by
    have hd := Nat.dvd_sub (Nat.gcd_dvd_right s t) (Nat.gcd_dvd_left s t)
    rw [show t - s = 1 by omega] at hd
    exact Nat.eq_one_of_dvd_one hd
  have h1 : Nat.Coprime k (2 * k + 1) := by
    have h2 := Nat.gcd_dvd_right k (2 * k + 1)
    have h3 := Nat.gcd_dvd_left k (2 * k + 1)
    have hd := Nat.dvd_sub h2 (dvd_mul_of_dvd_right h3 2)
    rw [show 2 * k + 1 - 2 * k = 1 by omega] at hd
    exact Nat.eq_one_of_dvd_one hd
  have h2 : Nat.Coprime (k + 1) (2 * k + 1) := by
    have h3 := Nat.gcd_dvd_right (k + 1) (2 * k + 1)
    have h4 := Nat.gcd_dvd_left (k + 1) (2 * k + 1)
    have hd := Nat.dvd_sub (dvd_mul_of_dvd_right h4 2) h3
    rw [show 2 * (k + 1) - (2 * k + 1) = 1 by omega] at hd
    exact Nat.eq_one_of_dvd_one hd
  exact (h1.mul_left h2).mul_dvd_of_dvd_of_dvd
    ((cop k (k + 1) rfl).mul_dvd_of_dvd_of_dvd h h') h''

/-- After the first divisor has appeared, a further delay forces three
pairwise coprime divisors of the same even neighbor. -/
theorem arrival_dichotomy {n : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1) :
    arrival n = first n ∨ arrival n ^ 3 ≤ 8192 * n := by
  rcases (first_le_arrival hn ho).eq_or_lt with he | hl
  · exact Or.inl he.symm
  right
  by_cases hs : arrival n < 8
  · have h8 := Nat.pow_le_pow_left hs.le 3
    norm_num at h8
    omega
  let k := arrival n / 8
  have hk : 1 ≤ k := by unfold k; omega
  have hf (j : ℕ) (hj : 1 ≤ j) (ht : 2 * j < arrival n) : j ∣ b n := by
    by_contra hd
    have hne : ¬ 2 * j ∣ b n := fun h => hd (dvd_trans (dvd_mul_left _ _) h)
    have hfull : Full n (arrival n - 1) := full_of_columns hn ho
      (by omega) (by omega) (by omega) (by omega) (dvd_mul_right 2 j) hne
    have := arrival_le hfull
    omega
  have hu : 4 * k + 2 < arrival n := by unfold k; omega
  have hb : 0 < b n ∧ b n ≤ 2 * n := by unfold b; split <;> omega
  have hd := triple_dvd (hf k hk (by omega)) (hf (k + 1) (by omega) (by omega))
    (hf (2 * k + 1) (by omega) (by omega))
  have hle : k ^ 3 ≤ 2 * n := calc
    _ = k * k * k := by ring
    _ ≤ k * (k + 1) * (2 * k + 1) := Nat.mul_le_mul
      (Nat.mul_le_mul_left k (by omega)) (by omega)
    _ ≤ b n := Nat.le_of_dvd hb.1 hd
    _ ≤ _ := hb.2
  calc
    _ ≤ (16 * k) ^ 3 := Nat.pow_le_pow_left (by unfold k; omega) _
    _ = 4096 * k ^ 3 := by ring
    _ ≤ _ := by omega

theorem first_twin {n : ℕ} (hp : n.Prime) (hq : (n + 2).Prime) :
    first n = n := by
  rw [first, hp.minFac_eq, hq.minFac_eq, min_eq_left (by omega)]

theorem first_composite {n : ℕ} (hn : 7 ≤ n) (hc : ¬ (n.Prime ∧ (n + 2).Prime)) :
    first n ^ 2 ≤ n + 2 := by
  unfold first
  by_cases hp : n.Prime
  · exact (Nat.pow_le_pow_left (min_le_right _ _) 2).trans
      (Nat.minFac_sq_le_self (by omega) (fun h => hc ⟨hp,h⟩))
  · exact (Nat.pow_le_pow_left (min_le_left _ _) 2).trans
      ((Nat.minFac_sq_le_self (by omega : 0 < n) hp).trans (by omega))

/-- Odd candidate starts, with no restriction on the upper partner. -/
def block (X : ℕ) := (Ioc X (2 * X)).filter fun n => n % 2 = 1

def energy (X : ℕ) : ℝ := ∑ n ∈ block X, ((arrival n : ℝ) / n) ^ 2

def fiber (X p : ℕ) := (block X).filter fun n => first n = p

/-- Exact shell formula with the nonnegative delay retained. -/
theorem shell_identity (X : ℕ) :
    energy X = (∑ n ∈ block X, ∑ j ∈ range (first n),
        (2 * (j : ℝ) + 1) / (n : ℝ) ^ 2) +
      ∑ n ∈ block X, ((arrival n : ℝ) ^ 2 - (first n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
  have oddSum (m : ℕ) : ∑ j ∈ range m, (2 * (j : ℝ) + 1) = (m : ℝ) ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  unfold energy
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [div_pow]
  simp only [div_eq_mul_inv, ← sum_mul, oddSum]
  ring

/-- Every collection of blocks with silent contrasts through z gives a
lower bound at exactly its sieve depth. -/
theorem silent_lower {X z : ℕ} (hX : 7 ≤ X) {A : Finset ℕ} (ha : A ⊆ block X)
    (hs : ∀ n ∈ A, Silent n z) :
    (A.card : ℝ) * ((z : ℝ) / (2 * X)) ^ 2 ≤ energy X := by
  calc
    _ = ∑ _n ∈ A, ((z : ℝ) / (2 * X)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ A, ((arrival n : ℝ) / n) ^ 2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨ht,ho⟩ := mem_filter.mp (ha hn)
      obtain ⟨hl,hu⟩ := mem_Ioc.mp ht
      have hl' : 7 ≤ n := by omega
      have hv := ((silent_iff hl' ho).mp (hs n hn)).le.trans (first_le_arrival hl' ho)
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact pow_le_pow_left₀ (by positivity) (div_le_div₀ (by positivity)
        (by exact_mod_cast hv) hn' (by exact_mod_cast hu)) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _)

private theorem card_block (X : ℕ) : (block X).card ≤ X := by
  have h : (block X).card ≤ (Ioc X (2 * X)).card := card_filter_le _ _
  rw [Nat.card_Ioc] at h
  omega

/-- Elementary bound for an entire fiber, including both choices of endpoint. -/
theorem fiber_bound {X p : ℕ} (hX : 7 ≤ X) (hp : p.Prime) :
    (fiber X p).card * p ≤ 6 * X := by
  let A := Icc 1 (3 * X/p)
  have hs : fiber X p ⊆ A.image (fun q => p * q) ∪ A.image (fun q => p * q - 2) := by
    intro n hn
    obtain ⟨ht,hf⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp ht).1
    have hd := (first_spec (show 7 ≤ n by omega)).2
    rw [hf] at hd
    have key {m : ℕ} (h : 0 < m) (h' : m ≤ 3 * X) (hm : p ∣ m) :
        ∃ q ∈ A, p * q = m := by
      obtain ⟨q, rfl⟩ := hm
      refine ⟨q, mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp.pos).mpr ?_⟩,rfl⟩
      · by_contra! hnq
        rw [show q = 0 by omega, mul_zero] at h
        omega
      · rw [mul_comm]; exact h'
    rcases hd with h | h
    · obtain ⟨q,hq,he⟩ := key (by omega : 0 < n) (by omega) h
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨q,hq,he⟩))
    · obtain ⟨q,hq,he⟩ := key (by omega : 0 < n + 2) (by omega) h
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨q,hq,by
        rw [he, Nat.add_sub_cancel]⟩))
  have hh : (fiber X p).card ≤ A.card + A.card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hc : A.card = 3 * X/p := by unfold A; rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [hc] at hh
  apply (Nat.mul_le_mul_right p hh).trans
  rw [add_mul]
  have := Nat.div_mul_le_self (3 * X) p
  omega

/-- Prime labels in the large-divisor part of the window. -/
def labels (z u : ℕ) := (Ioc z u).filter Nat.Prime

-- The primorial argument of TwinDyadicLeakage.band_cap_log, with integral powers.
private theorem band_card (K : ℕ) (u : ℕ) :
    K * (labels (4 ^ K) u).card ≤ u := by
  have hp : (4 : ℕ) ^ (K * (labels (4 ^ K) u).card) ≤ 4 ^ u := by
    calc
      _ = ∏ _p ∈ labels (4 ^ K) u, 4 ^ K := by rw [prod_const, pow_mul]
      _ ≤ ∏ p ∈ labels (4 ^ K) u, p :=
        Finset.prod_le_prod' fun p h => (mem_Ioc.mp (mem_filter.mp h).1).1.le
      _ ≤ primorial u := by
        unfold primorial
        apply prod_le_prod_of_subset_of_one_le'
        · intro p h
          obtain ⟨hi,hr⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hi).2),hr⟩
        · intro p h _
          exact (mem_filter.mp h).2.one_lt.le
      _ ≤ _ := primorial_le_four_pow u
  exact le_of_not_gt fun h => (not_lt_of_ge hp)
    (Nat.pow_lt_pow_right (by decide : 1 < (4 : ℕ)) h)

/-- Length sufficient for both the small divisors and the even-column delay. -/
def threshold (K D : ℕ) := K * D * (4 ^ K + 8192 * (K * D)) ^ 2

private theorem small_or_first {X K D n : ℕ} (hX : 7 ≤ X)
    (ht : threshold K D ≤ X) (hn : n ∈ block X) :
    K * D * arrival n ^ 2 ≤ 2 * X ∨ (arrival n = first n ∧ 4 ^ K < first n) := by
  obtain ⟨hi,ho⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  by_cases he : arrival n ≤ 4 ^ K + 8192 * (K * D)
  · left
    exact ((Nat.mul_le_mul_left (K * D) (Nat.pow_le_pow_left he 2)).trans ht).trans (by omega)
  rcases arrival_dichotomy (by omega : 7 ≤ n) ho with h | h
  · exact Or.inr ⟨h,by omega⟩
  left
  have hd : 8192 * (K * D) ≤ arrival n :=
    (Nat.le_add_left _ (4 ^ K)).trans (lt_of_not_ge he).le
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8192)
  calc
    _ = (8192 * (K * D)) * arrival n ^ 2 := by ring
    _ ≤ arrival n * arrival n ^ 2 := Nat.mul_le_mul_right _ hd
    _ = arrival n ^ 3 := by ring
    _ ≤ 8192 * n := h
    _ ≤ 8192 * (2 * X) := Nat.mul_le_mul_left _ hu

/-- D is an optional saving in the two-endpoint sieve. D=1 always works.
No lower bound for the energy is assumed or concluded here. -/
theorem subset_cap {X K D : ℕ} (hX : 7 ≤ X)
    (ht : threshold K D ≤ X)
    (hf : ∀ p ∈ labels (4 ^ K) (Nat.sqrt (3 * X)), D * (fiber X p).card * p ≤ 6 * X)
    {A : Finset ℕ} (ha : A ⊆ block X)
    (hno : ∀ n ∈ A, ¬ (n.Prime ∧ (n + 2).Prime)) :
    (K : ℝ) * D * (∑ n ∈ A, ((arrival n : ℝ) / n) ^ 2) ≤ 20 := by
  let u := Nat.sqrt (3 * X)
  let P := labels (4 ^ K) u
  have hpoint (n : ℕ) (hn : n ∈ A) :
      K * D * arrival n ^ 2 ≤ 2 * X + ∑ p ∈ P, if first n = p then K * D * p ^ 2 else 0 := by
    rcases small_or_first hX ht (ha hn) with h | ⟨h,hl⟩
    · exact h.trans (Nat.le_add_right _ _)
    obtain ⟨hnl,hnu⟩ := mem_Ioc.mp (mem_filter.mp (ha hn)).1
    have hc := first_composite (by omega : 7 ≤ n) (hno n hn)
    have hu : first n ≤ u := Nat.le_sqrt'.mpr (by omega)
    have hm : first n ∈ P := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hl,hu⟩,(first_spec (by omega : 7 ≤ n)).1⟩
    rw [h, sum_eq_single_of_mem (first n) hm
      (fun p _ hp => if_neg (Ne.symm hp)), if_pos rfl]
    exact Nat.le_add_left _ _
  have hcolumn (p : ℕ) (hp : p ∈ P) :
      (∑ n ∈ A, if first n = p then K * D * p ^ 2 else 0) ≤ K * (6 * X) * u := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    have hsub : (A.filter fun n => first n = p) ⊆ fiber X p :=
      filter_subset_filter _ ha
    refine (Nat.mul_le_mul_right _ (card_le_card hsub)).trans ?_
    calc
      _ = K * (D * (fiber X p).card * p) * p := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left K (hf p hp))
        (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hsum : (∑ n ∈ A, K * D * arrival n ^ 2) ≤ 20 * X ^ 2 := by
    apply (sum_le_sum hpoint).trans
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_comm]
    apply (Nat.add_le_add (Nat.mul_le_mul_right (2 * X) ((card_le_card ha).trans (card_block X)))
      (sum_le_sum hcolumn)).trans
    rw [sum_const, smul_eq_mul]
    calc
      _ = X * (2 * X) + 6 * X * (K * P.card) * u := by ring
      _ ≤ X * (2 * X) + 6 * X * u * u := Nat.add_le_add (le_refl _)
        (Nat.mul_le_mul_right u (Nat.mul_le_mul_left _ (band_card K u)))
      _ = X * (2 * X) + 6 * X * u ^ 2 := by ring
      _ ≤ X * (2 * X) + 6 * X * (3 * X) :=
        Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ (Nat.sqrt_le' (3 * X)))
      _ = 20 * X ^ 2 := by ring
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (X : ℝ) ^ 2 by positivity)
  rw [mul_sum, sum_mul]
  have hsr : (∑ n ∈ A, (K : ℝ) * D * (arrival n : ℝ) ^ 2) ≤ 20 * (X : ℝ) ^ 2 := by
    exact_mod_cast hsum
  apply le_trans _ hsr
  apply sum_le_sum
  intro n hn
  have hnx : (X : ℝ) < n := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp (ha hn)).1).1
  have hn' := hx.trans hnx
  calc
    _ ≤ (K : ℝ) * D * ((arrival n : ℝ) / n) ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hnx.le _) (by positivity)
    _ = _ := by field_simp

/-- D is an optional saving in the two-endpoint sieve. D=1 always works.
No lower bound for the energy is assumed or concluded here. -/
theorem no_twins_cap {X K D : ℕ} (hX : 7 ≤ X)
    (ht : threshold K D ≤ X)
    (hf : ∀ p ∈ labels (4 ^ K) (Nat.sqrt (3 * X)), D * (fiber X p).card * p ≤ 6 * X)
    (hno : ∀ n ∈ block X, ¬ (n.Prime ∧ (n + 2).Prime)) :
    (K : ℝ) * D * energy X ≤ 20 :=
  subset_cap hX ht hf (Finset.Subset.refl _) hno

/-- Equation (3) as a positive lower bound on a cofinal family of dyadic
blocks. This also permits divergence to positive infinity. -/
def PositiveEnergy : Prop := ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ X ≥ M, c ≤ energy X

theorem energy_of_twin {n : ℕ} (hn : 8 ≤ n) (hp : n.Prime) (hq : (n + 2).Prime) :
    1 ≤ energy (n - 1) := by
  have ho : n % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ n := by omega
    rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega
  have hm : n ∈ block (n - 1) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ho⟩
  have hl := first_le_arrival (by omega : 7 ≤ n) ho
  rw [first_twin hp hq] at hl
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : (1 : ℝ) ≤ (arrival n : ℝ) / n := (one_le_div hn').mpr (by exact_mod_cast hl)
  have he : (1 : ℝ) ≤ ((arrival n : ℝ) / n) ^ 2 := one_le_pow₀ ht
  exact he.trans (single_le_sum (f := fun m => ((arrival m : ℝ) / m) ^ 2)
    (fun _ _ => sq_nonneg _) hm)

/-- The cofinal lower bound itself remains open. The equivalence uses
only finite row arithmetic and a primorial bound. -/
theorem equation_three_iff :
    PositiveEnergy ↔ ∀ M : ℕ, ∃ n > M, n.Prime ∧ (n + 2).Prime := by
  constructor
  · rintro ⟨c,hc,h⟩ M
    obtain ⟨K,hK⟩ := exists_nat_gt (20 / c)
    obtain ⟨X,hX,hs⟩ := h (max M (max 7 (threshold K 1)))
    have hx : 7 ≤ X := by omega
    by_contra hnone
    have hno : ∀ n ∈ block X, ¬ (n.Prime ∧ (n + 2).Prime) := by
      intro n hn hpair
      have hl := (mem_Ioc.mp (mem_filter.mp hn).1).1
      exact hnone ⟨n,by omega,hpair⟩
    have hb := no_twins_cap (K := K) (D := 1) hx (by omega)
      (fun p hp => by simpa only [one_mul] using fiber_bound hx (mem_filter.mp hp).2) hno
    rw [Nat.cast_one, mul_one] at hb
    exact (not_le_of_gt ((div_lt_iff₀ hc).mp hK))
      ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K)).trans hb)
  · intro h
    refine ⟨1,one_pos,fun M => ?_⟩
    obtain ⟨n,hn,hp,hq⟩ := h (max M 7)
    exact ⟨n - 1,by omega,energy_of_twin (by omega) hp hq⟩

end RiemannResearch.Analysis.ParetoTwin
