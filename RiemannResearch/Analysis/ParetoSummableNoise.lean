/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoTwinArrival
import RiemannResearch.RH.PrimeLogSummability
import RiemannResearch.NumberTheory.DivisorEscapePrimeTail
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Summability of the entire non-twin contribution in Pareto arrival energy

Source: ParetoTwinArrival.md, Sections 1 and 2. The proof does not need
a lower sieve. Large non-twin arrivals require one semiprime endpoint
with ordered prime factors p ≤ q. The total charge per endpoint is then
at most 4/q². Summation uses the prime logarithmic series.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace RiemannResearch.Analysis.ParetoTwin

open RiemannResearch.NumberTheory.DivisorEscapeTail
open RiemannResearch.RH.Pareto (summable_prime_inv_mul_log_rpow)

def squareTerm (n : ℕ) : ℝ :=
  if 7 ≤ n ∧ n % 2 = 1 then ((arrival n : ℝ) / n)^2 else 0

def offTwin (n : ℕ) : ℝ :=
  if n.Prime ∧ (n + 2).Prime then 0 else squareTerm n

theorem squareTerm_nonneg (n : ℕ) : 0 ≤ squareTerm n := by
  unfold squareTerm
  split <;> positivity

theorem offTwin_nonneg (n : ℕ) : 0 ≤ offTwin n := by
  unfold offTwin
  split
  · exact le_rfl
  · exact squareTerm_nonneg n

private theorem endpoint_factor {n m : ℕ} (hn : 7 ≤ n) (hm : m = n ∨ m = n + 2)
    (hd : first n ∣ m) (hc : ¬ (n.Prime ∧ (n + 2).Prime))
    (hb : 8192 * n < first n ^ 3) :
    ∃ q : ℕ, q.Prime ∧ first n ≤ q ∧ m = first n * q := by
  have hm' : first n ≤ m.minFac := by
    rcases hm with rfl|rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hf : first n < n := by
    have h2 := first_composite hn hc
    by_contra! h
    nlinarith [Nat.pow_le_pow_left h 2]
  obtain ⟨q,hq⟩ := hd
  have h1 : 1 < q := by
    by_contra! h
    have := Nat.mul_le_mul_left (first n) h
    omega
  have hlo : first n ≤ q.minFac := hm'.trans (Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    ((Nat.minFac_dvd q).trans (by rw [hq]; exact dvd_mul_left _ _)))
  have hq' : q.Prime := by
    by_contra h
    have hu := (Nat.pow_le_pow_left hlo 2).trans (Nat.minFac_sq_le_self (by omega) h)
    have h3 := Nat.mul_le_mul_left (first n) hu
    rw [← pow_succ', ← hq] at h3
    change first n ^ 3 ≤ m at h3
    omega
  rw [hq'.minFac_eq] at hlo
  exact ⟨q,hq',hlo,hq⟩

theorem large_non_twin {n : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1)
    (hc : ¬ (n.Prime ∧ (n + 2).Prime)) (hb : 8192 * n < arrival n ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ arrival n = p ∧
      (n = p*q ∨ n + 2 = p*q) := by
  have he := (arrival_dichotomy hn ho).resolve_right (not_le.mpr hb)
  rw [he] at hb
  obtain ⟨hp,hd⟩ := first_spec hn
  rcases hd with hd|hd
  · obtain ⟨q,hq,hle,h⟩ := endpoint_factor hn (Or.inl rfl) hd hc hb
    exact ⟨_,q,hp,hq,hle,he,Or.inl h⟩
  · obtain ⟨q,hq,hle,h⟩ := endpoint_factor hn (Or.inr rfl) hd hc hb
    exact ⟨_,q,hp,hq,hle,he,Or.inr h⟩

private theorem prime_count_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ q : Nat.Primes,
      (q.val.primeCounting : ℝ) * Real.log q.val ≤ C * q.val := by
  have hc := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
      (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let D := ∑ n ∈ range N, |(n.primeCounting : ℝ) * Real.log n|
  have hd : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨Real.log 4 + 1 + D,by positivity,?_⟩
  intro q
  have hp : 1 < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  by_cases h : N ≤ q.val
  · have hu : (q.val.primeCounting : ℝ) ≤
        (Real.log 4 + 1) * (q.val:ℝ) / Real.log q.val := by
      simpa only [Nat.floor_natCast] using hN q.val h
    exact ((le_div_iff₀ (Real.log_pos hp)).mp hu).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (by positivity))
  · have hu : |(q.val.primeCounting : ℝ) * Real.log q.val| ≤ D :=
      single_le_sum (f := fun n : ℕ => |(n.primeCounting : ℝ) * Real.log n|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr (lt_of_not_ge h))
    exact (le_abs_self _).trans (hu.trans ((le_mul_of_one_le_right hd hp.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))

private def charge (p q n : ℕ) : ℝ :=
  (if n = p*q then 4 / (q:ℝ)^2 else 0) +
  (if n = p*q - 2 then 4 / (q:ℝ)^2 else 0)

private theorem charge_nonneg (p q n : ℕ) : 0 ≤ charge p q n := by
  unfold charge
  split_ifs <;> positivity

private theorem charge_bound (s : Finset ℕ) (p q : ℕ) :
    ∑ n ∈ s, charge p q n ≤ 8 / (q:ℝ)^2 := by
  have h (a : ℕ) : (∑ n ∈ s, if n = a then 4 / (q:ℝ)^2 else 0) ≤ 4 / (q:ℝ)^2 := by
    rw [sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  unfold charge
  rw [sum_add_distrib]
  refine (add_le_add (h _) (h _)).trans ?_
  exact le_of_eq (by ring)

private theorem charge_total (s : Finset ℕ) (Q : ℕ) {C : ℝ} (hc : 0 < C)
    (hC : ∀ q : Nat.Primes, (q.val.primeCounting : ℝ) * Real.log q.val ≤ C * q.val) :
    (∑ n ∈ s, ∑ q ∈ primePrefix Q, ∑ p ∈ q.val.primesLE, charge p q.val n) ≤
      8 * C * ∑' q : Nat.Primes, 1 / ((q.val:ℝ) * Real.log q.val) := by
  have hs : Summable (fun q : Nat.Primes => 1 / ((q.val:ℝ) * Real.log q.val)) := by
    simpa only [Real.rpow_one] using summable_prime_inv_mul_log_rpow 1 zero_lt_one
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (primePrefix Q) (fun i _ => by
      have hi := Real.log_pos (by exact_mod_cast i.property.one_lt : (1:ℝ) < i.val)
      positivity)) (by positivity : 0 ≤ 8 * C))
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm]
  refine (sum_le_sum fun p _ => charge_bound s p q.val).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]
  have hq : 1 < (q.val:ℝ) := by exact_mod_cast q.property.one_lt
  have hl := Real.log_pos hq
  have hq' : 0 < (q.val:ℝ) := by linarith
  field_simp
  linarith only [hC q]

private def small (n : ℕ) : ℝ := 8192 / (n:ℝ)^(4/3:ℝ)

private theorem small_bound {n : ℕ} (hn : 0 < n) (ha : arrival n ^ 3 ≤ 8192 * n) :
    ((arrival n : ℝ) / n)^2 ≤ small n := by
  have hx : 0 < (n:ℝ) := by positivity
  have ht : (arrival n : ℝ)^3 ≤ 8192 * (n:ℝ) := by exact_mod_cast ha
  have hh : ((n:ℝ) ^ (4/3:ℝ)) ^ 3 = (n:ℝ)^4 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
      show (4/3:ℝ) * (↑(3:ℕ):ℝ) = (↑(4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hb := pow_le_pow_left₀ (by positivity) ht 2
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by unfold small; positivity)
  have hm : (((arrival n : ℝ) / n)^2)^3 = ((arrival n : ℝ)^3)^2 / (n:ℝ)^6 := by ring
  unfold small
  rw [hm, div_pow, hh, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg hx.le 4), pow_nonneg hx.le 6]

private theorem term_bound (n Q : ℕ) (hQ : n + 2 ≤ Q) :
    offTwin n ≤ small n + ∑ q ∈ primePrefix Q, ∑ p ∈ q.val.primesLE, charge p q.val n := by
  classical
  have b0 : 0 ≤ small n := by unfold small; positivity
  have c0 : 0 ≤ ∑ q ∈ primePrefix Q, ∑ p ∈ q.val.primesLE, charge p q.val n :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => charge_nonneg _ _ _
  rw [offTwin]
  split
  · exact add_nonneg b0 c0
  next hc =>
    rw [squareTerm]
    split
    next he =>
      obtain ⟨hn,ho⟩ := he
      rcases le_or_gt (arrival n ^ 3) (8192 * n) with h|h
      · exact (small_bound (by omega : 0 < n) h).trans (le_add_of_nonneg_right c0)
      obtain ⟨p,q,hp,hq,hle,ha,hm⟩ := large_non_twin hn ho hc h
      have h1 := Nat.le_mul_of_pos_left q hp.pos
      have h2 : q ≤ Q := by omega
      let r : Nat.Primes := ⟨q,hq⟩
      have hr : r ∈ primePrefix Q := (mem_primePrefix _ _).mpr h2
      have hs : p ∈ r.val.primesLE := Nat.mem_primesLE.mpr ⟨hle,hp⟩
      refine le_trans ?_ (le_add_of_nonneg_left b0)
      refine le_trans ?_ (single_le_sum (f := fun t : Nat.Primes =>
        ∑ u ∈ t.val.primesLE, charge u t.val n)
        (fun _ _ => sum_nonneg fun _ _ => charge_nonneg _ _ _) hr)
      refine le_trans ?_ (single_le_sum (f := fun u => charge u r.val n)
        (fun _ _ => charge_nonneg _ _ _) hs)
      have hpq : (p:ℝ) * q ≤ 2 * n := by exact_mod_cast (by omega : p*q ≤ 2*n)
      have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [ha]
      have hb : ((p:ℝ) / n)^2 ≤ 4 / (q:ℝ)^2 := by
        have hr' : (p:ℝ)/n ≤ 2/q := (div_le_div_iff₀ hn' hq').mpr hpq
        simpa only [div_pow,show (2:ℝ)^2 = 4 by norm_num] using
          pow_le_pow_left₀ (by positivity) hr' 2
      refine hb.trans ?_
      change _ ≤ charge p q n
      unfold charge
      rcases hm with hm|hm
      · rw [if_pos hm]
        exact le_add_of_nonneg_right (by split <;> positivity)
      · rw [if_pos (show n = p*q - 2 by omega)]
        exact le_add_of_nonneg_left (by split <;> positivity)
    next => exact add_nonneg b0 c0

/-- Absolute summability of the non-twin contribution over all starts.
The estimate is uniform in the choice of the finite set. -/
theorem summable_offTwin : Summable offTwin := by
  obtain ⟨C,hc,hC⟩ := prime_count_bound
  have hs : Summable small := by
    have h : Summable (fun n : ℕ => 1 / (n:ℝ)^(4/3:ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    refine (h.mul_left (8192:ℝ)).congr fun n => ?_
    simp only [small, ← mul_div_assoc, mul_one]
  refine summable_of_sum_le (c := (∑' n, small n) +
    8*C * ∑' q : Nat.Primes, 1 / ((q.val:ℝ) * Real.log q.val)) offTwin_nonneg ?_
  intro s
  refine (sum_le_sum (s := s) fun n hn =>
    term_bound n (s.sup id + 2) (Nat.add_le_add_right (le_sup (f := id) hn) 2)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (hs.sum_le_tsum s (fun n _ => by unfold small; positivity))
    (charge_total s _ hc hC)

theorem arrival_eq_iff {n : ℕ} (hn : 7 ≤ n) (ho : n % 2 = 1) :
    arrival n = n ↔ n.Prime ∧ (n + 2).Prime := by
  have hb : 6 ≤ b n ∧ b n ≤ n+1 ∧ 2 ∣ b n := by
    unfold b
    split <;> omega
  have hnd : ¬ b n - 2 ∣ b n := by
    intro h
    have hd : b n - 2 ∣ 2 := by
      have hh := Nat.dvd_sub h (dvd_refl (b n - 2))
      rwa [show b n - (b n - 2) = 2 by omega] at hh
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hu (N : ℕ) (hN : n-1 ≤ N) (hf : first n ≤ N) : arrival n ≤ N :=
    arrival_le (full_of_columns (e := b n - 2) hn ho (by omega)
      hf (by omega) (by omega) (by omega) hnd)
  constructor
  · intro h
    by_contra hc
    have hf : first n < n := by
      by_contra! h₁
      nlinarith [Nat.pow_le_pow_left h₁ 2, first_composite hn hc]
    have := hu (n-1) le_rfl (by omega)
    omega
  · rintro ⟨hp,hq⟩
    have hl := first_le_arrival hn ho
    rw [first_twin hp hq] at hl
    exact le_antisymm (hu n (by omega) (first_twin hp hq).le) hl

end RiemannResearch.Analysis.ParetoTwin
