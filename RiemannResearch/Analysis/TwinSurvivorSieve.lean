/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinSieveGram
import RiemannResearch.Analysis.TwinPairSieve
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.TwinMobiusRate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# One upper sieve for the whole shift-two window

Source: user-provided argument. Use the complete means of TwinSieveGram
with auxiliary multiplier Q = R! + 1. At every sieve modulus k ≤ R,
Q n − 2 has the same residue as n − 2. No assertion about primes in
progressions is needed.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

def survivorRows (x : ℝ) (z : ℕ) : Finset ℕ :=
  (primeRows x).filter fun p => hits z p = 0

lemma survivor_factor_gt {z p q : ℕ} (hk : hits z p = 0) (hq : q.Prime)
    (hd : q ∣ p + 2) : z < q := by
  by_contra! h
  have hh : 0 < hits z p := card_pos.mpr ⟨q,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hq.two_le,h⟩,hq,hd⟩⟩
  omega

/-- All surviving shifted partners divisible by a given multiplier. -/
def screenedMultipleRows (x : ℝ) (w q : ℕ) : Finset ℕ :=
  (survivorRows x w).filter (fun p => q ∣ p + 2)

/-- Simultaneously sieve a and q*a−2. Neither q nor a has to be prime. -/
theorem screenedMultipleRows_bound {x : ℝ} {w q M R : ℕ} (hr : 2 ≤ R) (hw : R ≤ w)
    (hq : 2 ≤ q) (hcop : ∀ p : ℕ, p.Prime → p ≤ R → ¬ p ∣ q)
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ M)
    (hlarge : ∀ p ∈ primeRows x, q ∣ p + 2 → R < p) :
    ((screenedMultipleRows x w q).card : ℝ) ≤
      64 * ↑(M / q) / (Real.log R)^2 +
      2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4 := by
  classical
  let T := pairSurvivors q R (M / q)
  have hs : screenedMultipleRows x w q ⊆ T.image (fun i => q*(i+1)-2) := by
    intro p hp
    obtain ⟨hs,a,he⟩ := mem_filter.mp hp
    obtain ⟨hp',hk⟩ := mem_filter.mp hs
    have hpp : p.Prime := (mem_filter.mp hp').2
    have ha : 1 ≤ a := by
      by_contra! h
      simp [show a = 0 by omega] at he
    have hq0 : 0 < q := by omega
    have hj : a ≤ M / q := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [Nat.mul_comm a, ← he]
      exact hn p hp'
    have hpR := hlarge p hp' (show q ∣ p + 2 from ⟨a,he⟩)
    have he' : q*(a-1+1)-2 = p := by rw [Nat.sub_add_cancel ha, ← he]; omega
    refine mem_image.mpr ⟨a-1, mem_pairSurvivors.mpr ⟨mem_range.mpr (by omega),?_⟩,he'⟩
    intro d hd
    have hdR := (mem_Icc.mp hd).2
    apply eq_empty_iff_forall_notMem.mpr
    intro k hh
    obtain ⟨hi,_,h⟩ := mem_filter.mp hh
    obtain ⟨h2,hkd⟩ := mem_Icc.mp hi
    rw [he', Nat.sub_add_cancel ha] at h
    rcases h with h | h
    · have hkp := Nat.minFac_prime (show k ≠ 1 by omega)
      have hkn : k ∣ p + 2 := by rw [he]; exact h.trans (dvd_mul_left _ _)
      have hg := survivor_factor_gt hk hkp ((Nat.minFac_dvd k).trans hkn)
      have := Nat.le_of_dvd (show 0 < k by omega) (Nat.minFac_dvd k)
      omega
    · rcases hpp.eq_one_or_self_of_dvd k h with h | h <;> omega
  exact pair_count_log_bound hr (pairGram_le_weight_of_rough hq hcop)
    (pair_survivor_sieve sieveWeight hq (fun _ => 1)
      (fun _ _ _ => sieveWeight_bound _ _) ((card_le_card hs).trans card_image_le))

/-- Sieve the two forms simultaneously, once for all surviving rows.
The prime in the first column need only exceed R. -/
theorem survivorRows_log_bound {x : ℝ} {z R M : ℕ}
    (hr : 2 ≤ R) (hrz : R ≤ z)
    (hn : ∀ p ∈ primeRows x, R < p ∧ p + 2 ≤ M) :
    ((survivorRows x z).card : ℝ) ≤ 64 * (M : ℝ) / (Real.log R)^2 +
      2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4 := by
  classical
  let F := Nat.factorial R
  let Q := F+1
  have hf : 0 < F := Nat.factorial_pos _
  have hq : 2 ≤ Q := by unfold Q; omega
  have hcop (k : ℕ) (hp : k.Prime) (hb : k ≤ R) : ¬ k ∣ Q := by
    intro hd
    have hF : k ∣ F := Nat.dvd_factorial hp.pos hb
    have h1 : k ∣ 1 := by simpa [Q] using Nat.dvd_sub hd hF
    exact hp.ne_one (Nat.dvd_one.mp h1)
  apply pair_count_log_bound hr (pairGram_le_weight_of_rough hq hcop)
  apply pair_survivor_sieve sieveWeight hq (fun _ => 1)
    (fun _ _ _ => sieveWeight_bound _ _)
  apply card_le_card_of_injOn (fun p : ℕ => p+1)
  · intro p hp
    obtain ⟨hp',hk⟩ := mem_filter.mp hp
    obtain ⟨hrp,hm⟩ := hn p hp'
    have hpp : p.Prime := (mem_filter.mp hp').2
    refine mem_pairSurvivors.mpr ⟨mem_range.mpr (show p+1 < M by omega),?_⟩
    intro d hd
    have hdR := (mem_Icc.mp hd).2
    apply eq_empty_iff_forall_notMem.mpr
    intro k hh
    obtain ⟨hi,_,h⟩ := mem_filter.mp hh
    obtain ⟨h2,hkd⟩ := mem_Icc.mp hi
    rcases h with h | h
    · have hm' := Nat.minFac_prime (show k ≠ 1 by omega)
      have hg := survivor_factor_gt hk hm' ((Nat.minFac_dvd k).trans h)
      have := Nat.le_of_dvd (show 0 < k by omega) (Nat.minFac_dvd k)
      omega
    · have e : Q*(p+1+1)-2 = p + F*(p + 2) := by
        unfold Q
        rw [show (F+1)*(p+1+1) = p + F*(p + 2) + 2 by ring]
        omega
      rw [e] at h
      have hF : k ∣ F := Nat.dvd_factorial (by omega) (by omega)
      have hpdiv : k ∣ p := by
        simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h
          (dvd_mul_of_dvd_left hF (p + 2))
      rcases hpp.eq_one_or_self_of_dvd k hpdiv with h | h <;> omega
  · intro a _ b _ he
    exact Nat.add_right_cancel he

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.survivorRows_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms survivorRows_log_bound

open PrimeWordSampling

/-- Partition the entire positive excess by the least prime factor, without
requiring any sign for the reading on unscreened rows. -/
theorem terminal_cost_exact {x : ℝ} {t v : ℕ} {y : ℕ → ℝ}
    (hn : ∀ p ∈ primeRows x, p + 2 ≤ v * v)
    (hy : ∀ p ∈ primeRows x, y p ≤ 1)
    (hs : ∀ p ∈ primeRows x, hits t p ≠ 0 → y p ≤ 0) :
    cost x y = ∑ q ∈ band t v, ∑ p ∈ primeRows x,
      if (p + 2).minFac = q then excess y p else 0 := by
  rw [cost, sum_comm]
  apply sum_congr rfl
  intro p hp
  by_cases he : excess y p = 0
  · simp [he]
  have hc : ¬ (p+2).Prime := by
    intro h
    exact he (by rw [excess, primeBit, if_pos h, max_eq_right (sub_nonpos.mpr (hy p hp))])
  have hk : hits t p = 0 := by
    by_contra h
    exact he (by rw [excess, primeBit, if_neg hc, sub_zero, max_eq_right (hs p hp h)])
  have hq := Nat.minFac_prime (by omega : p+2 ≠ 1)
  have hlo := survivor_factor_gt hk hq (Nat.minFac_dvd _)
  have hhi : (p+2).minFac ≤ v := by
    by_contra! h
    have hsq := (Nat.minFac_sq_le_self (by omega) hc).trans (hn p hp)
    rw [sq] at hsq
    exact (Nat.mul_self_lt_mul_self h).not_ge hsq
  have hmem : (p+2).minFac ∈ band t v := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,hq⟩
  rw [sum_eq_single_of_mem _ hmem, if_pos rfl]
  intro q _ hne
  exact if_neg (Ne.symm hne)

private lemma terminal_band_sum {t : ℕ} {A B : ℝ} (ht : 2 ≤ t)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (f : ℕ → ℝ)
    (hf : ∀ q : ℕ, q.Prime → t < q → f q ≤ A / q + B) (D : ℕ) :
    ∑ q ∈ band t (t * 2 ^ D), f q ≤
      Real.log 4 / Real.log t * (D*A + B*((↑(t * 2 ^ D) : ℝ) - t)) := by
  let C := Real.log 4 / Real.log t
  have ht0 : 0 < t := by omega
  have hl : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  induction D with
  | zero => simp [band]
  | succ k ih =>
    let m := t * 2^k
    have hm : t ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hcard : ((band m (2*m)).card : ℝ) ≤ m*C := by
      unfold C
      rw [← mul_div_assoc, le_div_iff₀ hl]
      have hlog := Real.log_le_log (by positivity : (0:ℝ) < t) (Nat.cast_le.mpr hm)
      exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
        (band_log_le (ht.trans hm))
    have hstep : ∑ q ∈ band m (2*m), f q ≤ C * (A + B*m) := by
      calc
        _ ≤ ∑ _q ∈ band m (2*m), (A / (m:ℝ) + B) := by
          apply sum_le_sum
          intro q hq
          obtain ⟨hi,hp⟩ := mem_filter.mp hq
          have h1 := (mem_Ioc.mp hi).1
          exact (hf q hp (hm.trans_lt h1)).trans
            (add_le_add (div_le_div_of_nonneg_left ha hm0 (Nat.cast_le.mpr h1.le)) le_rfl)
        _ = ((band m (2*m)).card : ℝ) * (A / (m:ℝ) + B) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ m*C*(A / (m:ℝ) + B) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by field_simp
    have he : band t (2*m) = band t m ∪ band m (2*m) := by
      ext q
      simp only [band, mem_filter, mem_union, mem_Ioc]
      by_cases hq : q.Prime <;> simp [hq]
      omega
    have hd : Disjoint (band t m) (band m (2*m)) := by
      apply disjoint_left.mpr
      intro q h1 h2
      exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp h1).1).2)
        (mem_Ioc.mp (mem_filter.mp h2).1).1
    rw [show t * 2^(k+1) = 2*m by unfold m; ring, he, sum_union hd]
    refine (add_le_add ih hstep).trans_eq ?_
    rw [Nat.cast_succ, Nat.cast_mul (2 : ℕ) m, Nat.cast_ofNat]
    dsimp only [m,C]
    ring

/-- A signed reading bounded above by one may be positive only on t-rough
partners. The price of each further dyadic band is linear in M, and the
complete-period remainder is paid on a geometric sum of band endpoints. -/
theorem terminal_cost_bound {x : ℝ} {R t D M : ℕ} {y : ℕ → ℝ}
    (hr : 2 ≤ R) (ht : R ≤ t) (hm : M ≤ (t * 2 ^ D) * (t * 2 ^ D))
    (hn : ∀ p ∈ primeRows x, R < p ∧ p + 2 ≤ M)
    (hy : ∀ p ∈ primeRows x, y p ≤ 1)
    (hs : ∀ p ∈ primeRows x, hits t p ≠ 0 → y p ≤ 0) :
    cost x y ≤ Real.log 4 / Real.log t *
      (D * (64 * (M:ℝ) / (Real.log R)^2) +
        2048 * (R:ℝ)^2 * ((R:ℝ)+1)^2 / (Real.log R)^4 * ((↑(t * 2 ^ D) : ℝ) - t)) := by
  rw [terminal_cost_exact (fun p hp => (hn p hp).2.trans hm) hy hs]
  refine terminal_band_sum (hr.trans ht) (by positivity) (by positivity) _ ?_ D
  intro q hq hqt
  have hcop (r : ℕ) (hpr : r.Prime) (hb : r ≤ R) : ¬ r ∣ q := by
    intro hd
    have := hpr.two_le
    rcases hq.eq_one_or_self_of_dvd r hd with h | h <;> omega
  have hcount := screenedMultipleRows_bound (x := x) (M := M) hr ht hq.two_le hcop
    (fun p hp => (hn p hp).2) (fun p hp _ => (hn p hp).1)
  refine le_trans ?_ (hcount.trans ?_)
  · have hcard : ((screenedMultipleRows x t q).card : ℝ) =
        ∑ p ∈ primeRows x, if p ∈ screenedMultipleRows x t q then (1:ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have he : ((primeRows x).filter fun p => p ∈ screenedMultipleRows x t q) =
          screenedMultipleRows x t q := by
        ext p
        simp [screenedMultipleRows, survivorRows, and_assoc]
      rw [he]
    rw [hcard]
    apply sum_le_sum
    intro p hp
    by_cases he : (p+2).minFac = q
    · rw [if_pos he]
      by_cases hk : hits t p = 0
      · have hd : q ∣ p+2 := he ▸ Nat.minFac_dvd (p+2)
        have hmem : p ∈ screenedMultipleRows x t q :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hk⟩,hd⟩
        rw [if_pos hmem, excess]
        have hb : 0 ≤ primeBit (p+2) := by unfold primeBit; split <;> norm_num
        exact max_le (by linarith [hy p hp]) zero_le_one
      · have hb : 0 ≤ primeBit (p+2) := by unfold primeBit; split <;> norm_num
        rw [excess, max_eq_right (sub_nonpos.mpr ((hs p hp hk).trans hb))]
        split <;> norm_num
    · rw [if_neg he]
      split <;> norm_num
  · have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hj : (↑(M / q) : ℝ) ≤ (M:ℝ) / q := by
      rw [le_div_iff₀ hq0]
      exact_mod_cast Nat.div_mul_le_self M q
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ 64 * ((M:ℝ)/q) / (Real.log R)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num)) (sq_nonneg _)
      _ = _ := by ring

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.screenedMultipleRows_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms screenedMultipleRows_bound

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.terminal_cost_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_cost_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.terminal_cost_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal_cost_bound

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
