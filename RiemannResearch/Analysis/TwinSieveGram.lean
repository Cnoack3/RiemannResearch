/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.TwinPairSieve
import RiemannResearch.Analysis.TwinSieveMass
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega

/-!
# Complete means for the two-form sieve

Use products of centered hit indicators for the two linear forms.
The squared upper bound is the Selberg sieve strategy of TwinPairSieve
(see Gyujin Oh, https://web.math.princeton.edu/~gyujino/Selbergsieve.pdf,
Theorem 1.1). We calculate the complete means by translating one prime
coordinate at a time. No distribution theorem for primes is needed.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen

private lemma translate_sum (P h : ℕ) (f : ℕ → ℝ) (hf : ∀ i, f (P + i) = f i) :
    ∑ i ∈ range P, f (h+i) = ∑ i ∈ range P, f i := by
  have he := sum_range_add f h P
  rw [Nat.add_comm h P, sum_range_add] at he
  simp_rw [hf] at he
  linarith

private lemma factor_sum (P : ℕ) (S : Finset ℕ) (f : ∀ p : ℕ, ZMod p → ℝ) (v : ℕ → ℝ)
    (hs : ∀ p ∈ S, p.Prime ∧ p ∣ P)
    (hv : ∀ p ∈ S, ∀ [Fact p.Prime], ∑ z : ZMod p, f p z = (p : ℝ) * v p) :
    ∑ i ∈ range P, (∏ p ∈ S, f p (↑(i+1))) = (P : ℝ) * ∏ p ∈ S, v p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hps := hs p (mem_insert_self _ _)
    let inst : Fact p.Prime := ⟨hps.1⟩
    have ht (r) (hr : r ∈ S) := hs r (mem_insert_of_mem hr)
    have hi := ih ht (fun r hr => hv r (mem_insert_of_mem hr))
    let m := ∏ r ∈ S, r
    have hm : (m : ZMod p) ≠ 0 := by
      intro he
      have hm0 : m ≠ 0 := prod_ne_zero_iff.mpr fun r hr => (ht r hr).1.ne_zero
      have hmem := hps.1.mem_primeFactors ((ZMod.natCast_eq_zero_iff m p).mp he) hm0
      have heq : m.primeFactors = S := Nat.primeFactors_prod fun r hr => (ht r hr).1
      exact hp (heq ▸ hmem)
    let F := fun i : ℕ => ∏ r ∈ insert p S, f r (↑(i+1))
    have hper (i : ℕ) : F (P+i) = F i := by
      apply prod_congr rfl
      intro r hr
      rw [add_assoc, Nat.cast_add, (ZMod.natCast_eq_zero_iff P r).mpr (hs r hr).2, zero_add]
    have hrow (i : ℕ) : ∑ z : ZMod p, F (z.val*m+i) =
        ((p : ℝ) * v p) * ∏ r ∈ S, f r (↑(i+1)) := by
      let T : ZMod p → ZMod p := fun z => z * (m : ZMod p) + ↑(i+1)
      have hinj : Function.Injective T := fun a b h => mul_right_cancel₀ hm (add_right_cancel h)
      let e : ZMod p ≃ ZMod p := Equiv.ofBijective T (Finite.injective_iff_bijective.mp hinj)
      rw [← hv p (mem_insert_self _ _), ← Equiv.sum_comp e (f p), sum_mul]
      apply sum_congr rfl
      intro z _
      unfold F
      rw [prod_insert hp]
      congr 1
      · change f p _ = f p (T z)
        rw [add_assoc, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      · apply prod_congr rfl
        intro r hr
        have hd : r ∣ m := dvd_prod_of_mem (fun n : ℕ => n) hr
        rw [add_assoc, Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff m r).mpr hd,
          mul_zero, zero_add]
    have htot := sum_congr (show range P = range P from rfl) (fun i _ => hrow i)
    rw [sum_comm, ← mul_sum, hi] at htot
    simp_rw [translate_sum P _ F hper] at htot
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at htot
    rw [prod_insert hp]
    apply mul_left_cancel₀ (show (p : ℝ) ≠ 0 by exact_mod_cast hps.1.ne_zero)
    exact htot.trans (by ring)

private def atom (q p : ℕ) (z : ZMod p) : ℝ :=
  2 / (p : ℝ) - if z = 0 ∨ (q : ZMod p)*z = 2 then 1 else 0

private lemma atom_sum {q p : ℕ} [Fact p.Prime] (hn : ¬ p ∣ 2) (hq : ¬ p ∣ q) :
    ∑ z : ZMod p, atom q p z = 0 := by
  have hq' : (q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q p).mp hq
  have h2 : (2 : ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hn)
  let a := (2 : ZMod p) / ((q : ZMod p))
  have ha : a ≠ 0 := div_ne_zero h2 hq'
  have hid (z : ZMod p) : atom q p z = 2 / (p : ℝ) -
      ((if z = 0 then 1 else 0) + (if z = a then 1 else 0)) := by
    have he : (q : ZMod p)*z = 2 ↔ z = a := by
      rw [mul_comm, eq_div_iff hq']
    unfold atom
    simp only [he]
    by_cases hz : z = a
    · simp [hz, ha]
    · simp [hz]
  simp_rw [hid]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp
  <;> field_simp
  <;> ring

private lemma atom_sq_sum {q p : ℕ} [Fact p.Prime] (hn : ¬ p ∣ 2) (hq : ¬ p ∣ q) :
    ∑ z : ZMod p, atom q p z * atom q p z = (p : ℝ) * (2/p * (1 - 2/p)) := by
  have he (z : ZMod p) : atom q p z * atom q p z =
      (2 * (2/(p : ℝ)) - 1) * atom q p z + 2/p * (1 - 2/p) := by
    unfold atom
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, atom_sum hn hq, mul_zero, zero_add, sum_const,
    card_univ, ZMod.card, nsmul_eq_mul]

/-- A centered indicator product, supported on odd squarefree indices. -/
def sieveWeight (d : ℕ) (D : Finset ℕ) : ℝ :=
  if (¬ 2 ∣ d) ∧ Squarefree d then
    ∏ p ∈ d.primeFactors, (2/(p : ℝ) - if p ∈ D then 1 else 0)
  else 0

private lemma ratio_bounds {p : ℕ} (hp : p.Prime) : 0 ≤ 2/(p : ℝ) ∧ 2/(p : ℝ) ≤ 1 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact ⟨by positivity, (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)⟩

theorem sieveWeight_bound (d : ℕ) (D : Finset ℕ) : |sieveWeight d D| ≤ 1 := by
  unfold sieveWeight
  split
  · rw [Finset.abs_prod]
    apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro p hp
    obtain ⟨h1,h2⟩ := ratio_bounds (Nat.prime_of_mem_primeFactors hp)
    rw [abs_le]
    split <;> constructor <;> linarith
  · simp

private lemma weight_eq {q d : ℕ} (hq : 2 ≤ q) (hd : (¬ 2 ∣ d) ∧ Squarefree d) (i : ℕ) :
    sieveWeight d (pairHits q d i) = ∏ p ∈ d.primeFactors, atom q p (↑(i+1)) := by
  rw [sieveWeight, if_pos hd]
  apply prod_congr rfl
  intro p hp
  have h1 := (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 := Nat.le_of_mem_primeFactors hp
  have h3 := Nat.dvd_of_mem_primeFactors hp
  have hb : 2 ≤ q*(i+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    nlinarith
  have he : p ∣ q*(i+1)-2 ↔ (q : ZMod p)*↑(i+1) = 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hb, sub_eq_zero, Nat.cast_mul]
    norm_num
  simp only [atom, pairHits, mem_filter, mem_Icc, h1, h2, h3, true_and, he,
    ZMod.natCast_eq_zero_iff]

private def coord (q : ℕ) (A : Finset ℕ) (p : ℕ) (z : ZMod p) : ℝ :=
  if p ∈ A then atom q p z else 1

private lemma extend_prod (q i : ℕ) {A S : Finset ℕ} (h : A ⊆ S) :
    (∏ p ∈ A, atom q p (↑(i+1))) = ∏ p ∈ S, coord q A p (↑(i+1)) := by
  have one : ∀ p ∈ S, p ∉ A → coord q A p (↑(i+1)) = 1 := fun p _ hp => by simp [coord, hp]
  rw [← prod_subset h one]
  exact prod_congr rfl fun p hp => by simp [coord, hp]

private def moment (A B : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ A then (if p ∈ B then 2/p * (1 - 2/p) else 0)
  else (if p ∈ B then 0 else 1)

private lemma gram_entry {q d e R : ℕ} (hq : 2 ≤ q)
    (hr : ∀ p : ℕ, p.Prime → p ≤ R → ¬ p ∣ q) (hdq : d ≤ R) (heq : e ≤ R)
    (hd : (¬ 2 ∣ d) ∧ Squarefree d) (he : (¬ 2 ∣ e) ∧ Squarefree e) :
    (∑ i ∈ range (d*e), sieveWeight d (pairHits q d i) * sieveWeight e (pairHits q e i)) /
      ↑(d*e) = ∏ p ∈ d.primeFactors ∪ e.primeFactors, moment d.primeFactors e.primeFactors p := by
  let A := d.primeFactors
  let B := e.primeFactors
  let S := A ∪ B
  let f := fun (p : ℕ) (z : ZMod p) => coord q A p z * coord q B p z
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ∣ d*e ∧ ¬ p ∣ 2 ∧ ¬ p ∣ q := by
    have hx : p.Prime ∧ p ∣ d*e ∧ p ≠ 2 ∧ p ≤ R := by
      rcases mem_union.mp hp with h | h
      · have ht := Nat.dvd_of_mem_primeFactors h
        exact ⟨Nat.prime_of_mem_primeFactors h, dvd_mul_of_dvd_left ht _,
          fun h2 => hd.1 (h2 ▸ ht), le_trans (Nat.le_of_mem_primeFactors h) hdq⟩
      · have ht := Nat.dvd_of_mem_primeFactors h
        exact ⟨Nat.prime_of_mem_primeFactors h, dvd_mul_of_dvd_right ht _,
          fun h2 => he.1 (h2 ▸ ht), le_trans (Nat.le_of_mem_primeFactors h) heq⟩
    obtain ⟨h1,h2,h3,h4⟩ := hx
    have h5 := h1.two_le
    exact ⟨h1,h2,fun hh => by have := Nat.le_of_dvd (by decide : 0 < 2) hh; omega,
      hr p h1 h4⟩
  have hv (p) (hp : p ∈ S) [Fact p.Prime] :
      ∑ z : ZMod p, f p z = (p : ℝ) * moment A B p := by
    obtain ⟨_,_,hn,ht⟩ := hs p hp
    by_cases ha : p ∈ A <;> by_cases hb : p ∈ B <;>
      simp [f, coord, moment, ha, hb, atom_sum hn ht, atom_sq_sum hn ht, ZMod.card]
  have h := factor_sum (d*e) S f (moment A B)
    (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩) hv
  have hd0 := hd.2.ne_zero
  have he0 := he.2.ne_zero
  apply (div_eq_iff (show (↑(d*e) : ℝ) ≠ 0 by positivity)).mpr
  rw [mul_comm _ (↑(d*e) : ℝ)]
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  rw [weight_eq hq hd, weight_eq hq he,
    extend_prod q i (show A ⊆ S from subset_union_left),
    extend_prod q i (show B ⊆ S from subset_union_right), ← prod_mul_distrib]

private lemma weight_empty {d : ℕ} (hd : (¬ 2 ∣ d) ∧ Squarefree d) :
    sieveWeight d ∅ = ∏ p ∈ d.primeFactors, 2/(p : ℝ) := by
  simp [sieveWeight, hd.1, hd.2]

/-- The complete-period quadratic form is bounded by the surviving mass. -/
theorem pairGram_le_weight_of_rough {q R : ℕ} (hq : 2 ≤ q)
    (hr : ∀ p : ℕ, p.Prime → p ≤ R → ¬ p ∣ q) :
    pairGram sieveWeight q R ≤ ∑ d ∈ Icc 1 R, sieveWeight d ∅ := by
  unfold pairGram
  apply sum_le_sum
  intro d hd
  by_cases h : (¬ 2 ∣ d) ∧ Squarefree d
  · have hdq := (mem_Icc.mp hd).2
    rw [sum_eq_single_of_mem d hd]
    · rw [gram_entry hq hr hdq hdq h h, union_idempotent, weight_empty h]
      have hu (p) (hp : p ∈ d.primeFactors) :
          0 ≤ moment d.primeFactors d.primeFactors p ∧
          moment d.primeFactors d.primeFactors p ≤ 2/p := by
        obtain ⟨ha,hb⟩ := ratio_bounds (Nat.prime_of_mem_primeFactors hp)
        simp only [moment, if_pos hp]
        exact ⟨mul_nonneg ha (sub_nonneg.mpr hb), mul_le_of_le_one_right ha (by linarith)⟩
      exact prod_le_prod (fun p hp => (hu p hp).1) (fun p hp => (hu p hp).2)
    · intro e he hne
      by_cases h' : (¬ 2 ∣ e) ∧ Squarefree e
      · rw [gram_entry hq hr hdq (mem_Icc.mp he).2 h h']
        have hdiff : d.primeFactors ≠ e.primeFactors := by
          intro heq
          apply hne
          calc
            e = ∏ p ∈ e.primeFactors, p := (Nat.prod_primeFactors_of_squarefree h'.2).symm
            _ = ∏ p ∈ d.primeFactors, p := by rw [heq]
            _ = d := Nat.prod_primeFactors_of_squarefree h.2
        obtain ⟨p,hp⟩ : ∃ p, ¬ (p ∈ d.primeFactors ↔ p ∈ e.primeFactors) :=
          not_forall.mp (fun hall => hdiff (Finset.ext hall))
        by_cases ha : p ∈ d.primeFactors
        · have hb : p ∉ e.primeFactors := fun hh => hp (iff_of_true ha hh)
          exact prod_eq_zero (mem_union.mpr (Or.inl ha)) (by simp [moment, ha, hb])
        · have hb : p ∈ e.primeFactors := by by_contra hh; exact hp (iff_of_false ha hh)
          exact prod_eq_zero (mem_union.mpr (Or.inr hb)) (by simp [moment, ha, hb])
      · simp only [sieveWeight, if_neg h', mul_zero, sum_const_zero, zero_div]
  · simp only [sieveWeight, if_neg h, zero_mul, sum_const_zero, zero_div, le_refl]

/-- The auxiliary prime case of the complete-period estimate. -/
theorem pairGram_le_weight {q R : ℕ} (hq : q.Prime) (hr : R < q) :
    pairGram sieveWeight q R ≤ ∑ d ∈ Icc 1 R, sieveWeight d ∅ := by
  apply pairGram_le_weight_of_rough hq.two_le
  intro p hp hpR hd
  have := hp.two_le
  rcases hq.eq_one_or_self_of_dvd p hd with h | h <;> omega

/-- The empty-set values dominate the previously estimated divisor mass. -/
theorem sieveMass_le_weight (R : ℕ) :
    sieveMass R ≤ ∑ d ∈ Icc 1 R, sieveWeight d ∅ := by
  rw [sieveMass, sum_filter]
  apply sum_le_sum
  intro d hd
  split
  next h =>
    rw [weight_empty h]
    have h0 : d ≠ 0 := by have := (mem_Icc.mp hd).1; omega
    have hcard : d.divisors.card ≤ d.primeFactors.powerset.card := by
      apply card_le_card_of_injOn Nat.primeFactors
      · intro n hn
        exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp hn).1 h0)
      · intro a ha b hb hab
        have ha' := h.2.squarefree_of_dvd (Nat.mem_divisors.mp ha).1
        have hb' := h.2.squarefree_of_dvd (Nat.mem_divisors.mp hb).1
        exact (Nat.prod_primeFactors_of_squarefree ha').symm.trans
          ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) hab).trans
            (Nat.prod_primeFactors_of_squarefree hb'))
    rw [card_powerset] at hcard
    rw [prod_div_distrib, prod_const, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h.2,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  next h => simp only [sieveWeight, if_neg h, le_refl]

/-- Convert a centered square majorant to a numerical count. -/
theorem pair_count_log_bound {q R N K : ℕ} (hr2 : 2 ≤ R)
    (hgram : pairGram sieveWeight q R ≤ ∑ d ∈ Icc 1 R, sieveWeight d ∅)
    (h : (N : ℝ) * (∑ d ∈ Icc 1 R, sieveWeight d ∅)^2 ≤
      (K : ℝ) * pairGram sieveWeight q R + 2 * (∑ d ∈ Icc 1 R, (d : ℝ) * 1)^2) :
    (N : ℝ) ≤ 64 * (K : ℝ) / (Real.log R)^2 +
        2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4 := by
  let G := ∑ d ∈ Icc 1 R, sieveWeight d ∅
  let L := Real.log R
  let J : ℝ := ↑K
  have hl : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hg : L^2/64 ≤ G := (sieveMass_lower (by omega : 1 ≤ R)).trans (sieveMass_le_weight R)
  have hg0 : 0 < G := lt_of_lt_of_le (by positivity) hg
  have hj : 0 ≤ J := by unfold J; positivity
  have hsum (n : ℕ) : (∑ d ∈ Icc 1 n, (d : ℝ) * 1) = (n : ℝ) * (n+1) / 2 := by
    induction n with
    | zero => simp
    | succ k ih =>
      have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
        ext i
        simp only [mem_insert, mem_Icc]
        omega
      rw [he, sum_insert (by simp), ih, Nat.cast_succ]
      ring
  rw [hsum] at h
  let E := 2 * ((R : ℝ) * (R+1) / 2)^2
  have he : 0 ≤ E := by unfold E; positivity
  calc
    _ ≤ (J*G + E) / G^2 := (le_div_iff₀ (by positivity : 0 < G^2)).mpr
      (h.trans (add_le_add (mul_le_mul_of_nonneg_left hgram hj)
        (le_refl _)))
    _ = J/G + E/G^2 := by field_simp
    _ ≤ J/(L^2/64) + E/(L^2/64)^2 :=
      add_le_add (div_le_div_of_nonneg_left hj (by positivity) hg)
        (div_le_div_of_nonneg_left he (by positivity) (pow_le_pow_left₀ (by positivity) hg 2))
    _ = _ := by
      change _ = 64 * J / L^2 + 2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / L^4
      unfold E
      field_simp
      ring

/-- A finite upper bound on the actual mixed leakage count, uniform in q. -/
theorem mixedLeaks_log_bound {x : ℝ} {q t u R M : ℕ} (hq : q.Prime) (ht : t < q)
    (hr : R ≤ t) (hr2 : 2 ≤ R) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M) :
    ((mixedLeaks x t u q).card : ℝ) ≤
      64 * ↑(M / (q*q)) / (Real.log R)^2 +
        2048 * (R : ℝ)^2 * ((R : ℝ)+1)^2 / (Real.log R)^4 := by
  have hsq : 2 ≤ q*q := by have := hq.two_le; nlinarith
  have hcop (p : ℕ) (hp : p.Prime) (hb : p ≤ R) : ¬ p ∣ q*q := by
    intro hd
    have hd' := (hp.dvd_mul.mp hd).elim id id
    have := hp.two_le
    rcases hq.eq_one_or_self_of_dvd p hd' with h | h <;> omega
  exact pair_count_log_bound hr2 (pairGram_le_weight_of_rough hsq hcop)
    (mixedLeaks_sieve (u := u) sieveWeight hq.two_le hr hn (fun _ => 1)
      (fun _ _ _ => sieveWeight_bound _ _))

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.sieveWeight_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sieveWeight_bound

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.pairGram_le_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairGram_le_weight

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.sieveMass_le_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sieveMass_le_weight

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.mixedLeaks_log_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixedLeaks_log_bound

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
