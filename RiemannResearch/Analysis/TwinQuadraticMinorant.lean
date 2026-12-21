/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinLiouvilleOddSquare
import RiemannResearch.Analysis.TwinLiouvilleScreen
import RiemannResearch.Analysis.TwinSieveExcess
import RiemannResearch.Analysis.TwinSurvivorSieve
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# A quadratic minorant without a Liouville weight at shift two

Use all distinct pairs of small prime divisors in the ordered-pair argument
from the centered tent note. Under the quartic cutoff only rows with two
distinct small divisors lose credit. Each loses one third of its weight.
No assertion of an independent positive signed sum is made here.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {p z M R : ℕ} {x : ℝ} {y : ℕ → ℝ}

/-- Number of distinct prime divisors up through the inclusive square root. -/
def rootHits (p : ℕ) := hits (Nat.sqrt (p + 2)) p

/-- The inner polynomial is 1 - d + (2/3) choose(d,2). -/
def quadraticMinorant (z : ℕ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if hits z p = 0 then
    y p * (1 - (rootHits p : ℝ)) * (3 - (rootHits p : ℝ)) / 3
  else 0

private lemma root_list (p : ℕ) :
    rootHits p = ((p + 2).primeFactorsList.toFinset.filter fun q => q*q ≤ p + 2).card := by
  unfold rootHits hits
  congr 1
  ext q
  rw [mem_filter,mem_Icc,Nat.le_sqrt,mem_filter,List.mem_toFinset,
    Nat.mem_primeFactorsList (by omega : p + 2 ≠ 0)]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1.two_le,h.2⟩,h.1⟩⟩

private lemma list_lower {l : List ℕ} (h : ∀ q ∈ l, z < q) :
    (z+1)^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,pow_succ,mul_comm,List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun q hq => h q (by simp [hq]))

private lemma short_list (hk : hits z p = 0) (hn : p + 2 ≤ z ^ 4) :
    (p + 2).primeFactorsList.length ≤ 3 := by
  have h := list_lower (z := z) (l := (p + 2).primeFactorsList) fun _ hq =>
    survivor_factor_gt hk (Nat.prime_of_mem_primeFactorsList hq)
      (Nat.dvd_of_mem_primeFactorsList hq)
  rw [Nat.prod_primeFactorsList (by omega : p + 2 ≠ 0)] at h
  by_contra! h4
  have hs := Nat.pow_le_pow_right (by omega : 0 < z+1)
    (show 4 ≤ (p + 2).primeFactorsList.length by omega)
  exact (Nat.pow_lt_pow_left (by omega : z < z+1) (by decide : (4 : ℕ) ≠ 0)).not_ge
    (hs.trans (h.trans hn))

private lemma two_list (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (([a,b] : List ℕ).toFinset.filter fun q => q*q ≤ a*b).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro q hq r hr
  simp only [mem_filter,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hq hr
  obtain ⟨hq,h1⟩ := hq
  obtain ⟨hr,h2⟩ := hr
  rcases hq with rfl|rfl <;> rcases hr with h|h <;> subst r
  · rfl
  · exact le_antisymm (Nat.le_of_mul_le_mul_left h1 ha)
      (Nat.le_of_mul_le_mul_right h2 hb)
  · exact le_antisymm (Nat.le_of_mul_le_mul_right h1 hb)
      (Nat.le_of_mul_le_mul_left h2 ha)
  · rfl

private lemma triple_small {a b c : ℕ} (hz : 2 ≤ z)
    (hb : z < b) (hc : z < c) (hm : a * (b * c) ≤ z ^ 4) : a*a ≤ a * (b * c) := by
  have hs := Nat.mul_le_mul hb.le hc.le
  have ht : a ≤ z*z := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < z*z)
    exact (Nat.mul_le_mul_left a hs).trans
      (hm.trans (by rw [show z ^ 4 = z*z*(z*z) by ring]))
  exact Nat.mul_le_mul_left a (ht.trans hs)

/-- Every exceptional row has an actual repeated prime and odd multiplicity. -/
theorem rootHits_two_square (hz : 2 ≤ z) (hk : hits z p = 0)
    (hn : p + 2 ≤ z ^ 4) (hd : rootHits p = 2) :
    (p + 2).primeFactorsList.length = 3 ∧
      ∃ q : ℕ, q.Prime ∧ z < q ∧ q*q ∣ p + 2 := by
  have hlen := short_list hk hn
  have he := Nat.prod_primeFactorsList (by omega : p + 2 ≠ 0)
  have hf : ∀ q ∈ (p + 2).primeFactorsList, Nat.Prime q ∧ z < q := fun _ hq =>
    ⟨Nat.prime_of_mem_primeFactorsList hq, survivor_factor_gt hk
      (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)⟩
  rw [root_list] at hd
  have hlow := (Finset.card_filter_le (p + 2).primeFactorsList.toFinset (fun q => q*q ≤ p + 2)).trans
    (List.toFinset_card_le (p + 2).primeFactorsList)
  rw [hd] at hlow
  generalize (p + 2).primeFactorsList = l at hlen he hf hd hlow ⊢
  match l with
  | [] => simp at hlow
  | [_] => simp at hlow
  | [a,b] =>
    simp only [List.prod_cons,List.prod_nil,mul_one] at he
    have h := two_list a b (hf a (by simp)).1.pos (hf b (by simp)).1.pos
    rw [he,hd] at h
    omega
  | [a,b,c] =>
    refine ⟨rfl,?_⟩
    obtain ⟨ha,ha'⟩ := hf a (by simp)
    obtain ⟨hb,hb'⟩ := hf b (by simp)
    obtain ⟨hc,hc'⟩ := hf c (by simp)
    simp only [List.prod_cons,List.prod_nil,mul_one] at he
    rw [← he] at hn hd ⊢
    by_cases hab : a = b
    · subst b
      exact ⟨a,ha,ha',c,by ring⟩
    by_cases hac : a = c
    · subst c
      exact ⟨a,ha,ha',b,by ring⟩
    by_cases hbc : b = c
    · subst c
      exact ⟨b,hb,hb',a,by ring⟩
    have h1 := triple_small hz hb' hc' hn
    have h2 : b*b ≤ a * (b * c) := by
      rw [mul_left_comm a b c]
      exact triple_small hz ha' hc' (by rwa [mul_left_comm b a c])
    have h3 : c*c ≤ a * (b * c) := by
      rw [mul_comm b c,mul_left_comm a c b]
      exact triple_small hz ha' hb' (by rwa [mul_left_comm c a b,mul_comm c b])
    have hall : ([a,b,c] : List ℕ).toFinset.filter (fun q => q*q ≤ a * (b * c)) =
        [a,b,c].toFinset := by
      apply filter_true_of_mem
      intro q hq
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl <;> assumption
    rw [hall,List.toFinset_card_of_nodup (l := [a,b,c]) (by simp [hab,hac,hbc])] at hd
    simp at hd
  | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega

/-- Exact signed identity, including all prime partners. -/
theorem quadraticMinorant_row (hlo : z < p + 2) (hn : p + 2 ≤ z ^ 4)
    (y : ℕ → ℝ) :
    y p * primeBit (p + 2) - quadraticMinorant z y p =
      if hits z p = 0 ∧ rootHits p = 2 then y p / 3 else 0 := by
  by_cases hc : (p + 2).Prime
  · have hr : rootHits p = 0 := hits_zero (Nat.sqrt_lt_self (by omega : 1 < p + 2)) hc
    norm_num [primeBit,hc,quadraticMinorant,hits_zero hlo hc,hr]
  rw [primeBit,if_neg hc,mul_zero,quadraticMinorant]
  by_cases hk : hits z p = 0
  · have hpos : 0 < rootHits p := by
      have hp := Nat.minFac_prime (show p + 2 ≠ 1 by omega)
      exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,
        Nat.le_sqrt.mpr (by simpa only [sq] using
          Nat.minFac_sq_le_self (by omega : 0 < p + 2) hc)⟩,hp,Nat.minFac_dvd _⟩⟩
    have hmax : rootHits p ≤ 3 := by
      rw [root_list]
      exact (Finset.card_filter_le _ _).trans
        ((List.toFinset_card_le _).trans (short_list hk hn))
    rcases (show rootHits p = 1 ∨ rootHits p = 2 ∨ rootHits p = 3 by omega)
      with h|h|h <;> norm_num [hk,h]
    ring
  · simp [hk]

/-- Zero positive excess under the quartic cutoff. -/
theorem quadraticMinorant_cost
    (hn : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ z ^ 4)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    cost x (quadraticMinorant z y) = 0 := by
  apply sum_eq_zero
  intro p hp
  rw [excess,max_eq_right]
  apply sub_nonpos.mpr
  have h : 0 ≤ y p * primeBit (p + 2) - quadraticMinorant z y p := by
    rw [quadraticMinorant_row (hn p hp).1 (hn p hp).2]
    split
    · exact div_nonneg (hy p hp).1 (by norm_num)
    · exact le_rfl
  have hb : 0 ≤ primeBit (p + 2) := by unfold primeBit; split <;> norm_num
  exact (sub_nonneg.mp h).trans (mul_le_of_le_one_left hb (hy p hp).2)

/-- Two-form sieve for the only negative contribution. -/
theorem quadraticMinorant_loss (hr : 2 ≤ R) (hrz : R ≤ z)
    (hn : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ M ∧ p + 2 ≤ z ^ 4)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    3 * ((∑ p ∈ primeRows x, y p * primeBit (p + 2)) - credit x (quadraticMinorant z y)) ≤
      Real.log 4 / Real.log z * (2 * ((M : ℝ) * squareSieveLoss R z) / z) := by
  classical
  let v := z * 2^M
  let T := (band z v).biUnion (oddSquareRows x z)
  let S := (primeRows x).filter fun p => hits z p = 0 ∧ rootHits p = 2
  have hs : S ⊆ T := by
    intro p hp
    obtain ⟨h,hk,hd⟩ := mem_filter.mp hp
    obtain ⟨hl,q,hq,hzq,hdiv⟩ := rootHits_two_square (hr.trans hrz) hk (hn p h).2.2 hd
    have hqv : q ≤ v := (Nat.le_of_dvd (by omega : 0 < p + 2)
      ((dvd_mul_right q q).trans hdiv)).trans ((hn p h).2.1.trans
        ((Nat.lt_two_pow_self (n := M)).le.trans (Nat.le_mul_of_pos_left _ (by omega))))
    refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzq,hqv⟩,hq⟩,?_⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h,hk⟩,hdiv⟩,by rw [hl]⟩
  have hb := band_reciprocal_bound (hr.trans hrz) (D := M) (v := v) rfl
    (fun q => ((oddSquareRows x z q).card : ℝ))
    (A := (M : ℝ) * squareSieveLoss R z) (B := 0)
    (by unfold squareSieveLoss; positivity) (le_refl 0)
    (fun q hq => by
      obtain ⟨hi,hqp⟩ := mem_filter.mp hq
      rw [add_zero]
      exact oddSquareRows_cap hr hrz hqp (mem_Ioc.mp hi).1 (fun p hp => (hn p hp).2.1))
  rw [zero_mul,add_zero] at hb
  have hc : S.card ≤ ∑ q ∈ band z v, (oddSquareRows x z q).card :=
    (card_le_card hs).trans card_biUnion_le
  have hc' : (S.card : ℝ) ≤ ∑ q ∈ band z v, ((oddSquareRows x z q).card : ℝ) := by
    exact_mod_cast hc
  refine le_trans ?_ (hc'.trans hb)
  rw [credit,← sum_sub_distrib,Finset.mul_sum]
  have he : (S.card : ℝ) = ∑ p ∈ primeRows x,
      if hits z p = 0 ∧ rootHits p = 2 then (1 : ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  apply sum_le_sum
  intro p hp
  rw [quadraticMinorant_row (hn p hp).1 (hn p hp).2.2]
  split
  · linarith only [(hy p hp).2]
  · rw [mul_zero]

/-- Exact block identity: the only deficit is the retained weighted
square-repetition support. -/
theorem quadraticMinorant_credit_exact
    (hn : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ z ^ 4) :
    (∑ p ∈ primeRows x, y p * primeBit (p + 2)) - credit x (quadraticMinorant z y) =
      ∑ p ∈ primeRows x, if hits z p = 0 ∧ rootHits p = 2 then y p / 3 else 0 := by
  rw [credit, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  exact quadraticMinorant_row (hn p hp).1 (hn p hp).2 y

/-- The signed credit is bounded below by the square-repetition loss.
This keeps every proper prime-power row and uses no average over shifts. -/
theorem quadraticMinorant_credit_lower (hr : 2 ≤ R) (hrz : R ≤ z)
    (hn : ∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ M ∧ p + 2 ≤ z ^ 4)
    (hy : ∀ p ∈ primeRows x, 0 ≤ y p ∧ y p ≤ 1) :
    -(Real.log 4 / Real.log z * (2 * ((M : ℝ) * squareSieveLoss R z) / z)) / 3 ≤
      credit x (quadraticMinorant z y) := by
  have hl := quadraticMinorant_loss hr hrz hn hy
  have ht : 0 ≤ ∑ p ∈ primeRows x, y p * primeBit (p + 2) := by
    apply sum_nonneg
    intro p hp
    have hb : 0 ≤ primeBit (p + 2) := by
      unfold primeBit
      split <;> norm_num
    exact mul_nonneg (hy p hp).1 hb
  linarith

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.rootHits_two_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rootHits_two_square

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.quadraticMinorant_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadraticMinorant_row

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.quadraticMinorant_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadraticMinorant_cost

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.quadraticMinorant_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadraticMinorant_loss

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.quadraticMinorant_credit_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadraticMinorant_credit_exact

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.quadraticMinorant_credit_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quadraticMinorant_credit_lower

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
