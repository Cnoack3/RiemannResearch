/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinMobiusMoving
import RiemannResearch.Analysis.TwinMobiusRate
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.OneOrdinateTwinCriterion
import RiemannResearch.Analysis.PrimeWordSampling
import RiemannResearch.Analysis.PrimeWordTowerMoments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-!
# Composite partners at depth three give smaller twins

One cubic curve covers the leakage. The weighted bound can use the entire
prime band without testing for twins. Retaining the smaller twin condition
also gives a witness from a single positive row. Positive credit on
unbounded windows is still an open arithmetic input.
-/

noncomputable section
open Filter Finset
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {m p : ℕ} {y : ℕ → ℝ}

def smallTwins (m : ℕ) := (band m (2*m)).filter fun a => (a+2).Prime

def cubicRows (S : Finset ℕ) : Finset ℕ :=
  (S ×ˢ range 2).image fun z => z.1 * ((z.1+2) * (z.1+2*(z.2+2))) - 2

/-- Exclude the two larger offset patterns by the strict cube inequality. -/
theorem three_leak (hm : 13 ≤ m) (hp : p ∈ primeRows (cubeWindow m))
    (hn : ¬ (p+2).Prime) (hw : moving m 3 y p ≠ 0) :
    ∃ a ∈ smallTwins m, ∃ v : ℕ, 2 ≤ v ∧ v ≤ 3 ∧ p+2 = a * ((a+2) * (a+2*v)) := by
  obtain ⟨a,ha,u,v,hu,hv,hs,he⟩ :=
    moving_offsets (by omega : 2 ≤ m) (by omega : 4*3 ≤ m) hp hn hw
  have hma := (mem_Ioc.mp (mem_filter.mp ha).1).1
  have ha14 : 14 ≤ a := by omega
  have ht : ∀ q ∈ band m (2*m), q ∣ p+2 → p+2 < (q+3)^3 := by
    by_contra hbad
    exact hw (by rw [moving, if_neg hbad])
  have hc := ht a ha (by rw [he]; exact dvd_mul_right _ _)
  rw [he] at hc
  have hpair : u = 1 ∧ 2 ≤ v ∧ v ≤ 3 := by
    by_contra h
    rcases (show (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 4) by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      nlinarith only [hc, ha14, Nat.mul_le_mul_left a ha14]
  obtain ⟨rfl,hlo,hhi⟩ := hpair
  change p+2 = a * ((a+2) * (a+2*v)) at he
  have hb : (a+2).Prime := by
    by_contra hbad
    let q := (a+2).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : a+2 ≠ 1)
    have hq2 : q^2 ≤ a+2 := Nat.minFac_sq_le_self (by omega) hbad
    have hau := (mem_Ioc.mp (mem_filter.mp ha).1).2
    have hqm : q ≤ m := by
      by_contra! hgt
      nlinarith [Nat.mul_le_mul_left q hgt.le, Nat.mul_le_mul_left m hgt.le]
    have hd : q ∣ p+2 := by
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.minFac_dvd _) _) _
    have hpos : 0 < hits m p := card_pos.mpr ⟨q, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hq.two_le,hqm⟩, hq, hd⟩⟩
    exact hw (by rw [moving, if_pos ht, rough, if_neg hpos.ne'])
  exact ⟨a,mem_filter.mpr ⟨ha,hb⟩,v,hlo,hhi,he⟩

theorem three_support (hm : 13 ≤ m) (hp : p ∈ primeRows (cubeWindow m))
    (hy : y p ≤ 1) (he : excess (moving m 3 y) p ≠ 0)
    {S : Finset ℕ} (hS : smallTwins m ⊆ S) : p ∈ cubicRows S := by
  have hw : moving m 3 y p ≤ 1 := by
    unfold moving rough negWeight
    split_ifs <;> first | exact hy | exact zero_le_one
  have hn : ¬ (p+2).Prime := by
    intro h
    exact he (by rw [excess, primeBit, if_pos h, max_eq_right (sub_nonpos.mpr hw)])
  have hnz : moving m 3 y p ≠ 0 := by
    intro h
    exact he (by rw [excess, primeBit, if_neg hn, h, sub_zero, max_self])
  obtain ⟨a,ha,v,hlo,hhi,heq⟩ := three_leak hm hp hn hnz
  refine mem_image.mpr ⟨(a,v-2), mem_product.mpr ⟨hS ha, mem_range.mpr (by omega)⟩, ?_⟩
  change a * ((a+2) * (a+2*(v-2+2))) - 2 = p
  rw [Nat.sub_add_cancel hlo, ← heq, Nat.add_sub_cancel]

theorem three_cost_exact (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1)
    {S : Finset ℕ} (hS : smallTwins m ⊆ S) :
    cost (cubeWindow m) (moving m 3 y) =
      ∑ p ∈ (primeRows (cubeWindow m)).filter (· ∈ cubicRows S), excess (moving m 3 y) p := by
  rw [cost, sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases h : p ∈ cubicRows S
  · rw [if_pos h]
  rw [if_neg h]
  by_contra he
  exact h (three_support hm hp (hy p hp) he hS)

/-- No twin test is needed to evaluate the right hand side. -/
theorem three_weighted (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    cost (cubeWindow m) (moving m 3 y) ≤
      ∑ p ∈ (primeRows (cubeWindow m)).filter (· ∈ cubicRows (band m (2*m))), max (y p) 0 := by
  have hS : smallTwins m ⊆ band m (2*m) := filter_subset _ _
  rw [three_cost_exact hm hy hS]
  apply sum_le_sum
  intro p _
  have hle : moving m 3 y p ≤ max (y p) 0 := by
    unfold moving rough negWeight
    split_ifs <;> first | exact le_max_left _ _ | exact le_max_right _ _
  have hb : 0 ≤ primeBit (p+2) := by unfold primeBit; split <;> norm_num
  exact max_le ((sub_le_self _ hb).trans hle) (le_max_right _ _)

theorem three_cost_card (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) {S : Finset ℕ}
    (hS : smallTwins m ⊆ S) :
    cost (cubeWindow m) (moving m 3 y) ≤ (S.card : ℝ) * 2 := by
  let T := (primeRows (cubeWindow m)).filter (· ∈ cubicRows S)
  have ht : T.card ≤ S.card * 2 := by
    refine (card_le_card (show T ⊆ cubicRows S from fun _ hp => (mem_filter.mp hp).2)).trans ?_
    unfold cubicRows
    apply card_image_le.trans
    simp only [card_product, card_range, le_refl]
  rw [three_cost_exact hm hy hS]
  calc
    _ ≤ ∑ _p ∈ T, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hw : moving m 3 y p ≤ 1 := by
        unfold moving rough negWeight
        split_ifs <;> first | exact hy p (mem_filter.mp hp).1 | exact zero_le_one
      have hb : 0 ≤ primeBit (p+2) := by unfold primeBit; split <;> norm_num
      exact max_le ((sub_le_self _ hb).trans hw) zero_le_one
    _ = (T.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast ht

theorem three_cost_log (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    cost (cubeWindow m) (moving m 3 y) * Real.log m ≤
      (m : ℝ) * Real.log 4 * 2 := by
  have hS : smallTwins m ⊆ band m (2*m) := filter_subset _ _
  have hl : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  refine (mul_le_mul_of_nonneg_right (three_cost_card hm hy hS) hl).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (band_log_le (by omega : 2 ≤ m)) (by norm_num)

/-- A positive reading gives a twin start in the large window or the prime band. -/
theorem three_witness (hm : 13 ≤ m) (hp : p ∈ primeRows (cubeWindow m))
    (hw : moving m 3 y p ≠ 0) :
    (p+2).Prime ∨ (smallTwins m).Nonempty := by
  by_cases hn : (p+2).Prime
  · exact Or.inl hn
  obtain ⟨a,ha,_⟩ := three_leak hm hp hn hw
  exact Or.inr ⟨a,ha⟩

/-- Conditional reduction. The positive-credit input remains open. -/
theorem twins_of_three_credit (y : ℕ → ℕ → ℝ)
    (h : ∃ᶠ m in atTop, 0 < credit (cubeWindow m) (moving m 3 (y m))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p+2).Prime := by
  intro N
  obtain ⟨m,hc,hm⟩ := (h.and_eventually (eventually_ge_atTop (N+13))).exists
  by_contra hbad
  apply (not_le.mpr hc)
  apply sum_nonpos
  intro p hp
  by_contra! hpos
  rcases three_witness (by omega : 13 ≤ m) hp hpos.ne' with hn | ⟨a,ha⟩
  · have hmp := (cubeWindow_rows (by omega : 2 ≤ m) hp).1
    exact hbad ⟨p,by omega,(mem_filter.mp hp).2,hn⟩
  · obtain ⟨ha',ht⟩ := mem_filter.mp ha
    obtain ⟨hi,hprime⟩ := mem_filter.mp ha'
    have hma := (mem_Ioc.mp hi).1
    exact hbad ⟨a,by omega,hprime,ht⟩

/-! ## A single cubic and the exact credit difference -/

def cubicSix (a : ℕ) : ℕ := a * ((a+2) * (a+6)) - 2

/-- The smaller pattern would already pass the depth-two screen. -/
theorem three_single_leak (hm : 13 ≤ m) (hp : p ∈ primeRows (cubeWindow m))
    (hn : ¬ (p+2).Prime) (hw : moving m 3 y p ≠ 0) :
    ∃ a ∈ smallTwins m, (a+6).Prime ∧ cubicSix a = p := by
  obtain ⟨a,ha,v,hlo,hhi,he⟩ := three_leak hm hp hn hw
  obtain ⟨hab,hb⟩ := mem_filter.mp ha
  obtain ⟨hai,hpa⟩ := mem_filter.mp hab
  obtain ⟨hma,ham⟩ := mem_Ioc.mp hai
  have hs : ∀ q ∈ band m (2*m), q ∣ p+2 → p+2 < (q+3)^3 := by
    by_contra hbad
    exact hw (by rw [moving, if_neg hbad])
  have hc : (a+2*v).Prime := by
    by_contra hbad
    let q := (a+2*v).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : a+2*v ≠ 1)
    have hq2 : q^2 ≤ a+2*v := Nat.minFac_sq_le_self (by omega) hbad
    have hqm : q ≤ m := by
      by_contra! hgt
      nlinarith [Nat.mul_le_mul_left q hgt.le, Nat.mul_le_mul_left m hgt.le,
        Nat.mul_le_mul_left m hm]
    have hd : q ∣ p+2 := by
      rw [he]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _) _
    have hpos : 0 < hits m p := card_pos.mpr ⟨q, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hq.two_le,hqm⟩, hq, hd⟩⟩
    exact hw (by rw [moving, if_pos hs, rough, if_neg hpos.ne'])
  have hv : v = 3 := by
    by_contra h
    have hv2 : v = 2 := by omega
    subst v
    have hs2 : ∀ q ∈ band m (2*m), q ∣ p+2 → p+2 < (q+2)^3 := by
      intro q hq hd
      have hpq := (mem_filter.mp hq).2
      have hq2 := hpq.two_le
      rw [he] at hd
      have haq : a ≤ q := by
        rcases hpq.dvd_mul.mp hd with h1 | h23
        · rcases hpa.eq_one_or_self_of_dvd q h1 with e | e <;> omega
        rcases hpq.dvd_mul.mp h23 with h2 | h3
        · rcases hb.eq_one_or_self_of_dvd q h2 with e | e <;> omega
        rcases hc.eq_one_or_self_of_dvd q h3 with e | e <;> omega
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (Nat.add_le_add_right haq 2) 3)
      rw [he]
      nlinarith
    have hz := moving_two_zero (y := y) (by omega : 8 ≤ m) hp hn
    rw [moving, if_pos hs2] at hz
    exact hw (by rw [moving, if_pos hs, hz])
  subst v
  refine ⟨a, ha, hc, ?_⟩
  unfold cubicSix
  change p+2 = a * ((a+2) * (a+6)) at he
  rw [← he, Nat.add_sub_cancel]

/-- Distinct starts have widely separated cubic values. -/
theorem cubicSix_gap {a b : ℕ} (hma : m < a) (hab : a < b) :
    cubicSix a + 3*m^2 < cubicSix b := by
  have h₁ : a * ((a+2) * (a+6)) + 3*m^2 < (a+1) * ((a+1+2) * (a+1+6)) := by
    nlinarith [Nat.pow_le_pow_left hma.le 2]
  have h₂ : (a+1) * ((a+1+2) * (a+1+6)) ≤ b * ((b+2) * (b+6)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have h₃ : 2 ≤ a * ((a+2) * (a+6)) := by
    have h := Nat.mul_le_mul (show 1 ≤ a by omega)
      (Nat.mul_le_mul (show 2 ≤ a+2 by omega) (show 1 ≤ a+6 by omega))
    omega
  unfold cubicSix
  omega

def singleRows (m : ℕ) : Finset ℕ :=
  (primeRows (cubeWindow m)).filter (· ∈ (band m (2*m)).image cubicSix)

/-- The candidate rows can be selected without checking for smaller twins. -/
theorem three_single_support (hm : 13 ≤ m) (hp : p ∈ primeRows (cubeWindow m))
    (hy : y p ≤ 1) (he : excess (moving m 3 y) p ≠ 0) :
    ∃ a ∈ band m (2*m), cubicSix a = p := by
  have hw : moving m 3 y p ≤ 1 := by
    unfold moving rough negWeight
    split_ifs <;> first | exact hy | exact zero_le_one
  have hn : ¬ (p+2).Prime := by
    intro h
    exact he (by rw [excess, primeBit, if_pos h, max_eq_right (sub_nonpos.mpr hw)])
  have hnz : moving m 3 y p ≠ 0 := by
    intro h
    exact he (by rw [excess, primeBit, if_neg hn, h, sub_zero, max_self])
  obtain ⟨a,ha,_,e⟩ := three_single_leak hm hp hn hnz
  exact ⟨a,(mem_filter.mp ha).1,e⟩

theorem three_leak_gap {q : ℕ} (hm : 13 ≤ m)
    (hp : p ∈ primeRows (cubeWindow m)) (hq : q ∈ primeRows (cubeWindow m))
    (hyp : y p ≤ 1) (hyq : y q ≤ 1)
    (hep : excess (moving m 3 y) p ≠ 0) (heq : excess (moving m 3 y) q ≠ 0)
    (hpq : p < q) : p + 3*m^2 < q := by
  obtain ⟨a,ha,ea⟩ := three_single_support hm hp hyp hep
  obtain ⟨b,hb,eb⟩ := three_single_support hm hq hyq heq
  have hma := (mem_Ioc.mp (mem_filter.mp ha).1).1
  have hmb := (mem_Ioc.mp (mem_filter.mp hb).1).1
  rcases lt_trichotomy a b with h | h | h
  · rw [← ea, ← eb]
    exact cubicSix_gap hma h
  · subst b
    omega
  · have := cubicSix_gap hmb h
    omega

theorem three_single_cost (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    cost (cubeWindow m) (moving m 3 y) =
      ∑ p ∈ singleRows m, max (moving m 3 y p) 0 := by
  unfold cost singleRows
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  split
  next ht =>
    obtain ⟨a,ha,e⟩ := mem_image.mp ht
    have ha2 := (mem_filter.mp ha).2.two_le
    have hlt : a < a * ((a+2) * (a+6)) := by
      have h := Nat.mul_le_mul_left a
        (Nat.mul_le_mul (show 2 ≤ a+2 by omega) (show 1 ≤ a+6 by omega))
      omega
    unfold cubicSix at e
    have hn : ¬ (p+2).Prime := by
      intro h
      have he : p+2 = a * ((a+2) * (a+6)) := by omega
      have hd : a ∣ p+2 := by rw [he]; exact dvd_mul_right _ _
      rcases h.eq_one_or_self_of_dvd a hd with h' | h' <;> omega
    rw [excess, primeBit, if_neg hn, sub_zero]
  next ht =>
    by_contra he
    exact ht (mem_image.mpr (three_single_support hm hp (hy p hp) he))

theorem three_two_credit (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), 0 ≤ y p ∧ y p ≤ 1) :
    credit (cubeWindow m) (moving m 3 y) - credit (cubeWindow m) (moving m 2 y) =
      ∑ p ∈ singleRows m, max (moving m 3 y p) 0 := by
  rw [moving_two_exact (by omega : 8 ≤ m) hy, moving_gap (by omega : 2 ≤ m) 3 hy,
    three_single_cost hm (fun p hp => (hy p hp).2)]

theorem three_single_log (hm : 13 ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    cost (cubeWindow m) (moving m 3 y) * Real.log m ≤ (m : ℝ) * Real.log 4 := by
  have hc : (singleRows m).card ≤ (band m (2*m)).card :=
    (card_le_card (show singleRows m ⊆ (band m (2*m)).image cubicSix from
      fun _ hp => (mem_filter.mp hp).2)).trans card_image_le
  have hcost : cost (cubeWindow m) (moving m 3 y) ≤ ((band m (2*m)).card : ℝ) := by
    rw [three_single_cost hm hy]
    calc
      _ ≤ ∑ _p ∈ singleRows m, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        apply max_le _ zero_le_one
        have h := hy p (mem_filter.mp hp).1
        unfold moving rough negWeight
        split_ifs <;> first | exact h | exact zero_le_one
      _ = ((singleRows m).card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hcost
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)))).trans
      (band_log_le (by omega : 2 ≤ m))

/-! ## Short intervals below cubes at variable depth

This cover uses only sizes. Each retained composite has 27 times its
shifted value just below the cube of the sum of its three factors.
-/

variable {h : ℕ}

/-- A union of short intervals, with no primality or divisor tests. -/
def cubeStrip (m h : ℕ) : Finset ℕ :=
  (range (7*m) ×ˢ range (12*m*h^2+1)).image
    fun z => z.1^3 / 27 - z.2 - 2

theorem cubeStrip_card (m h : ℕ) :
    (cubeStrip m h).card ≤ 7*m*(12*m*h^2+1) := by
  unfold cubeStrip
  apply card_image_le.trans
  simp only [card_product, card_range, le_refl]

theorem moving_strip (hm : 2 ≤ m) (hh : 4*h ≤ m)
    (hp : p ∈ primeRows (cubeWindow m)) (hn : ¬ (p+2).Prime)
    (hw : moving m h y p ≠ 0) : p ∈ cubeStrip m h := by
  obtain ⟨a,ha,u,v,_,huv,hs,he⟩ := moving_offsets hm hh hp hn hw
  have hau := (mem_Ioc.mp (mem_filter.mp ha).1).2
  let k := 3*a + 2*(u+v)
  have hk : k < 7*m := by unfold k; omega
  have hlo : 27*(p+2) ≤ k^3 := by
    rw [he]
    unfold k
    have hq : u*v ≤ u^2 + v^2 := by nlinarith [Nat.mul_le_mul_right v huv.le]
    nlinarith only [Nat.mul_le_mul_left a hq, Nat.zero_le ((u+v)^3)]
  have hhi : k^3 ≤ 27*(p+2) + 320*m*h^2 := by
    rw [he]
    unfold k
    have hs2 := Nat.pow_le_pow_left hs.le 2
    have hsm : u+v ≤ m := by omega
    nlinarith only [Nat.mul_le_mul hau hs2, Nat.mul_le_mul hsm hs2, Nat.zero_le (a*u*v)]
  let j := k^3 / 27 - (p+2)
  have hj : j < 12*m*h^2+1 := by
    unfold j
    have heq : 320*m*h^2 = 320*(m*h^2) := by ring
    rw [heq] at hhi
    rw [mul_assoc 12 m (h^2)]
    omega
  refine mem_image.mpr ⟨(k,j), mem_product.mpr ⟨mem_range.mpr hk,mem_range.mpr hj⟩, ?_⟩
  change k^3 / 27 - j - 2 = p
  unfold j
  omega

def outsideStrip (m h : ℕ) (y : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p ∈ cubeStrip m h then 0 else moving m h y p

theorem strip_cost_zero (hm : 2 ≤ m) (hh : 4*h ≤ m)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    cost (cubeWindow m) (outsideStrip m h y) = 0 := by
  apply sum_eq_zero
  intro p hp
  have hw : moving m h y p ≤ 1 := by
    unfold moving rough negWeight
    split_ifs <;> first | exact hy p hp | exact zero_le_one
  by_cases hn : (p+2).Prime
  · have ho : outsideStrip m h y p ≤ 1 := by
      unfold outsideStrip
      split <;> first | exact zero_le_one | exact hw
    rw [excess, primeBit, if_pos hn, max_eq_right (sub_nonpos.mpr ho)]
  have ho : outsideStrip m h y p = 0 := by
    by_cases hz : moving m h y p = 0
    · simp [outsideStrip, hz]
    rw [outsideStrip, if_pos (moving_strip hm hh hp hn hz)]
  rw [excess, primeBit, if_neg hn, ho, sub_zero, max_self]

theorem strip_credit_split (m h : ℕ) (y : ℕ → ℝ) :
    credit (cubeWindow m) (moving m h y) =
      credit (cubeWindow m) (outsideStrip m h y) +
      ∑ p ∈ (primeRows (cubeWindow m)).filter (· ∈ cubeStrip m h), moving m h y p := by
  rw [credit, credit, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hp : p ∈ cubeStrip m h <;> simp [outsideStrip, hp]

theorem strip_credit_loss (h : ℕ)
    (hy : ∀ p ∈ primeRows (cubeWindow m), y p ≤ 1) :
    credit (cubeWindow m) (moving m h y) - credit (cubeWindow m) (outsideStrip m h y) ≤
      ((7*m*(12*m*h^2+1) : ℕ) : ℝ) := by
  let T := (primeRows (cubeWindow m)).filter (· ∈ cubeStrip m h)
  have ht : T.card ≤ 7*m*(12*m*h^2+1) :=
    (card_le_card (show T ⊆ cubeStrip m h from fun _ hp => (mem_filter.mp hp).2)).trans
      (cubeStrip_card m h)
  rw [strip_credit_split, add_sub_cancel_left]
  calc
    _ ≤ ∑ _p ∈ T, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      unfold moving rough negWeight
      split_ifs <;> first | exact hy p (mem_filter.mp hp).1 | exact zero_le_one
    _ = (T.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast ht

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
