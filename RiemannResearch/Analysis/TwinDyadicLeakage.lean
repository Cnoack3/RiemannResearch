/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinMobiusScreen
import RiemannResearch.Analysis.TwinMobiusRate
import RiemannResearch.Analysis.OneSidedTwin
import RiemannResearch.Analysis.PrimeWordSampling
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-!
# Shift-two leakage with a wider roughness cutoff

Lü, Wang and Wu (https://arxiv.org/abs/2610.20242v2, Theorem 1) motivate
the negative Möbius sign. No cancellation result is used. Within each
pair of dyadic bands the product constraint caps the third prime.
This permits a growing number of bands below the cube-root scale.
Only band indices with i + j < D are possible, and each squarefree
composite counted by the screen gives six different ordered triples.
-/

noncomputable section
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius
namespace RiemannResearch.Analysis.OneOrdinate.MobiusScreen
open PrimeWordSampling

variable {z M D : ℕ}

theorem band_cap_log (hz : 2 ≤ z) (u : ℕ) :
    ((band z u).card : ℝ) * Real.log z ≤ (u : ℝ) * Real.log 4 := by
  have h : z ^ (band z u).card ≤ 4 ^ u := by
    calc
      _ = ∏ _p ∈ band z u, z := by rw [prod_const]
      _ ≤ ∏ p ∈ band z u, p :=
        Finset.prod_le_prod' fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
      _ ≤ primorial u := by
        unfold primorial
        apply prod_le_prod_of_subset_of_one_le'
        · intro p hp
          obtain ⟨ht, hpr⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp ht).2),hpr⟩
        · intro p hp _
          exact (mem_filter.mp hp).2.one_lt.le
      _ ≤ _ := primorial_le_four_pow u
  have hp : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hr : (z : ℝ) ^ (band z u).card ≤ (4 : ℝ) ^ u := by exact_mod_cast h
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hr

private theorem slice_log {r : ℕ} (hz : 2 ≤ z) (hr : z ≤ r) :
    ((band r (2 * r)).card : ℝ) * Real.log z ≤ (r : ℝ) * Real.log 4 := by
  have hp : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp (Nat.cast_le.mpr hr))
    (Nat.cast_nonneg _)).trans (band_log_le (hz.trans hr))

private theorem locate {a : ℕ} (ha : a ∈ band z (z * 2 ^ D)) :
    ∃ i ∈ range D, a ∈ band (z * 2 ^ i) (2 * (z * 2 ^ i)) := by
  induction D with
  | zero => simp [band] at ha
  | succ d ih =>
    obtain ⟨ht,hp⟩ := mem_filter.mp ha
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ht
    by_cases h : a ≤ z * 2 ^ d
    · obtain ⟨i,hi,hi'⟩ := ih (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,h⟩,hp⟩)
      exact ⟨i, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)), hi'⟩
    · refine ⟨d,mem_range.mpr (Nat.lt_succ_self _),mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨lt_of_not_ge h,?_⟩,hp⟩⟩
      rw [pow_succ, ← mul_assoc, mul_comm _ 2] at hu
      exact hu

private def tripleBox (z M r s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  band r (2 * r) ×ˢ (band s (2 * s) ×ˢ band z (M / (r * s)))

private theorem box_bound (M : ℕ) {r s : ℕ} (hz : 2 ≤ z) (hr : z ≤ r) (hs : z ≤ s) :
    ((tripleBox z M r s).card : ℝ) * (Real.log z) ^ 3 ≤ (M : ℝ) * (Real.log 4) ^ 3 := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega))
  have hn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let u := M / (r * s)
  let A := band r (2 * r)
  let B := band s (2 * s)
  let C := band z u
  have hc : (tripleBox z M r s).card ≤ A.card * (B.card * C.card) := by
    unfold tripleBox
    rw [card_product, card_product]
  have hu : (r : ℝ) * s * u ≤ M := by
    exact_mod_cast (Nat.mul_div_le M (r * s))
  calc
    _ ≤ ((A.card : ℝ) * (B.card * (C.card : ℝ))) * (Real.log z) ^ 3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = (A.card * Real.log z) * ((B.card * Real.log z) * (C.card * Real.log z)) := by ring
    _ ≤ (r * Real.log 4) * ((s * Real.log 4) * (u * Real.log 4)) :=
      mul_le_mul (slice_log hz hr)
        (mul_le_mul (slice_log hz hs) (band_cap_log hz u) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = (r : ℝ) * s * u * (Real.log 4) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)

private def triangle (D : ℕ) : Finset (ℕ × ℕ) :=
  (range D ×ˢ range D).filter fun ij => ij.1 + ij.2 < D

private theorem triangle_card (D : ℕ) : 2 * (triangle D).card = D * (D + 1) := by
  have h : (triangle D).card = ∑ i ∈ range D, (D - i) := by
    unfold triangle
    calc
      _ = ∑ ij ∈ range D ×ˢ range D, if ij.1 + ij.2 < D then 1 else 0 := by
        simp only [sum_boole, Nat.cast_id]
      _ = _ := by
        rw [sum_product]
        apply sum_congr rfl
        intro i _
        have hf : (range D).filter (fun j => i + j < D) = range (D - i) := by
          ext j
          simp only [mem_filter, mem_range]
          omega
        simp only [sum_boole, hf, card_range, Nat.cast_id]
  rw [h]
  clear h
  induction D with
  | zero => simp
  | succ d ih =>
    have he : ∑ i ∈ range d, (d + 1 - i) = ∑ i ∈ range d, (d - i + 1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      omega
    rw [sum_range_succ, he, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    have ht : d + 1 - d = 1 := by omega
    rw [ht]
    nlinarith only [ih]

private def tripleCover (z M D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triangle D).biUnion fun ij =>
    tripleBox z M (z * 2 ^ ij.1) (z * 2 ^ ij.2)

private theorem cover_bound (M D : ℕ) (hz : 2 ≤ z) :
    ((tripleCover z M D).card : ℝ) * (Real.log z) ^ 3 ≤
      ((triangle D).card : ℝ) * ((M : ℝ) * (Real.log 4) ^ 3) := by
  let S := triangle D
  let F := fun ij : ℕ × ℕ => tripleBox z M (z * 2 ^ ij.1) (z * 2 ^ ij.2)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega))
  have hc : (S.biUnion F).card ≤ ∑ i ∈ S, (F i).card := card_biUnion_le
  have hp (i : ℕ) : z ≤ z * 2 ^ i := Nat.le_mul_of_pos_right z (by positivity)
  calc
    _ ≤ (∑ i ∈ S, ((F i).card : ℝ)) * (Real.log z) ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change ((S.biUnion F).card : ℝ) ≤ _
      exact_mod_cast hc
    _ = ∑ i ∈ S, ((F i).card : ℝ) * (Real.log z) ^ 3 := Finset.sum_mul ..
    _ ≤ ∑ _i ∈ S, (M : ℝ) * (Real.log 4) ^ 3 :=
      sum_le_sum fun i _ => box_bound M hz (hp i.1) (hp i.2)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem cover_mem {a b c : ℕ} (hz : 2 ≤ z)
    (hM : M ≤ z ^ 2 * (z * 2 ^ D)) (ha : a ∈ band z (z * 2 ^ D))
    (hb : b ∈ band z (z * 2 ^ D)) (hc : c ∈ band z (z * 2 ^ D))
    (hn : a * (b * c) ≤ M) : (a,b,c) ∈ tripleCover z M D := by
  obtain ⟨i,hi,hi'⟩ := locate ha
  obtain ⟨j,hj,hj'⟩ := locate hb
  have hij : i + j < D := by
    by_contra! hbad
    have hpow : 2 ^ D ≤ (2 : ℕ) ^ (i + j) := Nat.pow_le_pow_right (by decide) hbad
    apply (not_lt_of_ge (hn.trans hM))
    calc
      _ ≤ z ^ 2 * (z * 2 ^ (i + j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
      _ = (z * 2 ^ i) * ((z * 2 ^ j) * z) := by rw [pow_add]; ring
      _ < _ := Nat.mul_lt_mul_of_lt_of_lt (mem_Ioc.mp (mem_filter.mp hi').1).1
        (Nat.mul_lt_mul_of_lt_of_lt (mem_Ioc.mp (mem_filter.mp hj').1).1
          (mem_Ioc.mp (mem_filter.mp hc).1).1)
  refine mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hij⟩,?_⟩
  have hcap : c ≤ M / ((z * 2 ^ i) * (z * 2 ^ j)) := by
    have hpos : 0 < z := by omega
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ ≤ c * (a * b) := Nat.mul_le_mul_left c (Nat.mul_le_mul
        (mem_Ioc.mp (mem_filter.mp hi').1).1.le (mem_Ioc.mp (mem_filter.mp hj').1).1.le)
      _ = a * (b * c) := by ring
      _ ≤ _ := hn
  obtain ⟨ht,hpr⟩ := mem_filter.mp hc
  exact mem_product.mpr ⟨hi',mem_product.mpr
    ⟨hj',mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp ht).1,hcap⟩,hpr⟩⟩⟩

private def fiberRows (S : Finset (ℕ × ℕ × ℕ)) (p : ℕ) :=
  S.filter fun t => t.1 * (t.2.1 * t.2.2) = p + 2

private theorem six_rows {p : ℕ} (hz : 2 ≤ z) (hd : 2 ^ D ≤ z)
    (hM : M ≤ z ^ 2 * (z * 2 ^ D)) (hn : p + 2 ≤ M)
    (hk : hits z p = 0) (hm : μ (p + 2) = -1)
    (hc : ¬ (p + 2).Prime) : 6 ≤ (fiberRows (tripleCover z M D) p).card := by
  have hu : z * 2 ^ D ≤ z ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left z hd
  obtain ⟨a,ha,b,hb,c,hc',he⟩ :=
    rough_triple (by omega : 0 < z) hu (hn.trans hM) hk hm hc
  have hsf := Nat.squarefree_iff_prime_squarefree.mp
    (moebius_ne_zero_iff_squarefree.mp (show μ (p + 2) ≠ 0 by rw [hm]; norm_num))
  have hab : a ≠ b := by
    intro e
    apply hsf a (mem_filter.mp ha).2
    rw [he, ← e, ← mul_assoc]
    exact dvd_mul_right _ _
  have hac : a ≠ c := by
    intro e
    apply hsf a (mem_filter.mp ha).2
    rw [he, ← e, mul_comm b a, ← mul_assoc]
    exact dvd_mul_right _ _
  have hbc : b ≠ c := by
    intro e
    apply hsf b (mem_filter.mp hb).2
    rw [he, ← e]
    exact dvd_mul_left _ _
  let T : Finset (ℕ × ℕ × ℕ) := {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}
  have hcard : T.card = 6 := by
    simp [T, card_insert_of_notMem, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
  have place {r s t : ℕ} (hr : r ∈ band z (z * 2 ^ D)) (hs : s ∈ band z (z * 2 ^ D))
      (ht : t ∈ band z (z * 2 ^ D)) (e : r * (s * t) = p + 2) :
      (r,s,t) ∈ fiberRows (tripleCover z M D) p :=
    mem_filter.mpr ⟨cover_mem hz hM hr hs ht (e.trans_le hn),e⟩
  apply hcard.ge.trans
  apply card_le_card
  intro t ht
  simp only [T, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact place ha hb hc' he.symm
  · exact place ha hc' hb (by rw [he]; ring)
  · exact place hb ha hc' (by rw [he]; ring)
  · exact place hb hc' ha (by rw [he]; ring)
  · exact place hc' ha hb (by rw [he]; ring)
  · exact place hc' hb ha (by rw [he]; ring)

private theorem fiber_bound (S : Finset (ℕ × ℕ × ℕ)) (P : Finset ℕ) :
    ∑ p ∈ P, ((fiberRows S p).card : ℝ) ≤ (S.card : ℝ) := by
  unfold fiberRows
  simp_rw [← sum_boole]
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro t _
      rw [sum_boole]
      have h : (P.filter fun p => t.1 * (t.2.1 * t.2.2) = p + 2).card ≤ 1 := by
        apply card_le_one.mpr
        intro p hp q hq
        have he := (mem_filter.mp hp).2
        have he' := (mem_filter.mp hq).2
        omega
      exact_mod_cast h
    _ = _ := by simp

/-- Triangular band count and all six permutations of each leaking factorization. -/
theorem ordered_rough_cost {x : ℝ} {y : ℕ → ℝ} (hz : 2 ≤ z) (hd : 2 ^ D ≤ z)
    (hM : M ≤ z ^ 2 * (z * 2 ^ D)) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M)
    (hy : ∀ p ∈ primeRows x, y p ≤ 1) :
    12 * cost x (rough z y) * (Real.log z) ^ 3 ≤
      (D : ℝ) * (D + 1) * ((M : ℝ) * (Real.log 4) ^ 3) := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega))
  let S := tripleCover z M D
  have hs : 6 * cost x (rough z y) ≤ (S.card : ℝ) := by
    refine le_trans ?_ (fiber_bound S (primeRows x))
    rw [cost, Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    have hw : rough z y p ≤ 1 := by
      unfold rough negWeight
      split_ifs <;> first | exact hy p hp | exact zero_le_one
    by_cases h : (p + 2).Prime
    · rw [excess, primeBit, if_pos h, max_eq_right (sub_nonpos.mpr hw), mul_zero]
      exact Nat.cast_nonneg _
    rw [excess, primeBit, if_neg h, sub_zero]
    by_cases hk : hits z p = 0
    · by_cases hm : μ (p + 2) = -1
      · have ht : (6 : ℝ) ≤ (fiberRows S p).card := by
          exact_mod_cast six_rows hz hd hM (hn p hp) hk hm h
        exact (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 6)
          (max_le hw zero_le_one)).trans ht
      · simp [rough, negWeight, hm]
    · simp [rough, hk]
  have ht : (2 : ℝ) * (triangle D).card = (D : ℝ) * (D + 1) := by
    exact_mod_cast triangle_card D
  rw [← ht, mul_assoc 2]
  have hb := (mul_le_mul_of_nonneg_right hs (pow_nonneg hl 3)).trans (cover_bound M D hz)
  linarith only [hb]

/-- A product-sensitive bound, independent of the twin count and uniform in the reading. -/
theorem dyadic_rough_cost {x : ℝ} {y : ℕ → ℝ} (hz : 2 ≤ z) (hd : 2 ^ D ≤ z)
    (hM : M ≤ z ^ 2 * (z * 2 ^ D)) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M)
    (hy : ∀ p ∈ primeRows x, y p ≤ 1) :
    cost x (rough z y) * (Real.log z) ^ 3 ≤
      (D : ℝ) ^ 2 * ((M : ℝ) * (Real.log 4) ^ 3) := by
  have hb := ordered_rough_cost hz hd hM hn hy
  have htri : (D : ℝ) * (D + 1) ≤ 12 * (D : ℝ) ^ 2 := by
    have h : D ≤ D ^ 2 := by
      cases D with
      | zero => simp
      | succ d => nlinarith
    have h' : (D : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast h
    nlinarith
  have hn4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  linarith only [hb, mul_le_mul_of_nonneg_right htri
    (show 0 ≤ (M : ℝ) * (Real.log 4) ^ 3 by positivity)]

/-- At pair scale, only the square of the number of bands is lost. -/
theorem dyadic_rough_scaled {x : ℝ} {y : ℕ → ℝ} (hz : 2 ≤ z) (hd : 2 ^ D ≤ z)
    (hm : 0 < M) (hM : M ≤ z ^ 2 * (z * 2 ^ D)) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M)
    (hy : ∀ p ∈ primeRows x, y p ≤ 1) :
    cost x (rough z y) * (Real.log M) ^ 2 / M ≤
      (D : ℝ) ^ 2 / Real.log z * (16 * (Real.log 4) ^ 3) := by
  have hz' : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hl := Real.log_pos hz'
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hu : (M : ℝ) ≤ (z : ℝ) ^ 4 := by
    have : M ≤ z ^ 4 := hM.trans ((Nat.mul_le_mul_left (z ^ 2)
      (Nat.mul_le_mul_left z hd)).trans (le_of_eq (by ring)))
    exact_mod_cast this
  have hh := Real.log_le_log (by positivity) hu
  rw [Real.log_pow] at hh
  norm_num at hh
  have hc : 0 ≤ cost x (rough z y) := sum_nonneg fun _ _ => le_max_right _ _
  have hs := pow_le_pow_left₀ (Real.log_nonneg hm') hh 2
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc)
    (Nat.cast_nonneg M)).trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hl]
  linarith only [dyadic_rough_cost hz hd hM hn hy]

/-- The screened credit approximates the original surplus at the pair scale.
The cutoff and the input reading can both move with the window. -/
theorem dyadic_credit_limit (x : ℕ → ℝ) (m z d : ℕ → ℕ) (y : ℕ → ℕ → ℝ)
    (hw : ∀ᶠ n in atTop, 2 ≤ z n ∧ 2 ^ d n ≤ z n ∧ 0 < m n ∧
      m n ≤ z n ^ 2 * (z n * 2 ^ d n) ∧
      (∀ p ∈ primeRows (x n), z n < p + 2 ∧ p + 2 ≤ m n) ∧
      (∀ p ∈ primeRows (x n), 0 ≤ y n p ∧ y n p ≤ 1))
    (hd : Tendsto (fun n => (d n : ℝ) ^ 2 / Real.log (z n)) atTop (𝓝 0)) :
    Tendsto (fun n => (credit (x n) (rough (z n) (y n)) -
      (credit (x n) (y n) - cost (x n) (y n))) *
      (Real.log (m n)) ^ 2 / m n) atTop (𝓝 0) := by
  have hu := hd.mul_const (16 * (Real.log 4) ^ 3)
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hw] with n hn
    obtain ⟨_,_,_,_,hp,hy⟩ := hn
    have he := rough_surplus (x := x n) (y := y n) (z := z n) (fun p h => (hp p h).1) hy
    have hc : 0 ≤ cost (x n) (rough (z n) (y n)) := sum_nonneg fun _ _ => le_max_right _ _
    rw [← he, sub_sub_cancel]
    exact div_nonneg (mul_nonneg hc (sq_nonneg _)) (Nat.cast_nonneg _)
  · filter_upwards [hw] with n hn
    obtain ⟨hz,hb,hm,hm',hp,hy⟩ := hn
    have he := rough_surplus (x := x n) (y := y n) (z := z n) (fun p h => (hp p h).1) hy
    rw [← he, sub_sub_cancel]
    exact dyadic_rough_scaled (x := x n) (y := y n) hz hb hm hm' (fun p h => (hp p h).2) (fun p h => (hy p h).2)

/-- Conditional fixed-shift consequence. The credit crossing is an open input. -/
theorem twins_of_dyadic_credit (y : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop, ∃ z D M : ℕ, 2 ≤ z ∧ 2 ^ D ≤ z ∧
      M ≤ z ^ 2 * (z * 2 ^ D) ∧ (∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ M) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧
      (D : ℝ) ^ 2 * ((M : ℝ) * (Real.log 4) ^ 3) <
        credit x (rough z (y x)) * (Real.log z) ^ 3) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply frequent_surplus y
  apply h.mono
  rintro x ⟨z,D,M,hz,hd,hM,hp,hy,hgt⟩
  have he := rough_surplus (x := x) (y := y x) (z := z) (fun p h => (hp p h).1) hy
  have hb := dyadic_rough_cost (x := x) (y := y x) hz hd hM (fun p h => (hp p h).2) (fun p h => (hy p h).2)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega))
  apply sub_pos.mp
  rw [← he]
  exact sub_pos.mpr (lt_of_mul_lt_mul_right (hb.trans_lt hgt) (pow_nonneg hl 3))

/-- Conditional fixed-shift consequence. The credit crossing is an open input. -/
theorem twins_of_ordered_credit (y : ℝ → ℕ → ℝ)
    (h : ∃ᶠ x in atTop, ∃ z D M : ℕ, 2 ≤ z ∧ 2 ^ D ≤ z ∧
      M ≤ z ^ 2 * (z * 2 ^ D) ∧ (∀ p ∈ primeRows x, z < p + 2 ∧ p + 2 ≤ M) ∧
      (∀ p ∈ primeRows x, 0 ≤ y x p ∧ y x p ≤ 1) ∧
      (D : ℝ) * (D + 1) * ((M : ℝ) * (Real.log 4) ^ 3) <
        12 * credit x (rough z (y x)) * (Real.log z) ^ 3) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply frequent_surplus y
  apply h.mono
  rintro x ⟨z,D,M,hz,hd,hM,hp,hy,hgt⟩
  have he := rough_surplus (x := x) (y := y x) (z := z) (fun p h => (hp p h).1) hy
  have hb := ordered_rough_cost (x := x) (y := y x) hz hd hM (fun p h => (hp p h).2) (fun p h => (hy p h).2)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega))
  apply sub_pos.mp
  rw [← he]
  exact sub_pos.mpr (lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_right (hb.trans_lt hgt)
    (pow_nonneg hl 3)) (by norm_num : (0 : ℝ) ≤ 12))

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.ordered_rough_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ordered_rough_cost

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.twins_of_ordered_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twins_of_ordered_credit

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.band_cap_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_cap_log

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.dyadic_rough_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_rough_cost

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.dyadic_rough_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_rough_scaled

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.dyadic_credit_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_credit_limit

/--
info: 'RiemannResearch.Analysis.OneOrdinate.MobiusScreen.twins_of_dyadic_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twins_of_dyadic_credit

end RiemannResearch.Analysis.OneOrdinate.MobiusScreen
