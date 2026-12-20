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

private def boxRows (z M r s : ℕ) : Finset ℕ :=
  ((band r (2 * r)) ×ˢ ((band s (2 * s)) ×ˢ band z (M / (r * s)))).image
    (fun t => t.1 * (t.2.1 * t.2.2) - 2)

private theorem box_bound (M : ℕ) {r s : ℕ} (hz : 2 ≤ z) (hr : z ≤ r) (hs : z ≤ s) :
    ((boxRows z M r s).card : ℝ) * (Real.log z) ^ 3 ≤ (M : ℝ) * (Real.log 4) ^ 3 := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega))
  have hn : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  let u := M / (r * s)
  let A := band r (2 * r)
  let B := band s (2 * s)
  let C := band z u
  have hc : (boxRows z M r s).card ≤ A.card * (B.card * C.card) := by
    unfold boxRows
    apply card_image_le.trans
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

private def coverRows (z M D : ℕ) : Finset ℕ :=
  (range D ×ˢ range D).biUnion fun ij =>
    boxRows z M (z * 2 ^ ij.1) (z * 2 ^ ij.2)

private theorem cover_bound (M D : ℕ) (hz : 2 ≤ z) :
    ((coverRows z M D).card : ℝ) * (Real.log z) ^ 3 ≤
      (D : ℝ) ^ 2 * ((M : ℝ) * (Real.log 4) ^ 3) := by
  let S := range D ×ˢ range D
  let F := fun ij : ℕ × ℕ => boxRows z M (z * 2 ^ ij.1) (z * 2 ^ ij.2)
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
    _ = _ := by simp [S, card_product, pow_two]

private theorem cover_mem {p : ℕ} (hz : 2 ≤ z) (hd : 2 ^ D ≤ z)
    (hM : M ≤ z ^ 2 * (z * 2 ^ D)) (hn : p + 2 ≤ M)
    (hk : hits z p = 0) (hm : μ (p + 2) = -1)
    (hc : ¬ (p + 2).Prime) : p ∈ coverRows z M D := by
  have hu : z * 2 ^ D ≤ z ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left z hd
  obtain ⟨a,ha,b,hb,c,hc',he⟩ :=
    rough_triple (by omega : 0 < z) hu (hn.trans hM) hk hm hc
  obtain ⟨i,hi,hi'⟩ := locate ha
  obtain ⟨j,hj,hj'⟩ := locate hb
  refine mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_⟩
  have hcap : c ≤ M / ((z * 2 ^ i) * (z * 2 ^ j)) := by
    have hpos : 0 < z := by omega
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ ≤ c * (a * b) := Nat.mul_le_mul_left c (Nat.mul_le_mul
        (mem_Ioc.mp (mem_filter.mp hi').1).1.le (mem_Ioc.mp (mem_filter.mp hj').1).1.le)
      _ = p + 2 := by rw [he]; ring
      _ ≤ _ := hn
  obtain ⟨ht,hpr⟩ := mem_filter.mp hc'
  refine mem_image.mpr ⟨(a,b,c),mem_product.mpr ⟨hi',mem_product.mpr
    ⟨hj',mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp ht).1,hcap⟩,hpr⟩⟩⟩,?_⟩
  change a * (b * c) - 2 = p
  omega

/-- A product-sensitive bound, independent of the twin count and uniform in the reading. -/
theorem dyadic_rough_cost {x : ℝ} {y : ℕ → ℝ} (hz : 2 ≤ z) (hd : 2 ^ D ≤ z)
    (hM : M ≤ z ^ 2 * (z * 2 ^ D)) (hn : ∀ p ∈ primeRows x, p + 2 ≤ M)
    (hy : ∀ p ∈ primeRows x, y p ≤ 1) :
    cost x (rough z y) * (Real.log z) ^ 3 ≤
      (D : ℝ) ^ 2 * ((M : ℝ) * (Real.log 4) ^ 3) := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega))
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hl 3)) (cover_bound M D hz)
  let S := coverRows z M D
  have hs : ((primeRows x).filter fun p => p ∈ S).card ≤ S.card :=
    card_le_card fun _ hp => (mem_filter.mp hp).2
  refine le_trans ?_ (Nat.cast_le (α := ℝ) |>.mpr hs)
  rw [cost, ← sum_boole]
  apply sum_le_sum
  intro p hp
  have hw : rough z y p ≤ 1 := by
    unfold rough negWeight
    split_ifs <;> first | exact hy p hp | exact zero_le_one
  by_cases h : (p + 2).Prime
  · rw [excess, primeBit, if_pos h, max_eq_right (sub_nonpos.mpr hw)]
    split <;> norm_num
  rw [excess, primeBit, if_neg h, sub_zero]
  by_cases ht : p ∈ S
  · rw [if_pos ht]
    exact max_le hw zero_le_one
  rw [if_neg ht]
  by_cases hk : hits z p = 0
  · by_cases hm : μ (p + 2) = -1
    · exact (ht (cover_mem hz hd hM (hn p hp) hk hm h)).elim
    · simp [rough, negWeight, hm]
  · simp [rough, hk]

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
