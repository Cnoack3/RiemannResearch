import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The signed gamma bias and one-pair tests

Source: user-provided *Prime powers, zeta ordinates and the twin-prime surplus*,
pp. 16–18 and 30–31. The gamma expansion is an explicit analytic input.
The mass and the cofinality conclusion use actual primes.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.ShiftTwoBias

def mass (X : ℕ) : ℝ :=
  ∑ n ∈ Ioc X (2 * X), if n.Prime ∧ (n + 2).Prime then
    Real.log n * Real.log (n + 2 : ℕ) else 0

def hit (X : ℕ) := ∃ p ∈ Ioc X (2 * X), p.Prime ∧ (p + 2).Prime

private theorem log_bound (n : ℕ) (hp : n.Prime) : 1/2 ≤ Real.log n := by
  have hn : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  exact le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1 - (2:ℝ)⁻¹)
    (h.trans (Real.log_le_log (by norm_num) hn))

theorem weighted_gap (X : ℕ) :
    (mass X = 0 ∧ ¬ hit X) ∨ (1 / 4 ≤ mass X ∧ hit X) := by
  by_cases hp : hit X
  · refine Or.inr ⟨?_, hp⟩
    obtain ⟨p, hm, ht⟩ := hp
    unfold mass
    refine le_trans ?_ (Finset.single_le_sum (f := fun n : ℕ =>
      if n.Prime ∧ (n + 2).Prime then Real.log n * Real.log (n + 2 : ℕ) else 0)
      (fun n _ => ?_) hm)
    · rw [if_pos ht]
      nlinarith [log_bound p ht.1, log_bound _ ht.2]
    · split
      · rename_i h
        exact mul_nonneg (le_trans (by norm_num) (log_bound _ h.1))
          (le_trans (by norm_num) (log_bound _ h.2))
      · exact le_rfl
  · left
    refine ⟨?_, hp⟩
    unfold mass
    exact Finset.sum_eq_zero (fun p h => if_neg (fun ht => hp ⟨p, h, ht⟩))

theorem product_remainder {ι : Type*} (s : Finset ι) (a b u v : ι → ℝ) :
    (∑ n ∈ s, (a n + u n) * (b n + v n)) - ∑ n ∈ s, a n * b n =
      ∑ n ∈ s, (a n * v n + b n * u n + u n * v n) := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem positive_bias {X : ℕ} {D κ : ℝ} (hk : 0 < κ)
    (large : 8 * κ < (X : ℝ) ^ 4)
    (err : |(X : ℝ) ^ 4 * (D - mass X) - κ| ≤ κ / 2) :
    0 < D ∧ (2 * κ < (X : ℝ) ^ 4 * D ↔ hit X) := by
  obtain ⟨lo, hi⟩ := abs_le.mp err
  have hx : 0 < (X : ℝ) ^ 4 := by linarith
  rcases weighted_gap X with ⟨hz, hn⟩ | ⟨hm, hp⟩
  · rw [hz, sub_zero] at lo hi
    have hd : 0 < D := pos_of_mul_pos_right (by linarith : 0 < (X : ℝ) ^ 4 * D) hx.le
    exact ⟨hd, iff_of_false (by linarith) hn⟩
  · have hh := mul_le_mul_of_nonneg_left hm hx.le
    have ht : 2 * κ < (X : ℝ) ^ 4 * D := by linarith
    exact ⟨pos_of_mul_pos_right (by linarith : 0 < (X : ℝ) ^ 4 * D) hx.le, iff_of_true ht hp⟩

theorem negative_bias {X : ℕ} {D κ : ℝ} (hk : 0 < κ)
    (large : 8 * κ < (X : ℝ) ^ 4)
    (err : |(X : ℝ) ^ 4 * (D - mass X) + κ| ≤ κ / 2) :
    0 < D ↔ hit X := by
  obtain ⟨lo, hi⟩ := abs_le.mp err
  have hx : 0 < (X : ℝ) ^ 4 := by linarith
  rcases weighted_gap X with ⟨hz, hn⟩ | ⟨hm, hp⟩
  · rw [hz, sub_zero] at hi
    exact iff_of_false (fun hd => by linarith [mul_pos hx hd]) hn
  · have hh := mul_le_mul_of_nonneg_left hm hx.le
    exact iff_of_true (pos_of_mul_pos_right (by linarith : 0 < (X : ℝ) ^ 4 * D) hx.le) hp

theorem cofinal_iff (D : ℕ → ℝ) {κ : ℝ} (hk : 0 < κ) {X₀ : ℕ}
    (err : ∀ X ≥ X₀, 8 * κ < (X : ℝ) ^ 4 ∧
      |(X : ℝ) ^ 4 * (D X - mass X) + κ| ≤ κ / 2) :
    (∀ N : ℕ, ∃ X ≥ N, 0 < D X) ↔ ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  constructor
  · intro Nhit N
    obtain ⟨X, hX, hD⟩ := Nhit (N + X₀)
    obtain ⟨hl, he⟩ := err X (by omega)
    obtain ⟨p, hp, ht⟩ := (negative_bias hk hl he).mp hD
    have := (mem_Ioc.mp hp).1
    exact ⟨p, by omega, ht⟩
  · intro h N
    obtain ⟨p, hp, ht⟩ := h (N + X₀ + 2)
    obtain ⟨hl, he⟩ := err (p - 1) (by omega)
    exact ⟨p - 1, by omega,(negative_bias hk hl he).mpr
      ⟨p, mem_Ioc.mpr (by omega), ht⟩⟩


def count (X : ℕ) : ℕ :=
  ((Ioc X (2 * X)).filter fun n => n.Prime ∧ (n + 2).Prime).card

theorem mass_bounds {X : ℕ} (hx : 4 ≤ X) :
    Real.log X ^ 2 * count X ≤ mass X ∧
    mass X ≤ 4 * (Real.log X ^ 2 * count X) := by
  let S := (Ioc X (2 * X)).filter fun n => n.Prime ∧ (n + 2).Prime
  have hX : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hp : 0 < (X : ℝ) := by linarith
  have hl := Real.log_nonneg hX
  have hb (n : ℕ) (hn : n ∈ S) :
      Real.log X ^ 2 ≤ Real.log n * Real.log (n + 2 : ℕ) ∧
      Real.log n * Real.log (n + 2 : ℕ) ≤ 4 * Real.log X ^ 2 := by
    obtain ⟨ha, hb⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have a : (X : ℝ) ≤ n := by exact_mod_cast ha.le
    have b : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + 2 by omega)
    have c : ((n + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
      exact_mod_cast (show n + 2 ≤ X ^ 2 by nlinarith)
    have l := Real.log_le_log hp a
    have m := Real.log_le_log (hp.trans_le a) b
    have u := Real.log_le_log ((hp.trans_le a).trans_le b) c
    rw [Real.log_pow] at u
    norm_num only [Nat.cast_ofNat] at u
    constructor
    · rw [sq]
      exact mul_le_mul l (l.trans m) hl (hl.trans l)
    · calc
        _ ≤ (2 * Real.log X) * (2 * Real.log X) :=
          mul_le_mul (m.trans u) u ((hl.trans l).trans m) (by positivity)
        _ = _ := by ring
  have he : mass X = ∑ n ∈ S, Real.log n * Real.log (n + 2 : ℕ) := by
    simp only [mass, S, Finset.sum_filter]
  rw [he]
  have eq (c : ℝ) : (∑ _n ∈ S, c) = c * count X := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
    rfl
  constructor
  · rw [← eq]
    exact Finset.sum_le_sum (fun i hi => (hb i hi).1)
  · rw [← mul_assoc, ← eq]
    exact Finset.sum_le_sum (fun i hi => (hb i hi).2)

def margin (f : ℕ → ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X ≥ N, c * X ≤ f X

/-- The strict limsup equivalence (N) in cofinal form. The analytic input is
the o(X) comparison of the distinct-index total with its main terms. -/
theorem abundance_iff (O : ℕ → ℝ) (b : ℝ)
    (err : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ X ≥ M,
      |O X - b * X - mass X| ≤ ε * X) :
    margin (fun X => O X - b * X) ↔ margin (fun X => Real.log X ^ 2 * count X) := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨M, hM⟩ := err (c / 2) (by positivity)
    refine ⟨c / 8, by positivity,?_⟩
    intro N
    obtain ⟨X, hx, hb⟩ := h (N + M + 4)
    refine ⟨X, by omega, ?_⟩
    linarith [(abs_le.mp (hM X (by omega))).2, (mass_bounds (X := X) (by omega)).2]
  · rintro ⟨c, hc, h⟩
    obtain ⟨M, hM⟩ := err (c / 2) (by positivity)
    refine ⟨c / 2, by positivity,?_⟩
    intro N
    obtain ⟨X, hx, hb⟩ := h (N + M + 4)
    refine ⟨X, by omega, ?_⟩
    linarith [(abs_le.mp (hM X (by omega))).1, (mass_bounds (X := X) (by omega)).1]

def uniformMargin (f : ℕ → ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ X ≥ M, c * X ≤ f X

/-- The liminf version of the abundance equivalence. -/
theorem uniform_abundance_iff (O : ℕ → ℝ) (b : ℝ)
    (err : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ X ≥ M,
      |O X - b * X - mass X| ≤ ε * X) :
    uniformMargin (fun X => O X - b * X) ↔
      uniformMargin (fun X => Real.log X ^ 2 * count X) := by
  constructor
  · rintro ⟨c, hc, N, h⟩
    obtain ⟨M, hM⟩ := err (c / 2) (by positivity)
    refine ⟨c / 8, by positivity, N + M + 4, ?_⟩
    intro X hx
    linarith [h X (by omega), (abs_le.mp (hM X (by omega))).2,
      (mass_bounds (X := X) (by omega)).2]
  · rintro ⟨c, hc, N, h⟩
    obtain ⟨M, hM⟩ := err (c / 2) (by positivity)
    refine ⟨c / 2, by positivity, N + M + 4, ?_⟩
    intro X hx
    linarith [h X (by omega), (abs_le.mp (hM X (by omega))).1,
      (mass_bounds (X := X) (by omega)).1]

/-- The unique integer in the open rounding interval of (K). Rows outside
the eligible set may be set to zero if their prime-pair mask vanishes. -/
theorem rounded_count (X : ℕ) (z : ℕ → ℝ) (δ : ℝ)
    (small : (X : ℝ) * δ < 1 / 2)
    (err : ∀ n ∈ Ioc X (2 * X),
      |z n - (if n.Prime ∧ (n + 2).Prime then 1 else 0)| ≤ δ) :
    ∀ m : ℕ, |(∑ n ∈ Ioc X (2 * X), z n) - m| < 1 / 2 ↔ m = count X := by
  have he : |(∑ n ∈ Ioc X (2 * X), z n) - count X| < 1 / 2 := by
    have heq : (count X : ℝ) =
        ∑ n ∈ Ioc X (2 * X), if n.Prime ∧ (n + 2).Prime then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [heq, ← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n hn => err n hn))) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2 * X - X = X by omega]
    exact small
  intro m
  constructor
  · intro h
    obtain ⟨a, b⟩ := abs_lt.mp he
    obtain ⟨c, d⟩ := abs_lt.mp h
    have hl : (m : ℝ) < (count X : ℝ) + 1 := by linarith
    have hu : (count X : ℝ) < (m : ℝ) + 1 := by linarith
    have h1 : m < count X + 1 := by exact_mod_cast hl
    have h2 : count X < m + 1 := by exact_mod_cast hu
    omega
  · rintro rfl
    exact he
end RiemannResearch.Analysis.ShiftTwoBias
