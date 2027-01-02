import RiemannResearch.Analysis.PrimorialAdjacent
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
# Perfect-power exclusion at a departing power of three

For the screened-jump criterion of *Write Up Theorems Recommended*, modulus
three, use the lifting-the-exponent formulas at 3 on the two signs. An odd
exponent n would force 3^k to divide n times the adjacent base a ± 1.
-/

namespace RiemannResearch.Analysis.PrimorialProjection.Adjacent

private theorem cube_gap {a n : ℕ} (ha : 3 ≤ a) (hn : 3 ≤ n) :
    2 * (n * (a + 1)) + 1 < a ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul_right a ha
    nlinarith only [ha, h, Nat.mul_le_mul_left a h]
  | succ n h ih =>
    rw [pow_succ]
    nlinarith only [ha, ih, Nat.mul_le_mul_left (a ^ n) ha, Nat.mul_le_mul_right (a + 1) h]

private theorem square_residues (a : ℕ) : a ^ 2 % 3 ≠ 2 ∧ a ^ 2 % 4 ≠ 3 := by
  constructor
  · rw [Nat.pow_mod]
    have h := Nat.mod_lt a (by decide : 0 < 3)
    interval_cases a % 3 <;> decide
  · rw [Nat.pow_mod]
    have h := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases a % 4 <;> decide

private theorem mod_three_odd_pow (a : ℕ) {n : ℕ} (hn : Odd n) :
    a ^ n % 3 = a % 3 := by
  rw [Nat.pow_mod]
  have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h | h | h
  · simp [h, zero_pow hn.pos.ne']
  · simp [h]
  · obtain ⟨j, rfl⟩ := hn
    rw [h, pow_succ, pow_mul]
    change ((2 : ℕ) ^ 2) ^ j * 2 ≡ 2 [MOD 3]
    have h4 : (2 : ℕ) ^ 2 ≡ 1 [MOD 3] := by decide
    simpa only [one_pow, one_mul] using (h4.pow j).mul_right 2

private theorem spike_not_power {a n k t : ℕ} (hk : 0 < k) (ht : t + 1 = 3 ^ k)
    (hn : 2 ≤ n) (he : a ^ n = 2 * t + 1 ∨ a ^ n = 2 * t + 3) : False := by
  have h3 : 3 ∣ t + 1 := by rw [ht]; exact dvd_pow_self 3 hk.ne'
  have ho3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have h2 : (t + 1) % 2 = 1 := by rw [ht]; exact Nat.odd_iff.mp (ho3.pow (n := k))
  have hn0 : n ≠ 0 := by omega
  have ha : 3 ≤ a := by
    by_contra! h
    interval_cases a
    · rw [zero_pow hn0] at he
      omega
    · rw [one_pow] at he
      omega
    · have hp := dvd_pow_self 2 hn0
      omega
  have ho : Odd n := by
    by_contra h
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp h
    rw [pow_add, ← pow_two] at he
    obtain ⟨h₃, h₄⟩ := square_residues (a ^ m)
    omega
  have hn3 : 3 ≤ n := by have := Nat.odd_iff.mp ho; omega
  have hm := mod_three_odd_pow a ho
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have stop (y : ℕ) (hy : y ≠ 0) (hy' : y ≤ a + 1)
      (hv : padicValNat 3 (2 * 3 ^ k) = padicValNat 3 y + padicValNat 3 n) : False := by
    rw [← padicValNat.mul hy hn0] at hv
    have hl : k ≤ padicValNat 3 (2 * 3 ^ k) :=
      (padicValNat_dvd_iff_le (by positivity : 2 * 3 ^ k ≠ 0)).mp (dvd_mul_left _ _)
    have hd : 3 ^ k ∣ y * n := (padicValNat_dvd_iff_le (mul_ne_zero hy hn0)).mpr
      (hl.trans_eq hv)
    have hu := (Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hy hn0)) hd).trans
      (Nat.mul_le_mul_right n hy')
    rw [mul_comm (a + 1)] at hu
    have hg := cube_gap ha hn3
    omega
  rcases he with he | he
  · refine stop (a + 1) (by omega) le_rfl ?_
    rw [show 2 * 3 ^ k = a ^ n + 1 ^ n by rw [one_pow]; omega]
    exact padicValNat.pow_add_pow (x := a) (y := 1) ho3 (by omega) (by omega) ho
  · refine stop (a - 1) (by omega) (by omega) ?_
    rw [show 2 * 3 ^ k = a ^ n - 1 ^ n by rw [one_pow]; omega]
    exact padicValNat.pow_sub_pow (x := a) (y := 1) ho3 (by omega) (by omega) (by omega) hn0

/-- For every positive exponent, the two candidates 2·3^k ± 1 are never proper powers. -/
theorem power_screen_all {k t : ℕ} (hk : 0 < k) (ht : t + 1 = 3 ^ k) :
    NoPower (2 * t + 1) ∧ NoPower (2 * t + 3) := by
  constructor
  · intro a n hn he
    exact spike_not_power hk ht hn (Or.inl he)
  · intro a n hn he
    exact spike_not_power hk ht hn (Or.inr he)

end RiemannResearch.Analysis.PrimorialProjection.Adjacent
