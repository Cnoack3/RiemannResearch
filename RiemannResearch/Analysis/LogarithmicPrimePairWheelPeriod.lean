import RiemannResearch.Analysis.LogarithmicPrimePairParity
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact wheel period identities

The coprime-residue baseline has mean one over a full period. Its difference
from constant centering has mean zero and exact period energy
W (W / phi(W) - 1). These statements use the actual Euler totient definition.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace RiemannResearch.Analysis.LogarithmicPrimePairs

theorem wheelCentering_mod (W n : ℕ) :
    wheelCentering W (n % W) = wheelCentering W n := by
  have hc : Nat.Coprime (n % W) W ↔ Nat.Coprime n W := by
    change Nat.gcd (n % W) W = 1 ↔ Nat.gcd n W = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm W n]
  simp only [wheelCentering, hc]

theorem wheelCentering_periodic (W : ℕ) : Function.Periodic (wheelCentering W) W := by
  intro n
  rw [← wheelCentering_mod W (n + W), Nat.add_mod_right, wheelCentering_mod]

theorem wheelCentering_nonneg (W n : ℕ) : 0 ≤ wheelCentering W n := by
  unfold wheelCentering
  split_ifs
  · exact wheelFactor_nonneg W
  · rfl

theorem card_coprime_wheel (W : ℕ) :
    ((range W).filter (fun n => Nat.Coprime n W)).card = Nat.totient W := by
  unfold Nat.totient
  congr 1
  ext n
  simp only [mem_filter]
  exact and_congr_right (fun _ => Nat.coprime_comm)

/-- The normalized reduced-residue indicator sums to the whole period. -/
theorem sum_wheelCentering {W : ℕ} (hW : 0 < W) :
    (∑ n ∈ range W, wheelCentering W n) = (W : ℝ) := by
  have hp : (Nat.totient W : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hW).ne'
  unfold wheelCentering
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  rw [card_coprime_wheel]
  unfold wheelFactor
  field_simp [hp] <;> ring

/-- Zero mean of the periodic correction from constant centering. -/
theorem sum_one_sub_wheelCentering {W : ℕ} (hW : 0 < W) :
    (∑ n ∈ range W, (1 - wheelCentering W n)) = 0 := by
  rw [sum_sub_distrib, sum_wheelCentering hW]
  simp

theorem wheelCentering_sq (W n : ℕ) :
    wheelCentering W n ^ 2 = wheelFactor W * wheelCentering W n := by
  unfold wheelCentering
  split_ifs <;> ring

theorem sum_wheelCentering_sq {W : ℕ} (hW : 0 < W) :
    (∑ n ∈ range W, wheelCentering W n ^ 2) = (W : ℝ) * wheelFactor W := by
  simp_rw [wheelCentering_sq]
  rw [← mul_sum, sum_wheelCentering hW]
  ring

/-- Exact period energy of the correction. No independence estimate is used. -/
theorem sum_sq_one_sub_wheelCentering {W : ℕ} (hW : 0 < W) :
    (∑ n ∈ range W, (1 - wheelCentering W n) ^ 2) =
      (W : ℝ) * (wheelFactor W - 1) := by
  calc
    (∑ n ∈ range W, (1 - wheelCentering W n) ^ 2) =
        ∑ n ∈ range W, (1 - 2 * wheelCentering W n + wheelCentering W n ^ 2) := by
      apply sum_congr rfl
      intro n _
      ring
    _ = (∑ _n ∈ range W, (1 : ℝ)) - 2 * (∑ n ∈ range W, wheelCentering W n) +
        (∑ n ∈ range W, wheelCentering W n ^ 2) := by
      rw [sum_add_distrib, sum_sub_distrib, mul_sum]
    _ = (W : ℝ) - 2 * W + W * wheelFactor W := by
      rw [sum_wheelCentering hW, sum_wheelCentering_sq hW]
      simp
    _ = (W : ℝ) * (wheelFactor W - 1) := by ring

/-- A convenient coefficient L1 bound, independent of the wheel amplitude. -/
theorem sum_abs_one_sub_wheelCentering_le {W : ℕ} (hW : 0 < W) :
    (∑ n ∈ range W, |1 - wheelCentering W n|) ≤ 2 * (W : ℝ) := by
  calc
    (∑ n ∈ range W, |1 - wheelCentering W n|) ≤
        ∑ n ∈ range W, (1 + wheelCentering W n) := by
      apply sum_le_sum
      intro n _
      simpa only [abs_one, abs_of_nonneg (wheelCentering_nonneg W n)] using
        (abs_sub (1 : ℝ) (wheelCentering W n))
    _ = 2 * (W : ℝ) := by
      rw [sum_add_distrib, sum_wheelCentering hW]
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      ring

end RiemannResearch.Analysis.LogarithmicPrimePairs
