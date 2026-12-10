import RiemannResearch.RH.ParetoCoreRecoveryCost
import RiemannResearch.RH.MellinPositiveOccupations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Native prime recovery inside a unit-occupation prefix

Source: the user's full-mode positive occupation construction. A geometric
tail makes the global operator trace class while the complete finite prefix
needed for a prescribed conductor remains at occupation one. The exact
inverse coefficient energy therefore has no occupation amplification on
that prefix.
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.RH.Pareto.CorePrimeRecovery
open PositiveOccupations CoefficientStabilization
open SparseMellin.ArithmeticCore

theorem prefix_weightedCoefficient_eq {N i : ℕ} (hi : i < N) (j : Fin (i + 1)) :
    weightedCoefficient (prefixGeometricOccupation N) i j = rawCoefficient i j := by
  have hj : j.val < N := lt_of_le_of_lt (Nat.lt_succ_iff.mp j.isLt) hi
  simp only [weightedCoefficient, prefixGeometricOccupation_head N j.val hj,
    Real.sqrt_one, div_one]

/-- The complete finite coefficient norm is exactly its original physical energy. -/
theorem prefix_recoveryCost_eq {N i : ℕ} (hi : i < N) :
    recoveryCost (prefixGeometricOccupation N) i = ‖residueAtom i‖ ^ 2 := by
  unfold recoveryCost
  simp_rw [prefix_weightedCoefficient_eq hi]
  exact rawCoefficient_sum_sq i

theorem prefix_recoveryCost_le_log {N i : ℕ} (hi : i < N) :
    recoveryCost (prefixGeometricOccupation N) i ≤
      Real.log ((i + 2 : ℕ) : ℝ) / ((i + 2 : ℕ) : ℝ) := by
  rw [prefix_recoveryCost_eq hi]
  exact residueAtom_norm_sq_le_log i

/-- A prime p uses the full conductor prefix of rank p-1; occupations beyond
that prefix may be regularized without changing the recovery cost. -/
theorem prefix_prime_recoveryCost_le {p N : ℕ} (hp : p.Prime) (hN : p - 1 ≤ N) :
    recoveryCost (prefixGeometricOccupation N) (p - 2) ≤ Real.log p / p := by
  have hp2 := hp.two_le
  have hi : p - 2 < N := by omega
  have he : p - 2 + 2 = p := Nat.sub_add_cancel hp.two_le
  simpa only [he] using prefix_recoveryCost_le_log hi

/-- Covering the full prime prefix gives only logarithmic squared amplification
of a pointwise error in its complete core vector. -/
theorem prefix_prime_reward_error_sq_le {p N : ℕ} (hp : p.Prime) (hN : p - 1 ≤ N)
    (q q' : Fin (p - 2 + 1) → ℂ) :
    |rewardOfCoordinates (prefixGeometricOccupation N) p q -
      rewardOfCoordinates (prefixGeometricOccupation N) p q'| ^ 2 ≤
      2 * Real.log p * ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2 := by
  have hc := prefix_prime_recoveryCost_le hp hN
  have hp0 : 0 ≤ 2 * (p : ℝ) := by positivity
  have hsum : 0 ≤ ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  calc
    _ ≤ (2 * (p : ℝ)) * recoveryCost (prefixGeometricOccupation N) (p - 2) *
        ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2 :=
      rewardOfCoordinates_error_sq_le _ p q q'
    _ ≤ (2 * (p : ℝ)) * (Real.log p / p) *
        ∑ j : Fin (p - 2 + 1), ‖q j - q' j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hp0) hsum
    _ = _ := by field_simp [hpne]

end RiemannResearch.RH.Pareto.CorePrimeRecovery
