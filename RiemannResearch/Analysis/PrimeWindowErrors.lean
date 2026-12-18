import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix and lag errors in prime windows

Sources: the RH editions of What one interval of primes can detect
and From spectral interval masses to logarithmic prime pairs, p. i.
These finite estimates separate the analytic prime-counting errors
from normalization. They work for arbitrary real weights.
-/
noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeWindowErrors

/-- Pointwise gain near the left endpoint. Only the observed denominator
has to be positive. The reference mass can even vanish. -/
theorem prefix_bound {n N v J a b : ℝ} (hp : 0 < N)
    (ha : |n - v * J| ≤ a) (hb : |N - J| ≤ b) :
    |n / N - v| ≤ (a + |v| * b) / N := by
  rw [show n / N - v = (n - N * v) / N by field_simp, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  have he : n - N * v = (n - v * J) - v * (N - J) := by ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ha ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- An exact lag expansion keeps the floor in the number of shifts.
The error charges a single common baseline and one budget per endpoint. -/
theorem lag_expansion {ι : Type*} (I : Finset ι) (C D E : ι → ℝ) (p c X : ℝ)
    (h : ∀ i ∈ I, C i = D i + X * p + E i) :
    (∑ i ∈ I, C i) - ((I.card : ℝ) * (X * c) + ∑ i ∈ I, D i) =
      (I.card : ℝ) * (X * (p - c)) + ∑ i ∈ I, E i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  ring

theorem lag_error {ι : Type*} (I : Finset ι) (C D E : ι → ℝ) {p c X b : ℝ}
    (h : ∀ i ∈ I, C i = D i + X * p + E i) (hb : |p - c| ≤ b) :
    |(∑ i ∈ I, C i) - ((I.card : ℝ) * (X * c) + ∑ i ∈ I, D i)| ≤
      (I.card : ℝ) * (|X| * b) + ∑ i ∈ I, |E i| := by
  rw [lag_expansion I C D E p c X h]
  refine (abs_add_le _ _).trans (add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _))
  rw [abs_mul, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) (Nat.cast_nonneg _)

/-- info: 'RiemannResearch.Analysis.PrimeWindowErrors.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prefix_bound

/-- info: 'RiemannResearch.Analysis.PrimeWindowErrors.lag_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lag_error

end RiemannResearch.Analysis.PrimeWindowErrors
