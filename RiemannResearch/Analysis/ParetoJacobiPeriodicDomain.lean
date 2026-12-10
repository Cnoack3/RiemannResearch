import RiemannResearch.Analysis.ParetoJacobiDomain
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Lean.Elab.Tactic.Omega

/-!
# Periodic tails and the Pareto Jacobi domain

For any positive period `p`, a sequence periodic from site `N` has finite
Pareto energy. Its Jacobi image has finite energy exactly when the original
sequence is two-periodic on that same tail. Consequently, for eventually
periodic sequences, membership in the first Jacobi domain is equivalent to
membership in every iterate domain.

This strengthens the global periodic-domain statement in §§5–6 of
`RiemannResearch/RH/MellinJacobiOperator20260928.md` to arbitrary periodic tails
and makes the converse to `EventuallyTwoPeriodic.iterateDomain` explicit.

The general Jacobi domain framework is classical; see G. Teschl,
*Jacobi Operators and Completely Integrable Nonlinear Lattices*, §2.6:
https://www.mat.univie.ac.at/~gerald/ftp/book-jac/jacop.pdf
This module proves the project-specific periodic-tail classification.
-/

noncomputable section

namespace RiemannResearch.Analysis.ParetoJacobi

open scoped BigOperators

/-- A summable real sequence which is periodic on a tail vanishes on that
entire tail. No sign hypothesis on the sequence is needed. -/
theorem eq_zero_on_tail_of_summable_periodic {q : ℕ → ℝ} {N p : ℕ}
    (hp : 0 < p) (hper : ∀ n ≥ N, q (n + p) = q n)
    (hs : Summable q) : ∀ n ≥ N, q n = 0 := by
  intro n hn
  have hiter : ∀ k : ℕ, q (n + k * p) = q n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hper (n + k * p) (by omega), ih]
  have hinj : Function.Injective (fun k : ℕ => n + k * p) := by
    intro k l hkl
    exact mul_right_cancel₀ (ne_of_gt hp) (Nat.add_left_cancel hkl)
  have hconst : Summable (fun _ : ℕ => q n) := by
    simpa only [Function.comp_def, hiter] using hs.comp_injective hinj
  exact (summable_const_iff (q n)).mp hconst

/-- Every sequence with a positive periodic tail is bounded; the finite
initial segment is included in the bound. -/
theorem bounded_of_periodic_tail {f : ℕ → ℂ} {N p : ℕ}
    (hp : 0 < p) (hper : ∀ n ≥ N, f (n + p) = f n) :
    ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C := by
  refine ⟨∑ k ∈ Finset.range (N + p), ‖f k‖, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N + p
    · exact Finset.single_le_sum (fun i _ => norm_nonneg (f i))
        (Finset.mem_range.mpr hn)
    · have he : f n = f (n - p) := by
        calc
          f n = f ((n - p) + p) := congrArg f (by omega)
          _ = f (n - p) := hper (n - p) (by omega)
      rw [he]
      exact ih (n - p) (by omega)

/-- Positive periodic tails always lie in the Pareto Hilbert space. -/
theorem hasFiniteEnergy_of_periodic_tail {f : ℕ → ℂ} {N p : ℕ}
    (hp : 0 < p) (hper : ∀ n ≥ N, f (n + p) = f n) :
    HasFiniteEnergy f := by
  obtain ⟨C, hC⟩ := bounded_of_periodic_tail hp hper
  exact hasFiniteEnergy_of_bounded hC

/-- For an arbitrary positive periodic tail, the first Jacobi domain condition
is exactly two-periodicity on the original tail, with no enlargement of `N`. -/
theorem finiteEnergy_B_iff_twoPeriodic_of_periodic_tail {f : ℕ → ℂ} {N p : ℕ}
    (hp : 0 < p) (hper : ∀ n ≥ N, f (n + p) = f n) :
    HasFiniteEnergy (B f) ↔ ∀ n ≥ N, f (n + 2) = f n := by
  constructor
  · intro hB
    have hs : Summable (fun n : ℕ => ‖f (n + 2) - f n‖ ^ 2) :=
      (finiteEnergy_B_iff (hasFiniteEnergy_of_periodic_tail hp hper)).mp hB
    have hperΔ : ∀ n ≥ N,
        ‖f ((n + p) + 2) - f (n + p)‖ ^ 2 = ‖f (n + 2) - f n‖ ^ 2 := by
      intro n hn
      rw [show (n + p) + 2 = (n + 2) + p by omega,
        hper (n + 2) (by omega), hper n hn]
    intro n hn
    have hz : ‖f (n + 2) - f n‖ ^ 2 = 0 :=
      eq_zero_on_tail_of_summable_periodic hp hperΔ hs n hn
    have hnorm : ‖f (n + 2) - f n‖ = 0 := by nlinarith [sq_nonneg ‖f (n + 2) - f n‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · intro htwo
    exact (show EventuallyTwoPeriodic f from ⟨N, htwo⟩).apply_B.hasFiniteEnergy

/-- The full maximal-domain criterion for a periodic tail. -/
theorem maximalDomain_iff_twoPeriodic_of_periodic_tail {f : ℕ → ℂ} {N p : ℕ}
    (hp : 0 < p) (hper : ∀ n ≥ N, f (n + p) = f n) :
    (HasFiniteEnergy f ∧ HasFiniteEnergy (B f)) ↔
      ∀ n ≥ N, f (n + 2) = f n := by
  constructor
  · intro h
    exact (finiteEnergy_B_iff_twoPeriodic_of_periodic_tail hp hper).mp h.2
  · intro htwo
    exact ⟨hasFiniteEnergy_of_periodic_tail hp hper,
      (finiteEnergy_B_iff_twoPeriodic_of_periodic_tail hp hper).mpr htwo⟩

/-- Among sequences with a fixed positive periodic tail, finite energy of
every Jacobi iterate is equivalent to two-periodicity on that tail. -/
theorem allIterates_finiteEnergy_iff_twoPeriodic_of_periodic_tail
    {f : ℕ → ℂ} {N p : ℕ}
    (hp : 0 < p) (hper : ∀ n ≥ N, f (n + p) = f n) :
    (∀ k : ℕ, HasFiniteEnergy ((B^[k]) f)) ↔
      ∀ n ≥ N, f (n + 2) = f n := by
  constructor
  · intro h
    apply (finiteEnergy_B_iff_twoPeriodic_of_periodic_tail hp hper).mp
    simpa using h 1
  · intro htwo k
    exact ((show EventuallyTwoPeriodic f from ⟨N, htwo⟩).iterateDomain k).1

/-- Membership in every iterate domain is equivalent to membership in the
first domain for any sequence with a positive periodic tail. -/
theorem allIterateDomains_iff_finiteEnergy_B_of_periodic_tail
    {f : ℕ → ℂ} {N p : ℕ}
    (hp : 0 < p) (hper : ∀ n ≥ N, f (n + p) = f n) :
    (∀ k : ℕ, HasFiniteEnergy ((B^[k]) f) ∧
      HasFiniteEnergy (B ((B^[k]) f))) ↔ HasFiniteEnergy (B f) := by
  constructor
  · intro h
    simpa using (h 0).2
  · intro hB
    have htwo := (finiteEnergy_B_iff_twoPeriodic_of_periodic_tail hp hper).mp hB
    exact (show EventuallyTwoPeriodic f from ⟨N, htwo⟩).iterateDomain

/-- In particular, a globally periodic sequence is in the first Jacobi
domain if and only if it is globally two-periodic. -/
theorem finiteEnergy_B_iff_twoPeriodic_of_periodic {f : ℕ → ℂ} {p : ℕ}
    (hp : 0 < p) (hper : ∀ n, f (n + p) = f n) :
    HasFiniteEnergy (B f) ↔ ∀ n, f (n + 2) = f n := by
  simpa only [Nat.zero_le, forall_true_left] using
    (finiteEnergy_B_iff_twoPeriodic_of_periodic_tail
      (N := 0) hp (fun n _ => hper n))

end RiemannResearch.Analysis.ParetoJacobi
