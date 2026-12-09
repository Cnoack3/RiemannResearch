import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Bornology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Signed discrepancy on a dense class of tests

This module isolates the Banach-space argument in the Ford–Zaharescu test
problem (Ford and Zaharescu, Theorem 4, https://arxiv.org/abs/math/0405459). The arithmetic fixed-mode limit, density in the test norm, and the
concrete definition of the discrepancy functional are analytic inputs.
-/

open Filter
open scoped Topology

namespace RiemannResearch.SignedDiscrepancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One-sided ramps of variation at most two recover each endpoint statistic. -/
theorem ramp_limit_le_twice_norm (A : E →L[ℝ] ℝ) (ramp : ℕ → E) (m : ℝ)
    (hramp : ∀ k, ‖ramp k‖ ≤ 2)
    (hm : Tendsto (fun k => A (ramp k)) atTop (𝓝 m)) :
    ‖m‖ ≤ 2 * ‖A‖ := by
  apply le_of_tendsto hm.norm
  apply Filter.Eventually.of_forall
  intro k
  calc
    ‖A (ramp k)‖ ≤ ‖A‖ * ‖ramp k‖ := A.le_opNorm _
    _ ≤ ‖A‖ * 2 := mul_le_mul_of_nonneg_left (hramp k) (norm_nonneg _)
    _ = 2 * ‖A‖ := mul_comm _ _

/-- Convergence on a dense class extends under a common operator-norm bound. -/
theorem tendsto_of_dense_tests
    (A : ℕ → E →L[ℝ] ℝ) (limit : E →L[ℝ] ℝ) (tests : Set E)
    (hdense : Dense tests)
    (htests : ∀ y ∈ tests, Tendsto (fun n => A n y) atTop (𝓝 (limit y)))
    (C : ℝ) (hC : ∀ n, ‖A n‖ ≤ C) (x : E) :
    Tendsto (fun n => A n x) atTop (𝓝 (limit x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hC0 : 0 ≤ C := (norm_nonneg (A 0)).trans (hC 0)
  have hden : 0 < C + ‖limit‖ + 1 := by positivity
  obtain ⟨y, hy, hxy⟩ := hdense.exists_dist_lt x
    (show 0 < (ε / 2) / (C + ‖limit‖ + 1) by positivity)
  have hnear := (lt_div_iff₀ hden).mp hxy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htests y hy) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hleft : dist (A n x) (A n y) ≤ C * dist x y := by
    simp only [dist_eq_norm, ← map_sub]
    exact ((A n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hright : dist (limit y) (limit x) ≤ ‖limit‖ * dist x y := by
    rw [dist_comm (limit y) (limit x)]
    simpa only [dist_eq_norm, map_sub] using limit.le_opNorm (x - y)
  have hmid := hN n hn
  have htri₁ := dist_triangle (A n x) (A n y) (limit x)
  have htri₂ := dist_triangle (A n y) (limit y) (limit x)
  nlinarith [show 0 ≤ dist x y from dist_nonneg]

/-- When discrepancy and operator norm control one another, the common
discrepancy bound is equivalent to convergence on every Banach-space test. -/
theorem all_tests_iff_bounded_discrepancy [CompleteSpace E]
    (A : ℕ → E →L[ℝ] ℝ) (limit : E →L[ℝ] ℝ) (tests : Set E)
    (hdense : Dense tests)
    (htests : ∀ y ∈ tests, Tendsto (fun n => A n y) atTop (𝓝 (limit y)))
    (discrepancy : ℕ → ℝ)
    (hupper : ∀ n, ‖A n‖ ≤ discrepancy n)
    (hramps : ∀ n, discrepancy n ≤ 2 * ‖A n‖) :
    (∀ x, Tendsto (fun n => A n x) atTop (𝓝 (limit x))) ↔
      ∃ C : ℝ, ∀ n, discrepancy n ≤ C := by
  constructor
  · intro hall
    have hpoint : ∀ x : E, ∃ B : ℝ, ∀ n, ‖A n x‖ ≤ B := by
      intro x
      obtain ⟨B, hB⟩ :=
        (Metric.isBounded_range_of_tendsto (fun n => ‖A n x‖) (hall x).norm).bddAbove
      exact ⟨B, fun n => hB (Set.mem_range_self n)⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hpoint
    exact ⟨2 * C, fun n => (hramps n).trans (by linarith [hC n])⟩
  · rintro ⟨C, hC⟩ x
    exact tendsto_of_dense_tests A limit tests hdense htests C
      (fun n => (hupper n).trans (hC n)) x

end RiemannResearch.SignedDiscrepancy
