/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.SinePalmLaplaceTest
import RiemannResearch.Analysis.GapBlockEquicontinuity

/-! # A finite lower envelope for the actual joint Laplace transform

Source: the Compact Orbit neighboring-gap question. Jensen's tangent
inequality and two telescoping sums give a uniform floor for every order
pair. The coefficient tracks the two omitted starts exactly.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.GapLaplace
open ActualInfinitePrimeTorus ActualZeroOrdinate GapBlockEquicontinuity

theorem shifted {T : ℝ} (ht : 1 ≤ T) (m r : ℕ) :
    ∑ j ∈ Finset.range m, cutoffGap T (j + r) ≤ T := by
  have h : ∑ j ∈ Finset.range m, cutoffGap T (j + r) =
      cutoffOrdinate T (m + r) - cutoffOrdinate T r := by
    simpa [cutoffGap, Nat.add_right_comm] using
      Finset.sum_range_sub (fun j => cutoffOrdinate T (j + r)) m
  have hr : 0 ≤ cutoffOrdinate T r := by
    by_cases hn : r < Ncount 0 T
    · exact (cutoffOrdinate_bounds hn).1.le
    rw [cutoffOrdinate_of_count_le (le_of_not_gt hn)]
    exact zero_le_one.trans ht
  rw [h]
  exact (sub_le_self _ hr).trans (cutoffOrdinate_le T _)

private theorem tangent_sum {n : ℕ} (hn : 0 < n) {u : ℕ → ℝ} {c : ℝ}
    (h : ∑ k ∈ Finset.range n, u k ≤ (n : ℝ) * c) :
    Real.exp (-c) ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Real.exp (-u k) := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
  calc
    _ ≤ Real.exp (-c) * ∑ k ∈ Finset.range n, (c - u k + 1) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      linarith
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c - u k))
        (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, show -c + (c - u k) = -u k by ring]

/-- The same cutoff height and the same coefficient work for all i,j. -/
theorem actual_lap_floor {T : ℝ} (ht : 1 ≤ T) (hn : 0 < Ncount 0 T - 2) (i j : ℕ) :
    Real.exp (-(((i : ℝ) + j) * coefficient 2 T)) ≤ lap (unfoldedBlockLaw T 2) i j := by
  let m := Ncount 0 T - 2
  let L := Real.log T / (2 * Real.pi)
  have hl : 0 ≤ L := div_nonneg (Real.log_nonneg ht) (by positivity)
  let u := fun k => (i : ℝ) * (L * cutoffGap T (k + 0)) + (j : ℝ) * (L * cutoffGap T (k + 1))
  have hm : 0 < (m : ℝ) := by exact_mod_cast hn
  have h : ∑ k ∈ Finset.range m, u k ≤ (m : ℝ) * (((i : ℝ) + j) * coefficient 2 T) := by
    unfold u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (shifted ht m 0) hl) (Nat.cast_nonneg i))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (shifted ht m 1) hl)
        (Nat.cast_nonneg j))).trans_eq ?_
    change _ = (m : ℝ) * (((i : ℝ) + j) * (L * T / (m : ℝ)))
    field_simp
  apply (tangent_sum hn h).trans_eq
  rw [lap, unfoldedBlockLaw, integral_rankLaw hn, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change Real.exp (-u k) = decay (L * cutoffGap T (k + 0)) ^ i *
    decay (L * cutoffGap T (k + 1)) ^ j
  unfold decay u
  rw [max_eq_left (mul_nonneg hl (cutoffGap_nonneg T _)),
    max_eq_left (mul_nonneg hl (cutoffGap_nonneg T _)), ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem actual_lap_eventually (i j : ℕ) {a : ℝ} (ha : a < Real.exp (-((i : ℝ) + j))) :
    ∀ᶠ T : ℝ in atTop, a < lap (unfoldedBlockLaw T 2) i j := by
  have h := (((coefficient_tendsto_one 2).const_mul ((i : ℝ) + j)).neg).rexp
  rw [mul_one] at h
  filter_upwards [h.eventually (lt_mem_nhds ha), eventually_ge_atTop 1,
    valid_eventually (fun _ => 2) (validFraction_fixed_limit 2)] with T he ht hn
  exact lt_of_lt_of_le he (actual_lap_floor ht hn i j)

/--
info: 'RiemannResearch.Analysis.GapLaplace.actual_lap_floor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms actual_lap_floor

end RiemannResearch.Analysis.GapLaplace
