/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergExpansion
import RiemannResearch.Analysis.QuadraticSelbergExcess
import RiemannResearch.Analysis.QuadraticSelbergWindow
import RiemannResearch.Analysis.SelbergSharp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Positive frequency near the upper endpoint of the Selberg residual

The sharp dilation threshold applies to the actual arithmetic residual.
If a prefix average of the indicator of a strict exceedance could be
arbitrarily small on arbitrarily late prefixes, the finite counting
lemma `smallMean_cap` would supply arbitrarily late dilation rows with
no exceedance. This forces positive lower density at every level below
the threshold. A common positive fraction works for all even moments.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.QuadraticSelbergWindow
open SelbergSharp

private theorem indicator_cost (b : ℝ) (N : ℕ) :
    positiveCost (fun j => if b < residual j then 1 else 0) N =
      (((Finset.range N).filter (fun j => b < residual j)).card : ℝ) := by
  unfold positiveCost
  have hp (j : ℕ) : 0 ≤ (if b < residual j then (1 : ℝ) else 0) := by
    split <;> norm_num
  simp only [max_eq_left (hp _)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Every threshold strictly below the spectral mass is exceeded on a
positive fraction of each sufficiently long prefix. -/
theorem peak_frequency (rh : RiemannHypothesis) {b : ℝ} (hb : b < totalCharge) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      c ≤ (((Finset.range (M + 1)).filter (fun j => b < residual j)).card : ℝ) /
        ((M + 1 : ℕ) : ℝ) := by
  let a : ℕ → ℝ := fun j => if b < residual j then 1 else 0
  have h : ¬SmallMean a := by
    intro ha
    apply (not_le_of_gt hb)
    apply (sharp_threshold rh b).mp
    intro ε hε H N
    obtain ⟨k, hk, hrow⟩ := smallMean_cap ha (1 / 2) (by norm_num) H N
    refine ⟨k, hk, fun r hr hrH => ?_⟩
    have hu := hrow r hr hrH
    by_cases ht : b < residual (k * r)
    · norm_num [a, ht] at hu
    · exact (le_of_not_gt ht).trans (le_add_of_nonneg_right hε.le)
  unfold SmallMean at h
  obtain ⟨c, hc⟩ := not_forall.mp h
  obtain ⟨hp, hf⟩ := Classical.not_imp.mp hc
  refine ⟨c, hp, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (not_frequently.mp hf)] with M hm
  apply (le_div_iff₀ (by positivity : 0 < ((M + 1 : ℕ) : ℝ))).mpr
  rw [← indicator_cost]
  exact (lt_of_not_ge hm).le

/-- The same constant and the same initial cutoff work simultaneously
for every even moment, with the zeroth moment included. -/
theorem peak_even_powers (rh : RiemannHypothesis) {b : ℝ} (hb : 0 < b)
    (hQ : b < totalCharge) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, ∀ n : ℕ,
      c * b ^ (2 * n) ≤ (∑ j ∈ Finset.range (M + 1), residual j ^ (2 * n)) /
        ((M + 1 : ℕ) : ℝ) := by
  obtain ⟨c, hc, hd⟩ := peak_frequency rh hQ
  refine ⟨c, hc, ?_⟩
  filter_upwards [hd] with M hM
  intro n
  let S := (Finset.range (M + 1)).filter (fun j => b < residual j)
  have hl : (S.card : ℝ) * b ^ (2 * n) ≤
      ∑ j ∈ Finset.range (M + 1), residual j ^ (2 * n) := by
    calc
      _ = ∑ _j ∈ S, b ^ (2 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, residual j ^ (2 * n) :=
        Finset.sum_le_sum fun _ hj => pow_le_pow_left₀ hb.le (Finset.mem_filter.mp hj).2.le _
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro j _ _
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) _
  refine (mul_le_mul_of_nonneg_right hM (pow_nonneg hb.le (2 * n))).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.peak_frequency' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peak_frequency

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.peak_even_powers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms peak_even_powers

end RiemannResearch.Analysis.QuadraticSelbergWindow
