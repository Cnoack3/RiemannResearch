/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The numerical density saving and finite edge term in harmonic transfer

With y = 1 − σ, the central density envelopes below are obtained by multiplying
the published bounds for A(σ) by y. See the Analytic Number Theory Exponent
Database, Theorems 11.16, 11.22 and Corollary 11.31:
https://teorth.github.io/expdb/blueprint/zero-density-chapter.html .
At σ = 1/2 the total count supplies the required exponent.

The last two lemmas isolate the finite deduction from the zero-free width and
a count of the extreme occurrences. For the literature inputs see Bellotti,
https://arxiv.org/abs/2306.10680 (Theorem 1.3) and
https://arxiv.org/abs/2508.02041 (Corollary 1.4).
-/

noncomputable section
open scoped BigOperators

namespace RiemannResearch.Analysis.HorizontalTransferDensity

/-- A checked choice of upper counting exponent on the central interval. -/
def centralDensityExponent (y : ℝ) : ℝ :=
  if y < 2 / 9 then 9 * y / (8 - 16 * y)
  else if y < 12 / 53 then 9 * y / (6 - 7 * y)
  else if y < 4 / 17 then 6 * y / (4 - 5 * y)
  else if y < 40 / 167 then 15 * y / (10 - 13 * y)
  else if y < 6 / 25 then 9 * y / (6 - 8 * y)
  else 15 * y / (8 - 5 * y)

private theorem branch_saving {l u y a b c δ : ℝ}
    (hc : 0 ≤ c) (hl : l ≤ y) (hu : y ≤ u) (hden : 0 < b - c * u)
    (hleft : a * l ≤ (4 * l - δ) * (b - c * l))
    (hsec : 0 ≤ 4 * b + δ * c - a - 4 * c * (l + u)) :
    δ ≤ 4 * y - a * y / (b - c * y) := by
  have hpos : 0 < b - c * y := by
    linarith only [hden, mul_le_mul_of_nonneg_left hu hc]
  have hs : 0 ≤ 4 * b + δ * c - a - 4 * c * (l + y) := by
    have hshift : l + y ≤ l + u := by linarith only [hu]
    have hcy := mul_le_mul_of_nonneg_left hshift (show 0 ≤ 4 * c by positivity)
    linarith only [hsec, hcy]
  have hp : a * y ≤ (4 * y - δ) * (b - c * y) := by
    nlinarith only [hleft, mul_nonneg (sub_nonneg.mpr hl) hs]
  linarith only [(div_le_iff₀ hpos).2 hp]

/-- All six rational intervals have the same lower saving, including both
ends of the full range. -/
theorem central_density_saving {y : ℝ} (hl : 13 / 60 ≤ y) (hu : y ≤ 1 / 2) :
    24500 / 56947 ≤ 4 * y - centralDensityExponent y := by
  unfold centralDensityExponent
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · exact branch_saving (l := 13 / 60) (u := 2 / 9)
      (by norm_num) hl h₁.le (by norm_num) (by norm_num) (by norm_num)
  · exact branch_saving (l := 2 / 9) (u := 12 / 53)
      (by norm_num) (le_of_not_gt h₁) h₂.le (by norm_num) (by norm_num) (by norm_num)
  · exact branch_saving (l := 12 / 53) (u := 4 / 17)
      (by norm_num) (le_of_not_gt h₂) h₃.le (by norm_num) (by norm_num) (by norm_num)
  · exact branch_saving (l := 4 / 17) (u := 40 / 167)
      (by norm_num) (le_of_not_gt h₃) h₄.le (by norm_num) (by norm_num) (by norm_num)
  · exact branch_saving (l := 40 / 167) (u := 6 / 25)
      (by norm_num) (le_of_not_gt h₄) h₅.le (by norm_num) (by norm_num) (by norm_num)
  · exact branch_saving (l := 6 / 25) (u := 1 / 2)
      (by norm_num) (le_of_not_gt h₅) hu (by norm_num) (by norm_num) (by norm_num)

/-- The minimum for this choice of branches is attained at y = 40/167. -/
theorem central_density_saving_attained :
    4 * (40 / 167 : ℝ) - centralDensityExponent (40 / 167) = 24500 / 56947 := by
  norm_num [centralDensityExponent]

/-- A strict margin in the squared-weight exponent is available for every
saving below the sharp numerical bound for these six branches. -/
theorem central_diagonal_exponent_lt {y q s : ℝ} (hl : 13 / 60 ≤ y) (hu : y ≤ 1 / 2)
    (hq : q ≤ centralDensityExponent y) (hs : s < 24500 / 56947) :
    q + 4 * (1 / 2 - y) < 2 - s := by
  linarith only [central_density_saving hl hu, hq, hs]

/-- The signed horizontal weight of one occurrence with displacement d is
bounded at every real frequency up to the inclusive cutoff (2L−g)/(1−2w). -/
theorem edge_cosh_weight_le {L g w u d : ℝ} (hw : w < 1 / 2)
    (hu : |u| ≤ (2 * L - g) / (1 - 2 * w)) (hd : 0 ≤ d) (hwd : d ≤ 1 / 2 - w) :
    Real.cosh (u * d) - 1 ≤ Real.exp L * Real.exp (-g / 2) := by
  have hden : 0 < 1 - 2 * w := by linarith only [hw]
  have hid : (2 * L - g) / (1 - 2 * w) * (1 / 2 - w) = L + -g / 2 := by
    field_simp [hden.ne']
    <;> ring
  have hprod : |u| * d ≤ L + -g / 2 := by
    rw [← hid]
    exact mul_le_mul hu hwd hd ((abs_nonneg u).trans hu)
  have h1 := Real.exp_le_exp.mpr (le_abs_self (u * d))
  have h2 := Real.exp_le_exp.mpr (neg_le_abs (u * d))
  rw [abs_mul, abs_of_nonneg hd] at h1 h2
  rw [Real.cosh_eq, ← Real.exp_add]
  have h3 := Real.exp_le_exp.mpr hprod
  linarith only [h1, h2, h3]

/-- Distinct occurrence labels may have the same ordinate. Only their number,
their displacements and a unit phase bound enter this finite estimate. -/
theorem finite_edge_correction_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) (d : ι → ℝ)
    {L g w u : ℝ} (hw : w < 1 / 2) (hu : |u| ≤ (2 * L - g) / (1 - 2 * w))
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hd : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1 / 2 - w) :
    ‖∑ i ∈ s, z i * ((Real.cosh (u * d i) - 1 : ℝ) : ℂ)‖ / Real.exp L ≤
      (s.card : ℝ) * Real.exp (-g / 2) := by
  apply (div_le_iff₀ (Real.exp_pos L)).2
  calc
    _ ≤ ∑ i ∈ s, ‖z i * ((Real.cosh (u * d i) - 1 : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, Real.exp L * Real.exp (-g / 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have h0 := sub_nonneg.mpr (Real.one_le_cosh (u * d i))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact (mul_le_of_le_one_left h0 (hz i hi)).trans
        (edge_cosh_weight_le hw hu (hd i hi).1 (hd i hi).2)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- info: 'RiemannResearch.Analysis.HorizontalTransferDensity.central_density_saving' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms central_density_saving

/-- info: 'RiemannResearch.Analysis.HorizontalTransferDensity.finite_edge_correction_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_edge_correction_le

/-- info: 'RiemannResearch.Analysis.HorizontalTransferDensity.central_density_saving_attained' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms central_density_saving_attained

end RiemannResearch.Analysis.HorizontalTransferDensity
