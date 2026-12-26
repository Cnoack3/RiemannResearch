/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Parseval identity for sampled real cosine series

The time mean square keeps the full alias contribution, even if distinct
frequencies coincide after sampling. A nonnegative spectrum prevents
cancellation at every individual frequency.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

def squareMean (b : ℕ → ℝ) (M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), (b j) ^ 2) / ((M + 1 : ℕ) : ℝ)

theorem bounded_pair {ι : Type} {w v : ι → ℝ} (hw : Summable w)
    (hv : ∀ i, |v i| ≤ 1) :
    Summable (fun i => w i * v i) ∧ |∑' i, w i * v i| ≤ ∑' i, |w i| := by
  have h (i : ι) : ‖w i * v i‖ ≤ |w i| := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv i)
  exact ⟨Summable.of_norm_bounded hw.abs h, by
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hw.abs.hasSum h⟩

theorem bounded_harmonic {b : ℕ → ℝ} {B : ℝ} (hb : ∀ j, |b j| ≤ B)
    (φ : ℝ) (M : ℕ) : |harmonic b φ M| ≤ B := by
  have hn : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  rw [harmonic, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range (M + 1), B := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hb j)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem harmonic_sum {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (b : ℕ → ℝ)
    (M : ℕ) :
    (∑' i, w i * harmonic b (θ i) M) =
      (∑ j ∈ Finset.range (M + 1), b j * ∑' i, w i * Real.cos (j * θ i)) /
        ((M + 1 : ℕ) : ℝ) := by
  have h (S : Finset ℕ) :
      HasSum (fun i => ∑ j ∈ S, b j * (w i * Real.cos (j * θ i)))
        (∑ j ∈ S, b j * ∑' i, w i * Real.cos (j * θ i)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((summable_cos w θ hw j).hasSum.mul_left (b j)).add ih
  rw [← (h (Finset.range (M + 1))).tsum_eq, ← tsum_div_const]
  apply tsum_congr
  intro i
  rw [harmonic, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (fun x : ℝ => x / ((M + 1 : ℕ) : ℝ))
    (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

/-- Every inner alias series converges absolutely. -/
theorem alias_inner_summable {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (φ : ℝ) :
    Summable (fun k => w k * aliasWeight (θ k) φ) :=
  (bounded_pair (v := fun k => aliasWeight (θ k) φ) hw (fun k => by
    rw [abs_of_nonneg (alias_nonneg _ _)]
    exact alias_le_one _ _)).1

/-- The outer series in the Parseval identity converges absolutely. -/
theorem square_mass_summable {ι : Type} (w θ : ι → ℝ) (hw : Summable w) :
    Summable (fun i => w i * ∑' k, w k * aliasWeight (θ k) (θ i)) := by
  apply Summable.of_norm_bounded (hw.abs.mul_right (∑' k, |w k|))
  intro i
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (bounded_pair (v := fun k => aliasWeight (θ k) (θ i)) hw (fun k => by
    rw [abs_of_nonneg (alias_nonneg _ _)]
    exact alias_le_one _ _)).2

/-- The contribution of a single weight cannot be lost to aliasing. -/
theorem square_mass_lower {ι : Type} (w θ : ι → ℝ) (hw : Summable w)
    (hn : ∀ i, 0 ≤ w i) (i : ι) :
    w i ^ 2 / 2 ≤ ∑' j, w j * ∑' k, w k * aliasWeight (θ k) (θ j) := by
  have hnon (j k : ι) : 0 ≤ w k * aliasWeight (θ k) (θ j) :=
    mul_nonneg (hn k) (alias_nonneg _ _)
  have h₁ := (alias_inner_summable w θ hw (θ i)).le_tsum i (fun k _ => hnon i k)
  have h₂ := (square_mass_summable w θ hw).le_tsum i
    (fun j _ => mul_nonneg (hn j) (tsum_nonneg (hnon j)))
  apply le_trans _ h₂
  rw [show w i ^ 2 / 2 = w i * (w i * (1 / 2)) by ring]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (half_le_self (θ i)) (hn i)).trans h₁) (hn i)

theorem square_mass_pos {ι : Type} (w θ : ι → ℝ) (hw : Summable w)
    (hn : ∀ i, 0 ≤ w i) (i : ι) (hi : 0 < w i) :
    0 < ∑' j, w j * ∑' k, w k * aliasWeight (θ k) (θ j) :=
  lt_of_lt_of_le (by positivity) (square_mass_lower w θ hw hn i)

/-- Exact mean square with both signs of each integer-sampling alias.
The weights may have either sign and the asymptotic error only needs to vanish. -/
theorem square_limit {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (b : ℕ → ℝ)
    (he : Tendsto (fun j => b j - ∑' i, w i * Real.cos (j * θ i)) atTop (𝓝 0)) :
    Tendsto (squareMean b) atTop
      (𝓝 (∑' i, w i * ∑' k, w k * aliasWeight (θ k) (θ i))) := by
  let a (j : ℕ) := ∑' i, w i * Real.cos (j * θ i)
  obtain ⟨C, hc⟩ := he.abs.bddAbove_range
  let B := C + ∑' i, |w i|
  have hb (j : ℕ) : |b j| ≤ B := by
    have he' : |b j - a j| ≤ C := hc (Set.mem_range_self j)
    have ha : |a j| ≤ ∑' i, |w i| :=
      (bounded_pair (v := fun i => Real.cos (j * θ i)) hw
        (fun _ => Real.abs_cos_le_one _)).2
    simpa only [sub_add_cancel] using
      (abs_add_le (b j - a j) (a j)).trans (add_le_add he' ha)
  have hd : ∀ᶠ M : ℕ in atTop, ∀ i, ‖w i * harmonic b (θ i) M‖ ≤ |w i| * B := by
    refine Eventually.of_forall fun M i => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (bounded_harmonic hb _ _) (abs_nonneg _)
  have ht : Tendsto (fun M => (∑ j ∈ Finset.range (M + 1), b j * a j) /
      ((M + 1 : ℕ) : ℝ)) atTop (𝓝 (∑' i, w i * ∑' k, w k * aliasWeight (θ k) (θ i))) :=
    (tendsto_tsum_of_dominated_convergence (hw.abs.mul_right B)
      (fun i => (harmonic_limit w θ hw b he (θ i)).const_mul (w i)) hd).congr'
        (Eventually.of_forall fun M => harmonic_sum w θ hw b M)
  have hz : Tendsto (fun j => b j * (b j - a j)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j => B * ‖b j - a j‖)
    · intro j
      rw [norm_mul, Real.norm_eq_abs (b j)]
      exact mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)
    · simpa only [norm_zero, mul_zero] using he.norm.const_mul B
  have hu := (cesaro_zero hz).add ht
  rw [zero_add] at hu
  apply hu.congr'
  refine Eventually.of_forall fun M => ?_
  dsimp only [squareMean]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.square_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_limit

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.square_mass_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms square_mass_lower

end RiemannResearch.Analysis.QuadraticSelbergWindow
