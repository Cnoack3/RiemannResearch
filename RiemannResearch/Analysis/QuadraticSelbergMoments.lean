/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergHarmonic
import RiemannResearch.Analysis.QuadraticSelbergParseval
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# All Cesàro moments of a summable cosine series with a vanishing error

The recursion retains the positive and negative frequency shifts from
the product of cosines. At degree zero it retains every integer-sampling
alias. Boundedness of the observed sequence follows from the expansion.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

/-- Frequency coefficient of the k-th power, including the zero mode. -/
def powerCoefficient {ι : Type} (w θ : ι → ℝ) : ℕ → ℝ → ℝ
  | 0, φ => aliasWeight 0 φ
  | k + 1, φ => ∑' i, w i * ((powerCoefficient w θ k (φ - θ i) +
      powerCoefficient w θ k (φ + θ i)) / 2)

private theorem cosine_signal_bounded {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (b : ℕ → ℝ)
    (he : Tendsto (fun j => b j - ∑' i, w i * Real.cos (j * θ i)) atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ j, |b j| ≤ B := by
  obtain ⟨C, hc⟩ := he.abs.bddAbove_range
  refine ⟨C + ∑' i, |w i|, fun j => ?_⟩
  let a := ∑' i, w i * Real.cos (j * θ i)
  have hd : |b j - a| ≤ C := hc (Set.mem_range_self j)
  have ha : |a| ≤ ∑' i, |w i| :=
    (bounded_pair (v := fun i => Real.cos (j * θ i)) hw
      (fun _ => Real.abs_cos_le_one _)).2
  simpa only [sub_add_cancel] using (abs_add_le (b j - a) a).trans (add_le_add hd ha)

private theorem harmonic_product (b : ℕ → ℝ) (φ ψ : ℝ) (M : ℕ) :
    (harmonic b (φ - ψ) M + harmonic b (φ + ψ) M) / 2 =
      harmonic (fun j => b j * Real.cos (j * φ)) ψ M := by
  unfold harmonic
  rw [← add_div, ← Finset.sum_add_distrib, div_right_comm, div_eq_mul_inv _ 2, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  ring

/-- Every tested frequency has a limit at every nonnegative integer degree.
Only absolute summability and a vanishing pointwise error are assumed. -/
theorem harmonic_power_limit {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (b : ℕ → ℝ)
    (he : Tendsto (fun j => b j - ∑' i, w i * Real.cos (j * θ i)) atTop (𝓝 0))
    (k : ℕ) (φ : ℝ) :
    Tendsto (harmonic (fun j => b j ^ k) φ) atTop (𝓝 (powerCoefficient w θ k φ)) := by
  induction k generalizing φ with
  | zero =>
    have h := harmonic_limit (fun _ : Unit => (1 : ℝ)) (fun _ => 0)
      (hasSum_fintype _).summable (fun _ => 1) (by simp) φ
    simpa [powerCoefficient] using h
  | succ k ih =>
    obtain ⟨B, hb⟩ := cosine_signal_bounded w θ hw b he
    let c (j : ℕ) := b j ^ k * Real.cos (j * φ)
    let a (j : ℕ) := ∑' i, w i * Real.cos (j * θ i)
    have hc (j : ℕ) : |c j| ≤ B ^ k := by
      unfold c
      rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (Real.abs_cos_le_one _)).trans
        (pow_le_pow_left₀ (abs_nonneg _) (hb j) _)
    have hp (i : ι) : Tendsto (harmonic c (θ i)) atTop
        (𝓝 ((powerCoefficient w θ k (φ - θ i) + powerCoefficient w θ k (φ + θ i)) / 2)) :=
      (((ih (φ - θ i)).add (ih (φ + θ i))).div_const 2).congr'
        (Eventually.of_forall fun M => harmonic_product (fun j => b j ^ k) φ (θ i) M)
    have hd : ∀ᶠ M : ℕ in atTop, ∀ i, ‖w i * harmonic c (θ i) M‖ ≤ |w i| * B ^ k := by
      refine Eventually.of_forall fun M i => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (bounded_harmonic hc _ _) (abs_nonneg _)
    have ht : Tendsto (fun M : ℕ => (∑ j ∈ Finset.range (M + 1), c j * a j) /
        ((M + 1 : ℕ) : ℝ)) atTop (𝓝 (powerCoefficient w θ (k + 1) φ)) := by
      rw [powerCoefficient]
      exact (tendsto_tsum_of_dominated_convergence (hw.abs.mul_right (B ^ k))
        (fun i => (hp i).const_mul (w i)) hd).congr'
          (Eventually.of_forall fun M => harmonic_sum w θ hw c M)
    have hz : Tendsto (fun j => c j * (b j - a j)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun j => B ^ k * ‖b j - a j‖)
      · intro j
        rw [norm_mul, Real.norm_eq_abs (c j)]
        exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _)
      · simpa only [norm_zero, mul_zero] using he.norm.const_mul (B ^ k)
    have hu := (cesaro_zero hz).add ht
    rw [zero_add] at hu
    refine hu.congr' (Eventually.of_forall fun M => ?_)
    dsimp only [harmonic]
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by unfold c; ring

/-- All ordinary moments converge on the full sequence of initial segments. -/
theorem moment_limit {ι : Type} (w θ : ι → ℝ) (hw : Summable w) (b : ℕ → ℝ)
    (he : Tendsto (fun j => b j - ∑' i, w i * Real.cos (j * θ i)) atTop (𝓝 0))
    (k : ℕ) :
    ∃ m : ℝ, Tendsto (fun M : ℕ => (∑ j ∈ Finset.range (M + 1), b j ^ k) /
      ((M + 1 : ℕ) : ℝ)) atTop (𝓝 m) := by
  refine ⟨powerCoefficient w θ k 0, ?_⟩
  refine (harmonic_power_limit w θ hw b he k 0).congr' (Eventually.of_forall fun M => ?_)
  simp only [harmonic, mul_zero, Real.cos_zero, mul_one]

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.harmonic_power_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms harmonic_power_limit

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.moment_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moment_limit

end RiemannResearch.Analysis.QuadraticSelbergWindow
