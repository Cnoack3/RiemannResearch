/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.InterlacedXiKernels
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Signed divided differences of real xi resolvents

Divided differences in x = q² use the sign for which a single
reciprocal kernel has positive differences. On a separated finite grid,
every order has an exact product representation. Infinite signed
sums inherit convergence from the individual real-line evaluations.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.InterlacedXiKernels

/-- Signed divided differences on the nodes xᵢ = qᵢ². The index n is the order,
so n+1 real readings are used. -/
def dividedDifference : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, f => f 0
  | n + 1, q, f =>
    (dividedDifference n q f -
      dividedDifference n (fun i => q (i + 1)) (fun i => f (i + 1))) /
      ((q (n + 1)) ^ 2 - (q 0) ^ 2)

theorem Separated.tail {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 1)) :
    Separated (fun i => q (i + 1)) n :=
  ⟨fun i hi => hq.1 (i + 1) (Nat.succ_lt_succ hi), fun i j hij hj =>
    hq.2 (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)⟩

private theorem node_nonzero {q d : ℝ} (hq : 1 / 2 ≤ q) (hd : |d| < 1 / 2) (γ : ℝ) :
    (q : ℂ) ^ 2 - spectralPoint d γ ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re, spectralPoint_re,
    Complex.zero_re] at he
  have hb := abs_lt.mp hd
  have h₁ : 0 < q - d := by linarith
  have h₂ : 0 < q + d := by linarith
  nlinarith only [he, mul_pos h₁ h₂, sq_nonneg γ]

private theorem square_gap_pos {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 2)) :
    0 < (q (n + 1)) ^ 2 - (q 0) ^ 2 := by
  have hg := hq.2 0 (n + 1) (Nat.zero_lt_succ _) (Nat.lt_succ_self _)
  have h₀ := hq.1 0 (by omega)
  have ha : 0 < q (n + 1) - q 0 := by linarith
  have hb : 0 < q (n + 1) + q 0 := by linarith
  nlinarith only [mul_pos ha hb]

/-- Dropping alternately the last and first nodes yields the exact next product.
The denominator only depends on the two endpoint coordinates. -/
theorem product_re_divided_step {q : ℕ → ℝ} {n : ℕ} (hq : Separated q (n + 2))
    {d : ℝ} (hd : |d| < 1 / 2) (γ : ℝ) :
    (resolventProduct q (n + 2) d γ).re =
      ((resolventProduct q (n + 1) d γ).re -
        (resolventProduct (fun i => q (i + 1)) (n + 1) d γ).re) /
        ((q (n + 1)) ^ 2 - (q 0) ^ 2) := by
  let P := resolventProduct q (n + 2) d γ
  let A : ℂ := (q (n + 1) : ℂ) ^ 2 - spectralPoint d γ
  let B : ℂ := (q 0 : ℂ) ^ 2 - spectralPoint d γ
  have hA : A ≠ 0 := node_nonzero (hq.1 (n + 1) (Nat.lt_succ_self _)) hd γ
  have hB : B ≠ 0 := node_nonzero (hq.1 0 (by omega)) hd γ
  have hlast : P = resolventProduct q (n + 1) d γ * A⁻¹ := by
    simp only [P, A, resolventProduct, Finset.prod_range_succ]
  have hfirst : P = resolventProduct (fun i => q (i + 1)) (n + 1) d γ * B⁻¹ := by
    simp only [P, B, resolventProduct, Finset.prod_range_succ']
  have hleft : P * A = resolventProduct q (n + 1) d γ := by
    rw [hlast, mul_assoc, inv_mul_cancel₀ hA, mul_one]
  have hright : P * B = resolventProduct (fun i => q (i + 1)) (n + 1) d γ := by
    rw [hfirst, mul_assoc, inv_mul_cancel₀ hB, mul_one]
  have he : P * ((((q (n + 1)) ^ 2 - (q 0) ^ 2 : ℝ)) : ℂ) =
      resolventProduct q (n + 1) d γ -
      resolventProduct (fun i => q (i + 1)) (n + 1) d γ := by
    rw [← hleft, ← hright]
    dsimp [A, B]
    push_cast
    ring
  have hre := congrArg Complex.re he
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.sub_re] at hre
  exact (eq_div_iff (square_gap_pos hq).ne').2 hre

/-- Exact all-order sum identity. Every summability hypothesis concerns a
single node of the chosen finite grid. The weights can have either sign. -/
theorem dividedDifference_hasSum {ι : Type*} (w d γ : ι → ℝ)
    (hd : ∀ r, |d r| < 1 / 2) (n : ℕ) {q f : ℕ → ℝ} (hq : Separated q (n + 1))
    (hf : ∀ i < n + 1, HasSum
      (fun r => w r * (((q i : ℂ) ^ 2 - spectralPoint (d r) (γ r))⁻¹).re) (f i)) :
    HasSum (fun r => w r * (resolventProduct q (n + 1) (d r) (γ r)).re)
      (dividedDifference n q f) := by
  induction n generalizing q f with
  | zero =>
    simpa [resolventProduct, dividedDifference] using hf 0 (by omega)
  | succ n ih =>
    have hleft := ih (q := q) (f := f) (hq.of_le (Nat.le_succ _))
      (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hright := ih (q := fun i => q (i + 1)) (f := fun i => f (i + 1)) hq.tail
      (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))
    let Δ := (q (n + 1)) ^ 2 - (q 0) ^ 2
    have hh : HasSum (fun r =>
        (w r * (resolventProduct q (n + 1) (d r) (γ r)).re -
          w r * (resolventProduct (fun i => q (i + 1)) (n + 1) (d r) (γ r)).re) / Δ)
        ((dividedDifference n q f -
          dividedDifference n (fun i => q (i + 1)) (fun i => f (i + 1))) / Δ) := by
      simpa only [div_eq_mul_inv] using (hleft.sub hright).mul_right Δ⁻¹
    convert hh using 1
    · funext r
      rw [product_re_divided_step hq (hd r) (γ r)]
      dsimp [Δ]
      ring
    · simp only [dividedDifference, Δ]

/--
info: 'RiemannResearch.Analysis.InterlacedXiKernels.dividedDifference_hasSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dividedDifference_hasSum

end RiemannResearch.Analysis.InterlacedXiKernels
