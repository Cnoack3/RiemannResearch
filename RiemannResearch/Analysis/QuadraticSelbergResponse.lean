/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.QuadraticSelbergEmpirical
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Convergence of the empirical Fourier responses

For a bounded real signal, convergence of all empirical moments gives convergence
of the empirical Fourier response at every fixed logarithmic frequency. The
factorial majorant is summable for each frequency separately.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.QuadraticSelbergWindow

private def responseMoment (b : ℕ → ℝ) (k M : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), b j ^ k) / ((M + 1 : ℕ) : ℝ)

private theorem responseMoment_bound (b : ℕ → ℝ) {B : ℝ} (hb : ∀ j, |b j| ≤ B)
    (k M : ℕ) : ‖(responseMoment b k M : ℂ)‖ ≤ B ^ k := by
  rw [Complex.norm_real, Real.norm_eq_abs, responseMoment, abs_div,
    abs_of_pos (by positivity : 0 < ((M + 1 : ℕ) : ℝ)), div_le_iff₀ (by positivity)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _j ∈ Finset.range (M + 1), B ^ k)
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb j) _
  · simp [mul_comm]

private theorem response_expansion (b : ℕ → ℝ) (p M : ℕ) :
    primeResponse b p M = ∑' k : ℕ,
      (((Real.log (p : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)) *
        (responseMoment b (k + 1) M : ℂ) := by
  let w := (Real.log (p : ℝ) : ℂ) * Complex.I
  have hs (j : ℕ) : HasSum
      (fun k : ℕ => (w ^ k / (k.factorial : ℂ)) * (b j : ℂ) ^ (k + 1))
      ((b j : ℂ) * Complex.exp (Real.log (p : ℝ) * (b j : ℂ) * Complex.I)) := by
    have he : HasSum (fun k : ℕ => (w * (b j : ℂ)) ^ k / (k.factorial : ℂ))
        (Complex.exp (w * (b j : ℂ))) := by
      simpa only [Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (w * (b j : ℂ))
    rw [show (Real.log (p : ℝ) : ℂ) * (b j : ℂ) * Complex.I = w * (b j : ℂ) by
      unfold w; ring]
    have heq : (fun k : ℕ => (w ^ k / (k.factorial : ℂ)) * (b j : ℂ) ^ (k + 1)) =
        (fun k : ℕ => (b j : ℂ) * ((w * (b j : ℂ)) ^ k / (k.factorial : ℂ))) := by
      funext k
      rw [mul_pow, pow_succ]
      ring
    rw [heq]
    exact he.mul_left (b j : ℂ)
  have hf (S : Finset ℕ) : HasSum
      (fun k : ℕ => ∑ j ∈ S, (w ^ k / (k.factorial : ℂ)) * (b j : ℂ) ^ (k + 1))
      (∑ j ∈ S, (b j : ℂ) * Complex.exp (Real.log (p : ℝ) * (b j : ℂ) * Complex.I)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hs j).add ih
  rw [primeResponse, ← (hf (Finset.range (M + 1))).tsum_eq, ← tsum_div_const]
  apply tsum_congr
  intro k
  simp only [responseMoment, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_natCast, ← mul_div_assoc, Finset.mul_sum, w]

/-- Each fixed frequency has a full limit once all moments of the bounded
sequence have limits. Primality of the frequency index is unnecessary. -/
theorem primeResponse_limit (b : ℕ → ℝ) {B : ℝ} (hb : ∀ j, |b j| ≤ B)
    (h : ∀ k : ℕ, ∃ c : ℝ, Tendsto (fun M : ℕ =>
      (∑ j ∈ Finset.range (M + 1), b j ^ k) / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 c))
    (p : ℕ) : ∃ z : ℂ, Tendsto (primeResponse b p) atTop (𝓝 z) := by
  choose c hc using h
  let w := (Real.log (p : ℝ) : ℂ) * Complex.I
  let a (k : ℕ) := w ^ k / (k.factorial : ℂ)
  let d (k : ℕ) := ((‖w‖ * B) ^ k / (k.factorial : ℝ)) * B
  have hd : Summable d :=
    (NormedSpace.expSeries_div_hasSum_exp (‖w‖ * B)).summable.mul_right B
  have hlim (k : ℕ) : Tendsto (fun M => a k * (responseMoment b (k+1) M : ℂ))
      atTop (𝓝 (a k * (c (k+1) : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto _).comp (hc (k+1))).const_mul (a k)
  have hdom : ∀ᶠ M : ℕ in atTop, ∀ k : ℕ,
      ‖a k * (responseMoment b (k+1) M : ℂ)‖ ≤ d k := by
    refine Eventually.of_forall fun M k => ?_
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (responseMoment_bound b hb (k+1) M)
      (norm_nonneg (a k))).trans
    unfold a d
    rw [norm_div, norm_pow, Complex.norm_natCast, mul_pow, pow_succ]
    exact le_of_eq (by ring)
  exact ⟨_, (tendsto_tsum_of_dominated_convergence hd hlim hdom).congr'
    (Eventually.of_forall fun M => (response_expansion b p M).symm)⟩

/-- info: 'RiemannResearch.Analysis.QuadraticSelbergWindow.primeResponse_limit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeResponse_limit

end RiemannResearch.Analysis.QuadraticSelbergWindow
