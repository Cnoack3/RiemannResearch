import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordered pair bounds for a Poisson moment

Finite part of Mixed Research ZS-02, paper-2668. The real part of the completed
logarithmic derivative motivates the nonnegative summands (cf. Soundararajan,
Moments of the Riemann zeta-function, §2, https://arxiv.org/abs/math/0612106).
This module makes no assertion about the size of the integral for actual zeros.
-/

namespace RiemannResearch.Analysis.PoissonMomentBandwidth

theorem poisson_row (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (n : ℝ) * a^n * b + a^(n+1) ≤ a * (a+b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ ((n : ℝ) * a^n * b + a^(n+1)) * (a+b) := by
        have h : 0 ≤ (n : ℝ) * a^n * b * b := by positivity
        simp only [Nat.cast_succ, pow_succ]
        linarith only [h]
      _ ≤ (a * (a+b)^n) * (a+b) := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      _ = a * (a+b)^(n+1) := by rw [pow_succ, mul_assoc]

/-- Retain the pure powers as well as all marked pairs of distinct labels.
An upper envelope can contain extra labels beyond the chosen finite set. -/
theorem poisson_pairs {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    (P : ℝ) (n : ℕ) (hp : ∀ i ∈ s, 0 ≤ p i) (hP : (∑ i ∈ s, p i) ≤ P) :
    (n : ℝ) * (∑ i ∈ s, ∑ j ∈ s.erase i, p i ^ n * p j) +
      (∑ i ∈ s, p i ^ (n+1)) ≤ P^(n+1) := by
  have h0 : 0 ≤ P := (Finset.sum_nonneg hp).trans hP
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ s, p i * P^n := by
      refine Finset.sum_le_sum fun i hi => ?_
      have ha := hp i hi
      have hb : 0 ≤ ∑ j ∈ s.erase i, p j :=
        Finset.sum_nonneg fun j hj => hp j (Finset.mem_of_mem_erase hj)
      have hl := poisson_row (p i) _ ha hb n
      rw [Finset.add_sum_erase s p hi] at hl
      rw [← Finset.mul_sum, ← mul_assoc]
      exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg hp) hP n) ha)
    _ ≤ P * P^n := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hP (pow_nonneg h0 n)
    _ = P^(n+1) := by rw [pow_succ, mul_comm]

/-- The loss from summing over label pairs, with denominators cleared. -/
theorem poisson_leakage (k M A Q w D E : ℝ) (hk : 4 ≤ k) (hq : 0 ≤ Q)
    (hm : A ≤ 2*M) (hp : (k-1)*Q ≤ 9*A) (hs : w*(E-D) ≤ 12*(k+1)*Q) :
    w*(E-D) ≤ 360*M := by
  have ht : 0 ≤ (k-4)*Q := mul_nonneg (sub_nonneg.mpr hk) hq
  linarith only [ht, hm, hp, hs]

/-- Here w is the square of the product of bandwidth and Poisson scale. -/
theorem poisson_band (M N D E w : ℝ) (hm : 0 < M) (hd : D < N+1)
    (hw : 400*M ≤ w) (he : w*(E-D) ≤ 360*M) : E < N+2 := by
  by_contra! h
  have hz : 0 ≤ w*(E-D-1) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Both tilts share the same budget, independently of their diagonal sizes. -/
theorem poisson_common_band (k M A Q w N : ℝ) (hk : 4 ≤ k) (hm : 0 < M)
    (hq : 0 ≤ Q) (ha : A ≤ 2*M) (hp : (k-1)*Q ≤ 9*A) (hw : 400*M ≤ w)
    (D E : Bool → ℝ) (hd : ∀ i, D i < N+1)
    (hs : ∀ i, w*(E i-D i) ≤ 12*(k+1)*Q) : max (E true) (E false) < N+2 := by
  have hb (i) := poisson_band M N (D i) (E i) w hm (hd i) hw
    (poisson_leakage k M A Q w (D i) (E i) hk hq ha hp (hs i))
  exact max_lt (hb true) (hb false)

end RiemannResearch.Analysis.PoissonMomentBandwidth
