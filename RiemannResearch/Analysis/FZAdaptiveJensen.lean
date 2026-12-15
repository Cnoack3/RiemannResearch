import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Aggregating the exceptional Jensen centers

A failed center test gives exponentially few occurrences at large ranks.
The new circle can have exponentially growing mean square. The logarithm
permits exactly the opposite reweighting before summation. See Section 5
of RH/FZPhaseSelberg.md. These finite inequalities require no separation.
-/

noncomputable section
open scoped BigOperators
namespace RiemannResearch.Analysis.FZInterval

theorem jensen_log_discount {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ t + Real.exp (-t) * x := by
  have hp : 0 < 1 + x := by positivity
  have h := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-t)) hp)
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at h
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  linarith

/-- A single rank, including the empty group. Here n is a rescaled
zero count, Q is the outer mean square and B contains the horizontal decay. -/
theorem adaptiveJensen_group {ι : Type*} (S : Finset ι) (n Q : ι → ℝ)
    {B a C r : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hm : (S.card : ℝ) ≤ B * Real.exp (-a*r))
    (he : ∑ j ∈ S, Q j ≤ B * Real.exp (C*r))
    (hj : ∀ j ∈ S, 0 ≤ Q j ∧ n j ≤ 1 + Real.log (1 + Q j)) :
    ∑ j ∈ S, n j ≤ B * ((2 + (a+C)*r) * Real.exp (-a*r)) := by
  let t := (a+C)*r
  have ht : 0 ≤ t := by unfold t; positivity
  have h : ∑ j ∈ S, n j ≤ ∑ j ∈ S, ((1+t) + Real.exp (-t) * Q j) := by
    refine Finset.sum_le_sum fun j h => ?_
    obtain ⟨hq, hn⟩ := hj j h
    linarith only [hn, jensen_log_discount ht hq]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1+t))
    (mul_le_mul_of_nonneg_left he (Real.exp_nonneg _))).trans_eq ?_)
  rw [mul_left_comm (Real.exp (-t)) B, ← Real.exp_add, show -t+C*r = -a*r by unfold t; ring]
  unfold t
  ring

/-- Exact finite geometric sum with the terminal remainder. -/
theorem adaptiveJensen_series {q : ℝ} (hq : q < 1) (D : ℝ) (N : ℕ) :
    (∑ r ∈ Finset.range N, (2 + D*(r:ℝ))*q^r) +
      ((2 + D*(N:ℝ))/(1-q) + D*q/(1-q)^2)*q^N =
    2/(1-q) + D*q/(1-q)^2 := by
  have hd := (sub_pos.mpr hq).ne'
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ, add_assoc]
    refine Eq.trans (congrArg (fun u : ℝ => (∑ r ∈ Finset.range N, (2+D*(r:ℝ))*q^r) + u)
      ?_) ih
    field_simp
    <;> ring

/-- Sum the exceptional groups without a rank cutoff loss. Rank zero can
be set to the empty set when the unshifted centers are treated separately. -/
theorem adaptiveJensen_total {ι : Type*} (S : ℕ → Finset ι) (n : ι → ℝ) (Q : ℕ → ι → ℝ)
    {B a C : ℝ} (hB : 0 ≤ B) (ha : 0 < a) (hC : 0 ≤ C) (N : ℕ)
    (hm : ∀ r < N, ((S r).card : ℝ) ≤ B * Real.exp (-a*r))
    (he : ∀ r < N, ∑ j ∈ S r, Q r j ≤ B * Real.exp (C*r))
    (hj : ∀ r < N, ∀ j ∈ S r, 0 ≤ Q r j ∧ n j ≤ 1 + Real.log (1 + Q r j)) :
    ∑ r ∈ Finset.range N, ∑ j ∈ S r, n j ≤
      B * (2/(1-Real.exp (-a)) + (a+C)*Real.exp (-a)/(1-Real.exp (-a))^2) := by
  have hq := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hd := sub_pos.mpr hq
  have h : (∑ r ∈ Finset.range N, ∑ j ∈ S r, n j) ≤
      ∑ r ∈ Finset.range N, B * ((2 + (a+C)*(r:ℝ)) * Real.exp (-a)^r) := by
    apply Finset.sum_le_sum
    intro r hr
    have hr' := Finset.mem_range.mp hr
    rw [← Real.exp_nat_mul, mul_comm (r:ℝ) (-a)]
    exact adaptiveJensen_group _ _ _ ha.le hC (Nat.cast_nonneg r)
      (hm r hr') (he r hr') (hj r hr')
  rw [← Finset.mul_sum] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [← adaptiveJensen_series hq (a+C) N]
  exact le_add_of_nonneg_right (by positivity)

#print axioms adaptiveJensen_total

end RiemannResearch.Analysis.FZInterval
