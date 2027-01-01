import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Inv

import RiemannResearch.Analysis.MellinWeights

/-!
# Variation of the companion phase in a lag-two prime sum

Taking the prime at the right endpoint leaves the ratio (x-2)/x to the
imaginary power iu. Its variation on [X+2, 2X+2] is at most |u|/X.
-/

noncomputable section
open scoped BigOperators Interval
open Complex MeasureTheory
open RiemannResearch.Analysis.MellinWeights

namespace RiemannResearch.Analysis.MellinCompanion

def ratio (x : ℝ) := 1 - 2 / x

def residual (u x : ℝ) : ℂ := (ratio x : ℂ) ^ ((u : ℂ) * I)

theorem ratio_pos {x : ℝ} (hx : 2 < x) : 0 < ratio x := by
  have hx0 : 0 < x := by linarith
  exact sub_pos.mpr ((div_lt_one hx0).mpr hx)

theorem residual_norm (u : ℝ) {x : ℝ} (hx : 2 < x) : ‖residual u x‖ = 1 := by
  rw [residual, Complex.norm_cpow_eq_rpow_re_of_pos (ratio_pos hx)]
  simp

theorem ratio_deriv {x : ℝ} (hx : 2 < x) : HasDerivAt ratio (2 / x^2) x := by
  have hx0 : x ≠ 0 := by linarith
  have h := ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id' x) hx0).const_sub 1
  simp only [zero_mul, mul_one, zero_sub, neg_div, neg_neg] at h
  exact h

theorem residual_deriv (u : ℝ) {x : ℝ} (hx : 2 < x) :
    HasDerivAt (residual u)
      ((2 / x^2) • ((u : ℂ) * I * (ratio x : ℂ) ^ ((u : ℂ) * I - 1))) x := by
  let s := (u : ℂ) * I
  have hd : HasDerivAt (fun z : ℂ => z ^ s)
      (s * (ratio x : ℂ) ^ (s - 1) * 1) (ratio x : ℂ) :=
    (hasDerivAt_id (ratio x : ℂ)).cpow_const
      (Complex.ofReal_mem_slitPlane.mpr (ratio_pos hx))
  rw [mul_one] at hd
  exact hd.comp_ofReal.scomp x (ratio_deriv hx)

theorem residual_norm_deriv (u : ℝ) {x : ℝ} (hx : 2 < x) :
    ‖deriv (residual u) x‖ = 2 * |u| / (x * (x - 2)) := by
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x - 2 := by linarith
  rw [(residual_deriv u hx).deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos (ratio_pos hx)]
  simp only [sub_re, mul_I_re, ofReal_im, neg_zero, one_re, zero_sub, Real.rpow_neg_one]
  rw [show ratio x = (x-2)/x by unfold ratio; field_simp]
  field_simp

theorem residual_deriv_continuous (u : ℝ) {a b : ℝ} (ha : 2 < a) :
    ContinuousOn (deriv (residual u)) (Set.Icc a b) := by
  let f (x : ℝ) : ℂ :=
    (2 / x^2) • ((u : ℂ) * I * (ratio x : ℂ) ^ ((u : ℂ) * I - 1))
  have hf : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    have hx2 := ha.trans_le hx.1
    have hx0 : x ≠ 0 := by linarith
    have h1 : ContinuousAt (fun x : ℝ => 2 / x^2) x :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx0)
    have h2 := (Complex.continuousAt_ofReal_cpow_const (ratio x) ((u : ℂ) * I - 1)
      (Or.inr (ratio_pos hx2).ne')).comp (ratio_deriv hx2).continuousAt
    exact (h1.smul (continuousAt_const.mul h2)).continuousWithinAt
  exact hf.congr fun x hx => (residual_deriv u (ha.trans_le hx.1)).deriv

/-- The rational derivative majorant integrates explicitly. -/
theorem integral_residual_deriv {X : ℝ} (hX : 0 < X) (u : ℝ) :
    (∫ x in Set.Ioc (X+2) (2*X+2), ‖deriv (residual u) x‖) ≤ |u| / X := by
  let g (x : ℝ) := 2 * |u| / (x-2)^2
  let G (x : ℝ) := -(2 * |u|) / (x-2)
  have hx : 2 < X + 2 := by linarith
  have hle : X + 2 ≤ 2 * X + 2 := by linarith
  have hg : ContinuousOn g (Set.Icc (X+2) (2*X+2)) := by
    intro x h
    have h0 : x - 2 ≠ 0 := by linarith [h.1]
    exact (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 h0)).continuousWithinAt
  have hderiv : ∀ x ∈ Set.uIcc (X+2) (2*X+2), HasDerivAt G (g x) x := by
    rw [Set.uIcc_of_le hle]
    intro x h
    have h0 : x - 2 ≠ 0 := by linarith [h.1]
    have hd := (hasDerivAt_const x (-(2 * |u|))).div ((hasDerivAt_id' x).sub_const 2) h0
    simp only [zero_mul, mul_one, zero_sub, neg_neg] at hd
    exact hd
  have hi := hg.integrableOn_Icc (μ := volume)
  have hbound : (∫ x in Set.Ioc (X+2) (2*X+2), g x) = |u| / X := by
    rw [← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hi)]
    dsimp [G]
    rw [add_sub_cancel_right, add_sub_cancel_right]
    field_simp <;> ring
  refine (setIntegral_mono_on
    ((residual_deriv_continuous u hx (b := 2*X+2)).norm.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
    (hi.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc ?_).trans_eq hbound
  intro x h
  have hx2 : 2 < x := hx.trans h.1
  rw [residual_norm_deriv u hx2]
  have hx0 : 0 < x - 2 := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- The exact endpoint cost plus at most |u|/X for the derivative term. -/
theorem residual_cost {X : ℕ} (hX : 0 < X) (u : ℝ) :
    variationCost (residual u) (X+2) (2*X+2) ≤ 2 + |u| / X := by
  have h : 0 < (X : ℝ) := by exact_mod_cast hX
  unfold variationCost
  push_cast
  rw [residual_norm u (by linarith : 2 < 2 * (X : ℝ) + 2),
    residual_norm u (by linarith : 2 < (X : ℝ) + 2), one_add_one_eq_two]
  exact add_le_add le_rfl (integral_residual_deriv h u)

/-- No factor proportional to the band width occurs in the multiplier cost. -/
theorem residual_cost_le_three {X : ℕ} (hX : 0 < X) {u : ℝ} (hu : |u| ≤ X) :
    variationCost (residual u) (X+2) (2*X+2) ≤ 3 := by
  have h := (div_le_one (by exact_mod_cast hX : 0 < (X : ℝ))).mpr hu
  exact (residual_cost hX u).trans (by linarith)

#print axioms residual_cost_le_three

/-- Multiplying the residual into the original phase gives the companion. -/
theorem residual_mul (u : ℝ) {x : ℝ} (hx : 2 < x) :
    residual u x * (x : ℂ) ^ ((u : ℂ) * I) = ((x-2 : ℝ) : ℂ) ^ ((u : ℂ) * I) := by
  have hx0 : x ≠ 0 := by linarith
  rw [residual, ← Complex.mul_cpow_ofReal_nonneg (ratio_pos hx).le (by linarith : 0 ≤ x),
    ← Complex.ofReal_mul, show ratio x * x = x - 2 by unfold ratio; field_simp]

open RiemannResearch.NumberTheory.GRHProgressions.Goldbach

set_option maxHeartbeats 800000 in
-- Transport both the discrete sum and the continuous reference integral.
/-- The logarithmically weighted prime at the right endpoint carries the phase
of the left endpoint with exactly the same logarithmic exponent. -/
theorem rightPrimeBlock (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q a X : ℕ) (u : ℝ),
      0 < q → Nat.Coprime a q → 2 ≤ X → q ≤ X → |u| ≤ X →
      ‖(∑ k ∈ ((Finset.Ioc (X+2) (2*X+2)).filter (fun k => k % q = a % q)).filter Nat.Prime,
          (Real.log k : ℂ) * (((k : ℝ)-2 : ℝ) : ℂ) ^ ((u : ℂ) * I)) -
        (∫ t in ((X+2 : ℕ) : ℝ)..((2*X+2 : ℕ) : ℝ), phase q u (t-2))‖ ≤
        D * Real.sqrt (X : ℝ) * Real.log X ^ 2 := by
  obtain ⟨C, hC, h⟩ := weightedPrimeBlock hGRH
  refine ⟨3*C, by positivity, ?_⟩
  intro q a X u hq ha hX hqX hu
  let A := X + 2
  let B := 2 * X + 2
  have hA : 2 < (A : ℝ) := by exact_mod_cast (show 2 < A by dsimp [A]; omega)
  have hab : (A : ℝ) ≤ B := by exact_mod_cast (show A ≤ B by dsimp [A, B]; omega)
  have hg := h q a X A B u (residual u) hq ha hX hqX hu (by dsimp [A]; omega)
    (by dsimp [A, B]; omega) le_rfl
    (fun t ht => (residual_deriv u (hA.trans_le ht.1)).differentiableAt)
    (residual_deriv_continuous u hA).integrableOn_Icc
  have hsum :
      (∑ k ∈ ((Finset.Ioc A B).filter (fun k => k % q = a % q)).filter Nat.Prime,
        residual u k * ((Real.log k : ℂ) * (k : ℂ) ^ ((u : ℂ) * I))) =
      ∑ k ∈ ((Finset.Ioc A B).filter (fun k => k % q = a % q)).filter Nat.Prime,
        (Real.log k : ℂ) * (((k : ℝ)-2 : ℝ) : ℂ) ^ ((u : ℂ) * I) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).1
    have hk'' := hA.trans (by exact_mod_cast hk' : (A : ℝ) < k)
    rw [mul_left_comm, ← residual_mul u hk'', Complex.ofReal_natCast]
  have hint : (∫ t in (A : ℝ)..B, residual u t * phase q u t) =
      ∫ t in (A : ℝ)..B, phase q u (t-2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    dsimp only [phase]
    rw [← mul_div_assoc, residual_mul u (hA.trans_le ht.1)]
  rw [hsum, hint] at hg
  exact hg.trans ((mul_le_mul_of_nonneg_right
    (residual_cost_le_three (by omega : 0 < X) hu) (by positivity)).trans_eq (by ring))

#print axioms rightPrimeBlock

end RiemannResearch.Analysis.MellinCompanion
