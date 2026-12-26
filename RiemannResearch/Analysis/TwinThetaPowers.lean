/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinThetaBeforeAverage
import RiemannResearch.Analysis.TwinThetaGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Even powers of the signed common-source theta filter

Source: user - provided argument extending `TwinThetaBeforeAverage`. The harmonic
expansion uses the binomial theorem and Euler's formula. The diagonal and
all unequal labels use the original mixed source. See the companion note
for the endpoint distribution and the open sign question.
-/

noncomputable section
open Finset
namespace RiemannResearch.Analysis.TwinThetaPowers
open TwinThetaGram TwinThetaBeforeAverage

variable (d : ℕ) [Fact d.Prime] {B : ℕ}

def kernel (k : ℕ) (t c η : ℝ) (i j : ℕ) : ℝ :=
  (wave t i j - c) ^ (2 * k) - η ^ (2 * k)

theorem signed {k : ℕ} {t c η : ℝ} {i j : ℕ} (h : |wave t i j - c| ≤ η) :
    -(η ^ (2*k)) ≤ kernel k t c η i j ∧ kernel k t c η i j ≤ 0 := by
  have hn (x : ℝ) : 0 ≤ x ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) _
  have hu := pow_le_pow_left₀ (abs_nonneg _) h (2 * k)
  rw [pow_mul, sq_abs, ← pow_mul] at hu
  unfold kernel
  exact ⟨by linarith [hn (wave t i j - c)], sub_nonpos.mpr hu⟩

theorem bounds (τ : (ZMod B)ˣ) (s : Finset ℕ) (k : ℕ) (t c η : ℝ)
    (h : ∀ z ∈ others d τ s, |wave t z.1 z.2 - c| ≤ η) :
    cross s leftRow (rightRow d) * ((1 - c) ^ (2 * k) - η ^ (2 * k)) -
        (others d τ s).card * η ^ (2 * k) ≤ mixed d τ s (kernel k t c η) ∧
    mixed d τ s (kernel k t c η) ≤
        cross s leftRow (rightRow d) * ((1 - c) ^ (2 * k) - η ^ (2 * k)) := by
  apply enclosure
  · intro i
    simp [kernel, wave, angle]
  · exact fun z hz => signed (h z hz)

theorem detect {X H : ℕ} (τ : (ZMod B)ˣ)
    (hB : X < 2 * B) (hH : X ≤ B + H) (k : ℕ) (t c η : ℝ)
    (h : ∀ z ∈ others d τ (Ioc X (2 * X)), |wave t z.1 z.2 - c| ≤ η)
    (hcost : (2 * (H : ℝ) + 1) * η ^ (2 * k) < (1 - c) ^ (2 * k)) :
    0 < mixed d τ (Ioc X (2 * X)) (kernel k t c η) ↔ 0 < gap d (Ioc X (2 * X)) := by
  have hn : 0 ≤ η ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg η) _
  apply positive_iff d τ _ _ (D := (1 - c) ^ (2 * k) - η ^ (2 * k)) hn
  · intro i
    simp [kernel, wave, angle]
  · exact fun z hz => signed (h z hz)
  · have hc : ((others d τ (Ioc X (2 * X))).card : ℝ) ≤ 2 * H := by
      exact_mod_cast other_card d τ hB hH
    linarith [mul_le_mul_of_nonneg_right hc hn]

def centre (t : ℝ) := Real.cos (t * Real.log 2)

theorem corner_iff_power {X H : ℕ} (hX : 0 < X) (τ : (ZMod B)ˣ)
    (hB : X < 2 * B) (hH : X ≤ B + H) (k : ℕ) (t : ℝ)
    (hcost : (2 * (H : ℝ) + 1) * radius X H t ^ (2 * k) < (1 - centre t) ^ (2 * k)) :
    0 < mixed d τ (Ioc X (2 * X)) (kernel k t (centre t) (radius X H t)) ↔
    0 < gap d (Ioc X (2 * X)) :=
  detect d τ hB hH k t _ _ (fun _ hz => wave_close d hX τ hB hH t hz) hcost

/-- Exact, uncollected cosine coefficients. The signed harmonic is j − (r−j). -/
theorem cos_power (x : ℝ) (r : ℕ) :
    (Real.cos x) ^ r = ∑ j ∈ range (r + 1), ((r.choose j : ℝ) / 2 ^ r) *
      Real.cos (((j : ℝ) - ((r - j : ℕ) : ℝ)) * x) := by
  have h : ((Real.cos x : ℂ)) ^ r =
      ∑ j ∈ range (r + 1), ((r.choose j : ℂ) / 2 ^ r) *
        Complex.exp (((j : ℂ) - ((r - j : ℕ) : ℂ)) * x * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.cos, div_pow, add_pow, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    ring_nf
  rw [← Complex.ofReal_pow] at h
  apply_fun Complex.re at h
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  have h' : ((r.choose j : ℂ) / 2 ^ r) = ↑((r.choose j : ℝ) / 2 ^ r) := by push_cast <;> rfl
  rw [h', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [show ((j : ℂ) - ((r - j : ℕ) : ℂ)) * x =
    ↑(((j : ℝ) - ((r - j : ℕ) : ℝ)) * x) by push_cast <;> rfl]
  exact Complex.exp_ofReal_mul_I_re _

theorem power_moment (τ : (ZMod B)ˣ) (s : Finset ℕ) (t : ℝ) (r : ℕ) :
    (∑ z ∈ fibre d τ s, wave t z.1 z.2 ^ r) =
      ∑ j ∈ range (r + 1), ((r.choose j : ℝ) / 2 ^ r) *
        moment d τ s (((j : ℝ) - ((r - j : ℕ) : ℝ)) * t) := by
  simp only [wave, cos_power, moment, mixed, mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

/-- Any order. Taking absolute values of the signed harmonic index collects
the terms into 2k + 1 available moments, including the zeroth one. -/
theorem all_moments (τ : (ZMod B)ˣ) (s : Finset ℕ) (k : ℕ) (t c η : ℝ) :
    mixed d τ s (kernel k t c η) =
      (∑ r ∈ range (2 * k + 1), ((2 * k).choose r : ℝ) * (-c) ^ (2 * k - r) *
        ∑ j ∈ range (r + 1), ((r.choose j : ℝ) / 2 ^ r) *
          moment d τ s (((j : ℝ) - ((r - j : ℕ) : ℝ)) * t)) -
        η ^ (2 * k) * moment d τ s 0 := by
  simp_rw [← power_moment d τ s t]
  unfold mixed kernel
  rw [sum_sub_distrib]
  congr 1
  · simp only [mul_sum]
    symm
    rw [sum_comm]
    symm
    refine sum_congr rfl fun z _ => ?_
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun r _ => ?_
    ring
  · simp [moment, mixed, wave, mul_comm]

#print axioms all_moments

theorem five_moments (τ : (ZMod B)ˣ) (s : Finset ℕ) (t c η : ℝ) :
    mixed d τ s (kernel 2 t c η) =
      (3 / 8 + 3 * c ^ 2 + c ^ 4 - η ^ 4) * moment d τ s 0 -
      (3 * c + 4 * c ^ 3) * moment d τ s t +
      (1 / 2 + 3 * c ^ 2) * moment d τ s (2 * t) -
      c * moment d τ s (3 * t) + (1 / 8) * moment d τ s (4 * t) := by
  unfold moment mixed
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [kernel, wave, zero_mul, Real.cos_zero, mul_assoc]
  simp only [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, Real.cos_two_mul, Real.cos_three_mul]
  ring

#print axioms five_moments

/-- Sharp endpoint bound with the non-strict convention X ≤ B+H. -/
theorem short_log {X H i j : ℕ} (hH : X ≤ B + H) (hi : X < i) (hj : j ≤ 2 * X)
    (hij : j = i + B) :
    |angle i j - Real.log 2| ≤ ((H : ℝ) + 1) / (X + 1) := by
  have hi' : (X : ℝ) < i := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 2 * X := by exact_mod_cast hj
  have hx : (X : ℝ) ≤ B + (H : ℝ) := by exact_mod_cast hH
  have he : (j : ℝ) = i + (B : ℝ) := by exact_mod_cast hij
  have h₂ : 0 < (j : ℝ) + 2 := by positivity
  have h₃ : (j : ℝ) + 2 ≤ 2 * (i + 2 : ℝ) := by linarith
  have hlog : -(angle i j - Real.log 2) =
      Real.log (2 * ((i : ℝ) + 2) / ((j : ℝ) + 2)) := by
    unfold angle
    push_cast
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    ring
  rw [← abs_neg, hlog, abs_of_nonneg (Real.log_nonneg ((one_le_div h₂).mpr h₃))]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one h₂.ne', div_le_div_iff₀ h₂ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hx h₂.le,
    mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α := ℝ) B),
    congrArg (fun y : ℝ => y * ((X : ℝ) + 1)) he]

/-- A stationary cosine at log 2 reduces the radius to second order. -/
def flatRadius (X H : ℕ) (t : ℝ) := (|t| * (((H : ℝ) + 1) / (X + 1))) ^ 2 / 2

theorem flat_close {X H : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B) (hH : X ≤ B + H)
    {t : ℝ} (ht : t * Real.log 2 = Real.pi) {z : ℕ × ℕ}
    (hz : z ∈ others d τ (Ioc X (2 * X))) :
    |wave t z.1 z.2 - (-1)| ≤ flatRadius X H t := by
  have key (i j : ℕ) (hi : X < i) (hj : j ≤ 2 * X) (he : j = i + B) :
      |wave t i j - (-1)| ≤ flatRadius X H t := by
    let y := t * (angle i j - Real.log 2)
    have hy : |y| ≤ |t| * (((H : ℝ) + 1) / (X + 1)) := by
      rw [show y = t * (angle i j - Real.log 2) from rfl, abs_mul]
      exact mul_le_mul_of_nonneg_left (short_log hH hi hj he) (abs_nonneg _)
    have hp : Real.cos y = -wave t i j := by
      simp only [y, mul_sub, ht, Real.cos_sub, Real.cos_pi, Real.sin_pi, wave]
      ring
    rw [show wave t i j - (-1) = 1 - Real.cos y by linarith,
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one y))]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hs
    unfold flatRadius
    have hw := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := y / 2)) 2
    rw [sq_abs, sq_abs] at hw
    have hc : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
      have hh := Real.cos_two_mul (y / 2)
      rw [show 2 * (y / 2) = y by ring] at hh
      linarith [Real.sin_sq_add_cos_sq (y / 2)]
    linarith
  obtain ⟨hi,hj,h|h⟩ := other_step d τ hB hz
  · exact key _ _ hi.1 hj.2 h
  · have heq : wave t z.1 z.2 = wave t z.2 z.1 := by
      unfold wave angle
      rw [← neg_sub ((Real.log (z.1 + 2 : ℕ))) (Real.log (z.2 + 2 : ℕ)), mul_neg, Real.cos_neg]
    rw [heq]
    exact key _ _ hj.1 hi.2 h

theorem flat_iff {X H : ℕ} (τ : (ZMod B)ˣ) (hB : X < 2 * B) (hH : X ≤ B + H)
    (k : ℕ) {t : ℝ} (ht : t * Real.log 2 = Real.pi)
    (hc : (2 * (H : ℝ) + 1) * flatRadius X H t ^ (2 * k) < 2 ^ (2 * k)) :
    0 < mixed d τ (Ioc X (2 * X)) (kernel k t (-1) (flatRadius X H t)) ↔
    0 < gap d (Ioc X (2 * X)) := by
  apply detect d τ hB hH k t _ _ (fun _ hz => flat_close d τ hB hH ht hz)
  rwa [show (1 : ℝ) - (-1) = 2 by norm_num]

#print axioms flat_iff

/-- A positive value already detects a restricted hit without a size test. -/
theorem hit_of_positive (τ : (ZMod B)ˣ) (s : Finset ℕ) (k : ℕ) (t c η : ℝ)
    (h : ∀ z ∈ others d τ s, |wave t z.1 z.2 - c| ≤ η)
    (hp : 0 < mixed d τ s (kernel k t c η)) : ∃ i ∈ s, hit d i := by
  classical
  have hu := (bounds d τ s k t c η h).2
  rw [mixed_count] at hu
  by_contra hn
  have hz : (s.filter (hit d)).card = 0 := by
    by_contra hne
    exact hn (Finset.filter_nonempty_iff.mp (Finset.card_pos.mp (Nat.pos_of_ne_zero hne)))
  rw [hz, Nat.cast_zero, zero_mul] at hu
  exact hp.not_ge hu

/-- A power-scale sufficient condition, uniform in the order. -/
theorem cost_of_scale {X H : ℕ} (hX : 0 < X) (hH : 1 ≤ H) (n : ℕ) (t a : ℝ)
    (hs : 3 * (5 * |t|) ^ n * (H : ℝ) ^ (n + 1) < a ^ n * (X : ℝ) ^ n) :
    (2 * (H : ℝ) + 1) * radius X H t ^ n < a ^ n := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hr : radius X H t ≤ (5 * |t| * H) / X := by
    unfold radius
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx.le
    linarith [mul_le_mul_of_nonneg_left (show 3 * (H : ℝ) + 2 ≤ 5 * H by linarith)
      (abs_nonneg t)]
  have hn : 0 ≤ radius X H t := by unfold radius; positivity
  apply lt_of_le_of_lt (mul_le_mul (show 2 * (H : ℝ) + 1 ≤ 3 * H by linarith)
    (pow_le_pow_left₀ hn hr n) (pow_nonneg hn n) (by positivity))
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_pow]
  rw [pow_succ] at hs
  linarith

#print axioms hit_of_positive
#print axioms cost_of_scale

/-- Exact triangle moment in the endpoint scaling. The inner integral
runs first over the displacement of the lower endpoint. -/
theorem triangle_moment (n : ℕ) :
    (∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..(1 - v), (u + v / 2) ^ n) =
      2 * (1 - (1 / 2 : ℝ) ^ (n + 1)) / (((n : ℝ) + 1) * (n + 2)) := by
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  have inner (v : ℝ) :
      (∫ u in (0 : ℝ)..(1 - v), (u + v / 2) ^ n) =
        ((1 - v / 2) ^ (n + 1) - (v / 2) ^ (n + 1)) / ((n : ℝ) + 1) := by
    let F (u : ℝ) := (u + v / 2) ^ (n + 1) / ((n : ℝ) + 1)
    have der (u : ℝ) : HasDerivAt F ((u + v / 2) ^ n) u := by
      have p := ((((hasDerivAt_id' u).add_const (v / 2)).pow (n + 1)).div_const ((n : ℝ) + 1))
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_one] at p
      convert p using 1 <;> first | rfl | (field_simp <;> ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => der x)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    unfold F
    rw [zero_add, show 1 - v + v / 2 = 1 - v / 2 by ring, sub_div]
  simp_rw [inner]
  let G (v : ℝ) := ((1 - v / 2) ^ (n + 2) + (v / 2) ^ (n + 2)) *
      (-2 / (((n : ℝ) + 1) * (n + 2)))
  have outer (v : ℝ) : HasDerivAt G
      (((1 - v / 2) ^ (n + 1) - (v / 2) ^ (n + 1)) / ((n : ℝ) + 1)) v := by
    have dh := (hasDerivAt_id' v).div_const 2
    have p := ((((dh.const_sub 1).pow (n + 2)).add (dh.pow (n + 2))).mul_const
      (-2 / (((n : ℝ) + 1) * (n + 2))))
    simp only [Nat.cast_add, Nat.cast_ofNat, show n + 2 - 1 = n + 1 by omega] at p
    convert p using 1 <;> first | rfl | (field_simp <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun x _ => outer x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold G
  rw [zero_div, sub_zero, one_pow, zero_pow (by omega : n + 2 ≠ 0),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, pow_succ _ (n + 1)]
  ring

#print axioms triangle_moment

/-- Conditional reduction. Both the order and the frequency can vary. -/
theorem twins_of_powers
    (h : ∀ N : ℕ, ∃ X ≥ N, ∃ H B k : ℕ, ∃ τ : (ZMod B)ˣ, ∃ t : ℝ,
      0 < X ∧ X < 2 * B ∧ X ≤ B + H ∧
      (2 * (H : ℝ) + 1) * radius X H t ^ (2 * k) < (1 - centre t) ^ (2 * k) ∧
      0 < mixed d τ (Ioc X (2 * X)) (kernel k t (centre t) (radius X H t))) :
    ∀ N : ℕ, ∃ p > N, p.Prime ∧ (p + 2).Prime := by
  apply twins_of_gap d
  intro N
  obtain ⟨X,hXN,H,B,k,τ,t,hX,hB,hH,hcost,hpos⟩ := h N
  exact ⟨X,hXN,(corner_iff_power d hX τ hB hH k t hcost).mp hpos⟩

#print axioms bounds
#print axioms corner_iff_power
#print axioms twins_of_powers

end RiemannResearch.Analysis.TwinThetaPowers
