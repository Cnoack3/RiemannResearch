/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.TwinRoughLiouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact signed Fourier recovery for the 9/35 test

The major and remaining arc contributions sum to the actual normalized bias.
The accompanying paper argument estimates the major contribution under GRH.
The inequality on the remaining arcs is open.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped Real

namespace RiemannResearch.Analysis.TwinRoughLiouville

/-- Real part of the product with a positive phase at shift two. -/
def wave (p m : ℕ) (t : ℝ) : ℝ :=
  Real.cos (((↑(p+2 : ℕ) - (m:ℝ)) * (2 * π)) * t)

theorem wave_integral (p m : ℕ) :
    (∫ t in (0:ℝ)..1, wave p m t) = if p+2 = m then (1:ℝ) else 0 := by
  unfold wave
  by_cases h : p+2 = m
  · simp [h]
  have hn : (↑(p+2 : ℕ) - (m:ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hsin : Real.sin ((↑(p+2 : ℕ) - (m:ℝ)) * (2 * π)) = 0 := by
    convert Real.sin_int_mul_pi (((p+2:ℕ) : ℤ) * 2 - (m:ℤ) * 2) using 2
    push_cast
    ring
  rw [intervalIntegral.integral_comp_mul_left Real.cos (mul_ne_zero hn
    (by positivity : (2:ℝ) * π ≠ 0)), integral_cos]
  simp only [mul_one, mul_zero, hsin]
  simp [h]

/-- The variable m starts at one, since the multiplicative test is on positive integers. -/
def spectrum (x : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ starts x, ∑ m ∈ Icc 1 (x+2), test x m * wave p m t

theorem spectrum_continuous (x : ℕ) : Continuous (spectrum x) := by
  unfold spectrum wave
  fun_prop

theorem spectrum_integral (x : ℕ) :
    (∫ t in (0:ℝ)..1, spectrum x t) = signedSum x := by
  unfold spectrum signedSum
  rw [intervalIntegral.integral_finsetSum (by
    intro p _
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop)]
  refine sum_congr rfl ?_
  intro p hp
  have hpx := mem_range.mp (mem_filter.mp hp).1
  have hm : p+2 ∈ Icc 1 (x+2) := mem_Icc.mpr (by omega)
  rw [intervalIntegral.integral_finsetSum (by
    intro m _
    apply Continuous.intervalIntegrable
    unfold wave
    fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, wave_integral]
  simp [mul_ite, hm, eq_comm (a := p+2)]

/-- Integrate a real weight against the signed spectrum. -/
def portion (C : ℝ) (x : ℕ) (w : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, w t * spectrum x t) / scale C x

theorem split_bias {w : ℝ → ℝ} (C : ℝ) (x : ℕ)
    (hi : IntervalIntegrable (fun t => w t * spectrum x t) volume 0 1) :
    bias C x = portion C x w + portion C x (fun t => 1 - w t) := by
  unfold portion bias
  simp only [sub_mul, one_mul]
  rw [intervalIntegral.integral_sub
    ((spectrum_continuous x).intervalIntegrable _ _) hi, spectrum_integral]
  ring

/-- A strict upper bound on the remaining signed integral transfers to
the strict liminf test. The major estimate includes room for a small error. -/
theorem bias_lt_of_arcs {C : ℝ} (w : ℕ → ℝ → ℝ)
    (hb : IsBoundedUnder (· ≥ ·) atTop (bias C))
    (hi : ∀ᶠ x in atTop, IntervalIntegrable (fun t => w x t * spectrum x t) volume 0 1)
    (hm : ∀ᶠ x in atTop, portion C x (w x) ≤ -(6125 / 100000))
    (hr : ∃ᶠ x in atTop, portion C x (fun t => 1 - w x t) ≤ 2162 / 10000) :
    liminf (bias C) atTop < 155 / 1000 := by
  have h : ∃ᶠ x in atTop, bias C x ≤ 15495 / 100000 := by
    apply (hr.and_eventually (hi.and hm)).mono
    rintro x ⟨h1,h2,h3⟩
    rw [split_bias C x h2]
    linarith only [h1, h3]
  exact (liminf_le_of_frequently_le h hb).trans_lt (by norm_num)

/-- A direct transfer to unbounded twins that needs no liminf boundedness
hypothesis. This formulation also admits a non-strict crossing. -/
theorem unbounded_of_arcs {C : ℝ} (hC : 0 < C) (hs : SieveBounds C)
    (w : ℕ → ℝ → ℝ)
    (hi : ∀ᶠ x in atTop, IntervalIntegrable (fun t => w x t * spectrum x t) volume 0 1)
    (hm : ∀ᶠ x in atTop, portion C x (w x) ≤ -(6125 / 100000))
    (hr : ∃ᶠ x in atTop, portion C x (fun t => 1 - w x t) ≤ 21625 / 100000) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+2).Prime := by
  apply unbounded_of_frequent hC hs
  apply (hr.and_eventually (hi.and hm)).mono
  rintro x ⟨h1,h2,h3⟩
  rw [split_bias C x h2]
  linarith only [h1, h3]

/-- Denominators of the adjacent Farey fractions lie in (R-q,R].
The two congruences contribute separately even when q = 2. -/
def cellWeight (R q a : ℕ) : ℝ :=
  ∑ d ∈ Ioc (R - q) R,
    ((if (a * d) % q = 1 then 1 / ((q : ℝ) * (q + (d : ℝ))) else 0) +
    (if (a * d + 1) % q = 0 then 1 / ((q : ℝ) * (q + (d : ℝ))) else 0))

def fareyOrder (x : ℕ) : ℕ := ⌊Real.sqrt x * (Real.log x) ^ 50⌋₊

/-- Weighted reduced fractions above the square root, with the shift in the wave. -/
def remainder (C : ℝ) (x : ℕ) : ℝ :=
  (∑ q ∈ Ioc (Nat.sqrt x) (fareyOrder x),
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      cellWeight (fareyOrder x) q a * spectrum x ((a : ℝ) / q)) / scale C x

/-- The analytic dissection, including the replacement by weighted samples,
is a separate paper input. -/
def Dissection (C M : ℝ) : Prop :=
  Tendsto (fun x => bias C x - remainder C x) atTop (nhds M)

/-- Both liminfs are taken in the conditionally complete real order. -/
theorem liminf_farey {C M : ℝ} (hd : Dissection C M)
    (hb : IsBoundedUnder (· ≥ ·) atTop (bias C))
    (hc : IsCoboundedUnder (· ≥ ·) atTop (bias C))
    (hr : IsBoundedUnder (· ≥ ·) atTop (remainder C))
    (hs : IsCoboundedUnder (· ≥ ·) atTop (remainder C)) :
    liminf (bias C) atTop = M + liminf (remainder C) atTop := by
  unfold Dissection at hd
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · let δ := (M + liminf (remainder C) atTop - liminf (bias C) atTop) / 4
    have hδ : 0 < δ := by unfold δ; linarith
    have h₁ := frequently_lt_of_liminf_lt hc
      (show liminf (bias C) atTop < liminf (bias C) atTop + δ by linarith)
    have h₂ := eventually_lt_of_lt_liminf
      (show liminf (remainder C) atTop - δ < liminf (remainder C) atTop by linarith) hr
    have h₃ := (tendsto_order.1 hd).1 (M - δ) (by linarith)
    obtain ⟨x, hx, hy, hz⟩ := (h₁.and_eventually (h₂.and h₃)).exists
    dsimp only [δ] at hx hy hz
    linarith
  · let δ := (liminf (bias C) atTop - (M + liminf (remainder C) atTop)) / 4
    have hδ : 0 < δ := by unfold δ; linarith
    have h₁ := frequently_lt_of_liminf_lt hs
      (show liminf (remainder C) atTop < liminf (remainder C) atTop + δ by linarith)
    have h₂ := eventually_lt_of_lt_liminf
      (show liminf (bias C) atTop - δ < liminf (bias C) atTop by linarith) hb
    have h₃ := (tendsto_order.1 hd).2 (M + δ) (by linarith)
    obtain ⟨x, hx, hy, hz⟩ := (h₁.and_eventually (h₂.and h₃)).exists
    dsimp only [δ] at hx hy hz
    linarith

/-- The cofinal inequality on the discrete remainder is the open estimate. -/
theorem unbounded_of_farey {C M : ℝ} (hC : 0 < C) (hs : SieveBounds C)
    (hd : Dissection C M) (hm : M < -(6125 / 100000))
    (hr : ∃ᶠ x in atTop, remainder C x ≤ 2162 / 10000) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+2).Prime := by
  unfold Dissection at hd
  apply unbounded_of_frequent hC hs
  apply (hr.and_eventually ((tendsto_order.1 hd).2 _ hm)).mono
  rintro x ⟨hx, hy⟩
  linarith only [hx, hy]

end RiemannResearch.Analysis.TwinRoughLiouville
