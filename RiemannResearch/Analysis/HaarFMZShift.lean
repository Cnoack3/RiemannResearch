/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Tilting a positive shift to cancel a complex exponential

Source: user-provided Haar–FMZ prime energy note, section 2, for the
dyadic weights motivating the application. The argument here applies to
any finite family of modes with positive imaginary parts. The analytic
application to a smoothed prime sum is given in HaarFMZShift.md.
-/
noncomputable section
namespace RiemannResearch.Analysis.HaarFMZShift
open Real Set

def shift (z : ℂ) : ℝ := π / z.im

theorem shift_pos {z : ℂ} (hz : 0 < z.im) : 0 < shift z :=
  div_pos Real.pi_pos hz

/-- A half period at a possibly nonzero real part. -/
theorem half_turn {z : ℂ} (hz : 0 < z.im) :
    Complex.exp (z * (shift z : ℂ)) = -(Real.exp (z.re * shift z) : ℂ) := by
  have hid : z * (shift z : ℂ) =
      ((z.re * shift z : ℝ) : ℂ) + (π : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp [shift] <;> field_simp [hz.ne']
  rw [hid, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_exp]
  ring

def wave (z c : ℂ) (x : ℝ) := (c * Complex.exp (z * (x : ℂ))).re

/-- Exact signed linear identity before taking either endpoint. -/
theorem two_point (z c : ℂ) (w x h : ℝ) :
    wave z (c * ((w:ℂ) + Complex.exp (z * (h:ℂ)))) x =
      w * wave z c x + wave z c (x+h) := by
  have hid : c * ((w:ℂ) + Complex.exp (z * (h:ℂ))) * Complex.exp (z * (x:ℂ)) =
      (w:ℂ) * (c * Complex.exp (z * (x:ℂ))) +
        c * Complex.exp (z * (↑(x+h):ℂ)) := by
    rw [Complex.ofReal_add, mul_add z, Complex.exp_add]
    ring
  unfold wave
  rw [hid]
  simp

variable {ι : Type*}

/-- A nonpositive sample within a sum of half periods. Frequencies may
collide and the real parts may have either sign. -/
theorem nonpos_sample (S : Finset ι) (z c : ι → ℂ)
    (hz : ∀ i ∈ S, 0 < (z i).im) :
    ∃ x ∈ Icc 0 (∑ i ∈ S, shift (z i)), ∑ i ∈ S, wave (z i) (c i) x ≤ 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i S hi ih =>
    have hzi := hz i (Finset.mem_insert_self i S)
    let h := shift (z i)
    let w := Real.exp ((z i).re * h)
    have hh : 0 < h := shift_pos hzi
    have hw : 0 < w := Real.exp_pos _
    let d := fun j => c j * ((w:ℂ) + Complex.exp (z j * (h:ℂ)))
    obtain ⟨x,⟨hx,hx'⟩,hu⟩ := ih d (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    have hzero : d i = 0 := by simp [d,w,h,half_turn hzi]
    have hsum : ∑ j ∈ insert i S, wave (z j) (d j) x ≤ 0 := by
      rw [Finset.sum_insert hi,hzero,show wave (z i) 0 x = 0 by simp [wave],zero_add]
      exact hu
    dsimp only [d] at hsum
    simp_rw [two_point] at hsum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [Finset.sum_insert hi]
    have hshift : shift (z i) = h := rfl
    rw [hshift]
    by_cases hfirst : ∑ j ∈ insert i S, wave (z j) (c j) x ≤ 0
    · exact ⟨x,⟨hx,by linarith⟩,hfirst⟩
    · refine ⟨x+h,⟨by linarith,by linarith⟩,?_⟩
      linarith only [hsum,mul_pos hw (lt_of_not_ge hfirst)]

theorem nonneg_sample (S : Finset ι) (z c : ι → ℂ)
    (hz : ∀ i ∈ S, 0 < (z i).im) :
    ∃ x ∈ Icc 0 (∑ i ∈ S, shift (z i)), 0 ≤ ∑ i ∈ S, wave (z i) (c i) x := by
  obtain ⟨x,hx,h⟩ := nonpos_sample S z (fun i => -c i) hz
  exact ⟨x,hx,by simpa [wave,Finset.sum_neg_distrib] using h⟩

/-- There is a real zero in the prescribed interval, even when all modes
grow exponentially. A translation is absorbed into the coefficients. -/
theorem zero_sample (S : Finset ι) (z c : ι → ℂ) (hz : ∀ i ∈ S, 0 < (z i).im) :
    ∃ x ∈ Icc 0 (∑ i ∈ S, shift (z i)), ∑ i ∈ S, wave (z i) (c i) x = 0 := by
  obtain ⟨x,⟨hx,hx'⟩,ha⟩ := nonpos_sample S z c hz
  obtain ⟨y,⟨hy,hy'⟩,hb⟩ := nonneg_sample S z c hz
  let F := fun t : ℝ => ∑ i ∈ S, wave (z i) (c i) t
  have hc : Continuous F := by
    unfold F wave
    fun_prop
  rcases le_total x y with h | h
  · obtain ⟨u,⟨hu,hu'⟩,he⟩ :=
      intermediate_value_Icc h hc.continuousOn (show (0:ℝ) ∈ Icc (F x) (F y) from ⟨ha,hb⟩)
    exact ⟨u,⟨hx.trans hu,hu'.trans hy'⟩,he⟩
  · obtain ⟨u,⟨hu,hu'⟩,he⟩ :=
      intermediate_value_Icc' h hc.continuousOn (show (0:ℝ) ∈ Icc (F x) (F y) from ⟨ha,hb⟩)
    exact ⟨u,⟨hy.trans hu,hu'.trans hx'⟩,he⟩

open Lean in
run_cmd do
  for decl in [``half_turn, ``two_point, ``zero_sample] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end RiemannResearch.Analysis.HaarFMZShift
