/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.FejerFrequencyGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sine-model central-slit collision error

For a unit-intensity sine determinantal process, the expected number of
unordered pairs in an interval of length `h` is
`∫ r in 0..h, (h-r) * (1-sinc(π*r)^2)`. This module proves the explicit
analytic bound `π^2*h^4/36`, hence `π^2*h^3/36` after division by `h`.

The application to an error term keeps its comparison with this sine integral
as an explicit hypothesis. No assertion about the statistics of actual zeta
zeros, their multiplicities, or their comparison with the sine model is made.

Source for the determinantal interpretation: A. Soshnikov, *Determinantal
random point fields*, https://arxiv.org/abs/math/0002099. Source for the
central-slit comparison and the requested constant: user-provided argument.
-/

noncomputable section
open MeasureTheory Set

namespace RiemannResearch.Analysis.SineSlitCollision

/-- The sine-model unordered-pair integral for a slit of total width `h`. -/
def pairIntegral (h : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..h, (h - r) * (1 - Real.sinc (Real.pi * r) ^ 2)

@[simp] theorem pairIntegral_zero : pairIntegral 0 = 0 := by
  simp [pairIntegral]

/-- The exact polynomial integral underlying the constant `1/36`. -/
theorem quadratic_triangle_integral (h : ℝ) :
    (∫ r in (0 : ℝ)..h, (h - r) * r ^ 2) = h ^ 4 / 12 := by
  have hint : IntervalIntegrable (fun r : ℝ => (h - r) * r ^ 2) volume 0 h :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun r : ℝ => h * r ^ 3 / 3 - r ^ 4 / 4)
        ((h - x) * x ^ 2) x := by
    intro x
    have hd := ((((hasDerivAt_id x).pow 3).const_mul h).div_const 3).sub
      (((hasDerivAt_id x).pow 4).div_const 4)
    convert hd using 1 <;> first | rfl | (simp only [id_eq]; ring)
  calc
    _ = (h * h ^ 3 / 3 - h ^ 4 / 4) - (h * 0 ^ 3 / 3 - 0 ^ 4 / 4) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint
    _ = h ^ 4 / 12 := by ring

/-- Sine repulsion bounds the slit pair integral by a quartic polynomial. -/
theorem pairIntegral_le {h : ℝ} (hh : 0 ≤ h) :
    pairIntegral h ≤ Real.pi ^ 2 * h ^ 4 / 36 := by
  have hf : IntervalIntegrable
      (fun r : ℝ => (h - r) * (1 - Real.sinc (Real.pi * r) ^ 2)) volume 0 h :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hg : IntervalIntegrable
      (fun r : ℝ => (Real.pi ^ 2 / 3) * ((h - r) * r ^ 2)) volume 0 h :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  calc
    pairIntegral h ≤
        ∫ r in (0 : ℝ)..h, (Real.pi ^ 2 / 3) * ((h - r) * r ^ 2) := by
      apply intervalIntegral.integral_mono_on hh hf hg
      intro r hr
      calc
        (h - r) * (1 - Real.sinc (Real.pi * r) ^ 2) ≤
            (h - r) * ((Real.pi * r) ^ 2 / 3) :=
          mul_le_mul_of_nonneg_left
            (FejerFrequencyGrid.sinc_sq_complement_le (Real.pi * r))
            (sub_nonneg.mpr hr.2)
        _ = (Real.pi ^ 2 / 3) * ((h - r) * r ^ 2) := by ring
    _ = (Real.pi ^ 2 / 3) * (h ^ 4 / 12) := by
      rw [intervalIntegral.integral_const_mul, quadratic_triangle_integral]
    _ = Real.pi ^ 2 * h ^ 4 / 36 := by ring

/-- The central-slit error is normalized by its total unfolded width. -/
theorem pairIntegral_div_le {h : ℝ} (hh : 0 < h) :
    pairIntegral h / h ≤ Real.pi ^ 2 * h ^ 3 / 36 := by
  apply (div_le_iff₀ hh).mpr
  calc
    pairIntegral h ≤ Real.pi ^ 2 * h ^ 4 / 36 := pairIntegral_le hh.le
    _ = (Real.pi ^ 2 * h ^ 3 / 36) * h := by ring

/-- A collision error bounded by the sine pair integral has the stated
normalized cubic bound. The comparison premise is explicit. -/
theorem normalized_error_le {h error : ℝ} (hh : 0 < h)
    (herror : error ≤ pairIntegral h) :
    error / h ≤ Real.pi ^ 2 * h ^ 3 / 36 :=
  (div_le_div_of_nonneg_right herror hh.le).trans (pairIntegral_div_le hh)

/--
info: 'RiemannResearch.Analysis.SineSlitCollision.pairIntegral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pairIntegral_le

/--
info: 'RiemannResearch.Analysis.SineSlitCollision.normalized_error_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalized_error_le

end RiemannResearch.Analysis.SineSlitCollision
