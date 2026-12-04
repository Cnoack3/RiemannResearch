/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimeDiskSquareSaving
import RiemannResearch.Analysis.ReciprocalHeightExclusion
import RiemannResearch.NumberTheory.PrimeNumberTheorem.Quantitative.ClassicalStrongPNT

/-! # A logarithmic gain in the zero-free disks centered on the real axis

The de la Vallée Poussin margin `E / log |γ|` from `ClassicalStrongPNT`
applies to every actual zero because the reciprocal sum in
`ReciprocalHeightExclusion` gives `γ² > 20`. Splitting at height
`sqrt c` gives zero-free disks of radius `c − 1 + 2E / log c` for
each `c ≥ 4`. Their squared radii exceed `(c − 1)²` by at least
`2E c / log c`.
-/

noncomputable section
open Zeta23 Metric Set
namespace RiemannResearch.Analysis.ClassicalPrimeDiskMargin

open ActualZeroHorizontalEnergy ActualZeroReciprocalConstant PrimeDiskSquareSaving
open RiemannResearch.NumberTheory.PrimeNumberTheorem.Quantitative.ClassicalRegion

/-- The classic logarithmic zero-free constant is the same one established in
the actual-zeta strong prime number theorem development. -/
def marginConstant : ℝ := E

theorem margin_pos : 0 < marginConstant := EinIoo.1

theorem margin_strip {H : ℝ} (hH : 2 ≤ H) {z : ℂ} (hz : IsNontrivialZero z)
    (ht : |z.im| ≤ H) : z.re ≤ 1 - marginConstant / Real.log H := by
  have hg : 20 < z.im ^ 2 := twenty_lt_ordinate_sq (⟨z, hz⟩:ActualZero)
  have hlo : 2 ≤ |z.im| := by
    by_contra! h
    have he := pow_le_pow_left₀ (abs_nonneg z.im) h.le 2
    rw [sq_abs] at he
    nlinarith only [hg, he]
  have hlog := Real.log_le_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hlo) ht
  have hd := div_le_div_of_nonneg_left EinIoo.1.le
    (Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hlo)) hlog
  have hzero := ZeroInequalitySpec z hz.1 z.re rfl z.im rfl hlo
  unfold marginConstant
  linarith only [hd, hzero]

theorem margin_le_half {H : ℝ} (hH : 2 ≤ H) :
    marginConstant / Real.log H ≤ 1 / 2 := by
  have hab : |H| = H := abs_of_nonneg (by linarith)
  have h := DeltaRange H (by rwa [hab])
  simpa only [marginConstant, DeltaT, hab] using
    (show DeltaT H ≤ 1 / 2 by linarith only [h])

theorem sqrt_margin {c : ℝ} (hc : 4 ≤ c) :
    marginConstant / Real.log (Real.sqrt c) = 2 * marginConstant / Real.log c := by
  have hc₀ : 0 < c := by linarith
  have hr := Real.sqrt_pos.2 hc₀
  have hd := Real.log_mul hr.ne' hr.ne'
  rw [← pow_two, Real.sq_sqrt hc₀.le] at hd
  have hl : 0 < Real.log c := Real.log_pos (by linarith)
  have hs : 0 < Real.log (Real.sqrt c) := by linarith only [hd, hl]
  field_simp [hl.ne', hs.ne']
  nlinarith only [congrArg (marginConstant * ·) hd]

/-- Genuine all-zero lower bound for distance to every c≥4. -/
theorem logarithmic_radius {c : ℝ} (hc : 4 ≤ c) (z : ℂ) (hz : IsNontrivialZero z) :
    (c - 1 + 2 * marginConstant / Real.log c) ^ 2 ≤ squareDistance c z := by
  let H := Real.sqrt c
  have hc₀ : 0 ≤ c := by linarith
  have hHs : H ^ 2 = c := Real.sq_sqrt hc₀
  have hH : 2 ≤ H := by
    apply (sq_le_sq₀ (by norm_num : 0 ≤ (2 : ℝ)) (Real.sqrt_nonneg c)).mp
    calc
      (2 : ℝ) ^ 2 = 4 := by norm_num
      _ ≤ c := hc
      _ = H ^ 2 := hHs.symm
  have hw₀ : 0 ≤ marginConstant / Real.log H :=
    div_nonneg margin_pos.le (Real.log_nonneg (by linarith))
  have hw := margin_le_half hH
  rw [← sqrt_margin hc]
  change (c - 1 + marginConstant / Real.log H) ^ 2 ≤ _
  have hR : 0 ≤ c - 1 + marginConstant / Real.log H := by linarith only [hc, hw₀]
  unfold squareDistance
  by_cases ht : |z.im| ≤ H
  · have hstrip := margin_strip hH hz ht
    have hsq := pow_le_pow_left₀ hR (by linarith : c - 1 + marginConstant / Real.log H ≤ c - z.re) 2
    linarith only [hsq, sq_nonneg z.im]
  · have hhigh := pow_le_pow_left₀ (show 0 ≤ H from Real.sqrt_nonneg c) (le_of_not_ge ht) 2
    rw [sq_abs, hHs] at hhigh
    have hr := pow_le_pow_left₀ hR (by linarith : c - 1 + marginConstant / Real.log H ≤ c - 1 / 2) 2
    have hleft := pow_le_pow_left₀ (by linarith : 0 ≤ c - 1)
      (by linarith only [hz.2.2] : c - 1 ≤ c - z.re) 2
    nlinarith only [hr, hhigh, hleft]

/-- In squared distance the unconditional saving grows at least as c/log c. -/
theorem logarithmic_square_saving {c : ℝ} (hc : 4 ≤ c) (z : ℂ) (hz : IsNontrivialZero z) :
    (c - 1) ^ 2 + (2 * marginConstant / Real.log c) * c ≤ squareDistance c z := by
  have h := logarithmic_radius hc z hz
  have hw : 0 ≤ 2 * marginConstant / Real.log c := by
    apply div_nonneg (mul_nonneg (by norm_num) margin_pos.le)
    exact Real.log_nonneg (by linarith)
  have hp := mul_nonneg (by linarith : 0 ≤ c - 2) hw
  nlinarith only [h, hp, sq_nonneg (2 * marginConstant / Real.log c)]

/--
info: 'RiemannResearch.Analysis.ClassicalPrimeDiskMargin.logarithmic_square_saving' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms logarithmic_square_saving

end RiemannResearch.Analysis.ClassicalPrimeDiskMargin
