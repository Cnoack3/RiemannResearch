/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive differences of two reflected real-axis reciprocal kernels

Writing y = (β−1/2)² and z = γ², normalization by the real displacement
q = σ−1/2 gives (z+q²−y)/((z+q²−y)²+4zy). Comparing q=1/2 and 19/2
cancels the leading inverse-square tail and yields a positive difference.
-/

noncomputable section
namespace RiemannResearch.Analysis.ShiftedXiKernel

def kernel (q y z : ℝ) : ℝ :=
  (z + q ^ 2 - y) / ((z + q ^ 2 - y) ^ 2 + 4 * z * y)

theorem kernel_pair (q d g : ℝ) (hminus : 0 < q - d) (hplus : 0 < q + d) :
    (q - d) / ((q - d) ^ 2 + g ^ 2) + (q + d) / ((q + d) ^ 2 + g ^ 2) =
      2 * q * kernel q (d ^ 2) (g ^ 2) := by
  have hd₁ : 0 < (q - d) ^ 2 + g ^ 2 := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos hminus) (sq_nonneg g)
  have hd₂ : 0 < (q + d) ^ 2 + g ^ 2 := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos hplus) (sq_nonneg g)
  have he : (g ^ 2 + q ^ 2 - d ^ 2) ^ 2 + 4 * g ^ 2 * d ^ 2 =
      ((q - d) ^ 2 + g ^ 2) * ((q + d) ^ 2 + g ^ 2) := by ring
  rw [kernel, he]
  field_simp [hd₁.ne',hd₂.ne'] <;> ring

def difference (y z : ℝ) : ℝ := kernel (1 / 2) y z - kernel (19 / 2) y z

private theorem kernel_factored {q d z : ℝ} :
    kernel q (d ^ 2) z =
      (z + q ^ 2 - d ^ 2) / (((q-d)^2+z)*((q+d)^2+z)) := by
  unfold kernel
  congr 1
  ring

/-- Two interlacing pairs of real poles give a positive partial-fraction expansion. -/
theorem difference_factorization {q r d z : ℝ} (hd : 0 ≤ d) (hq : d < q)
    (hqr : q < r) (hz : 0 ≤ z) :
    kernel q (d ^ 2) z - kernel r (d ^ 2) z =
      (r^2-q^2) / (((q+d)^2+z)*((r+d)^2+z)) *
      (1 + (2*d*(r-q+2*d)/(r-q))*(q-d)/((q-d)^2+z) +
        (2*d*(r-q-2*d)/(r-q))*(r-d)/((r-d)^2+z)) := by
  have hqa : 0 < q-d := sub_pos.mpr hq
  have hqb : 0 < q+d := by linarith
  have hra : 0 < r-d := by linarith
  have hrb : 0 < r+d := by linarith
  have hqa' := add_pos_of_pos_of_nonneg (sq_pos_of_pos hqa) hz
  have hqb' := add_pos_of_pos_of_nonneg (sq_pos_of_pos hqb) hz
  have hra' := add_pos_of_pos_of_nonneg (sq_pos_of_pos hra) hz
  have hrb' := add_pos_of_pos_of_nonneg (sq_pos_of_pos hrb) hz
  rw [kernel_factored, kernel_factored]
  field_simp [hqa'.ne',hqb'.ne',hra'.ne',hrb'.ne',(sub_pos.mpr hqr).ne'] <;> ring

/-- Interlacing, 2d ≤ r−q, controls both residues for every height. -/
theorem interlaced_difference_lower {q r d z : ℝ} (hd : 0 ≤ d) (hq : d < q)
    (hqr : q < r) (hsep : 2 * d ≤ r - q) (hz : 0 ≤ z) :
    (r^2-q^2) / (((q+d)^2+z)*((r+d)^2+z)) ≤ kernel q (d^2) z - kernel r (d^2) z := by
  rw [difference_factorization hd hq hqr hz]
  have hq' := hd.trans_lt hq
  have hminus : 0 ≤ r-q-2*d := by linarith
  have hplus : 0 ≤ r-q+2*d := by linarith
  have hgap : 0 < r-q := sub_pos.mpr hqr
  have hqd : 0 < q-d := sub_pos.mpr hq
  have hrd : 0 < r-d := by linarith
  have hpow : 0 ≤ r^2-q^2 := sub_nonneg.mpr (pow_le_pow_left₀ hq'.le hqr.le 2)
  have h₁ : 0 ≤ (2*d*(r-q+2*d)/(r-q))*(q-d)/((q-d)^2+z) := by positivity
  have h₂ : 0 ≤ (2*d*(r-q-2*d)/(r-q))*(r-d)/((r-d)^2+z) := by positivity
  exact le_mul_of_one_le_right (div_nonneg hpow (by positivity)) (by linarith)

/-- A strip-uniform product lower bound for any two real lines with separation at least one. -/
theorem pair_strip_lower {q r d z : ℝ} (hq : 1/2 ≤ q) (hgap : 1 ≤ r-q)
    (hd : |d| < 1 / 2) (hz : 0 ≤ z) :
    (r^2-q^2) / ((z+(q+1/2)^2)*(z+(r+1/2)^2)) ≤ kernel q (d^2) z - kernel r (d^2) z := by
  have hq' : 0 < q := by linarith
  have hqr : q < r := by linarith
  have hr' : 0 < r := hq'.trans hqr
  have h := interlaced_difference_lower (q:=q) (r:=r) (abs_nonneg d) (hd.trans_le hq) hqr
    (by linarith) hz
  rw [sq_abs] at h
  apply le_trans _ h
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ q+|d|) (add_le_add (le_refl q) hd.le) 2
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ r+|d|) (add_le_add (le_refl r) hd.le) 2
  have hp : 0 ≤ r^2-q^2 := sub_nonneg.mpr (pow_le_pow_left₀ hq'.le hqr.le 2)
  apply div_le_div_of_nonneg_left hp (by positivity)
  apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

/-- The two real evaluations at 1 and 10 majorize an explicit positive weight
at every ordinate throughout the whole critical strip. -/
theorem difference_strip_lower {d z : ℝ} (hd : |d| < 1 / 2) (hz : 0 ≤ z) :
    90 / ((z+1)*(z+100)) ≤ difference (d^2) z := by
  have h := pair_strip_lower (q:=1/2) (r:=19/2) (by norm_num) (by norm_num) hd hz
  norm_num only at h
  exact h


end RiemannResearch.Analysis.ShiftedXiKernel
