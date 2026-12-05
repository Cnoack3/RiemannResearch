/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.ReciprocalHeightExclusion

/-!
# The prime-5 refinement row at a fixed low anchor

The period-20 weight of the dyadic Nyman trial folds into two real
coefficients. Any two real-linearly independent complex responses recover
the row from one complex reading. We prove independence in the signed
marked prime prefix at height 15 and frequencies 0 and 1/8, using the
genuine first zero. The second response has strictly positive imaginary
part. The theorem applies to arbitrary coefficients, including the coarse
optimizer. It supplies a representation of the row, with no estimate for
its magnitude.

For the different quotient L(s,χ₅)/ζ(s), `RiemannResearch/PrimeFiveLowContour.md`
derives a two-bump representation and records external interval checks.
The linear algebra below applies to the quotient once independence of the
two bump responses is known. The unfurled quotient test retains its own
truncation error. The source of the period-20 weight is Christian Noack's
dyadic Nyman prime-5 contour note, §§1–4. The analytic sources for the
marked signed reading are `LandauPrimeCountingWindow` and
`XiFirstOrdinateCertificate`.
-/

noncomputable section
open Zeta23
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeFiveLowContour
open ActualZeroOrdinate PrimeCountingWindow

def weight (k : ℕ) : ℝ :=
  (if k%5=2 ∨ k%5=3 then 64 else 0) - (if k%4=2 then 201 else 0)

def leftWeight (k : ℕ) : ℝ :=
  (if k%5=2 then -32 else 0) + (if k%2=0 then 201/2 else 0)

def rightWeight (k : ℕ) : ℝ :=
  (if k%5=3 then -32 else 0) - (if k%4=0 then 201/2 else 0)

theorem fold_weight (k : ℕ) : weight k = -2*(leftWeight k + rightWeight k) := by
  have h5 : (if k%5=2 ∨ k%5=3 then (64:ℝ) else 0) =
      -2*((if k%5=2 then -32 else 0) + (if k%5=3 then -32 else 0)) := by
    split_ifs <;> first | omega | norm_num
  have h4 : (if k%4=2 then (201:ℝ) else 0) =
      2*((if k%2=0 then 201/2 else 0) - (if k%4=0 then 201/2 else 0)) := by
    split_ifs <;> first | omega | norm_num
  rw [weight,h5,h4,leftWeight,rightWeight]
  ring

def row (w : ℕ → ℝ) (Q : ℕ) (v : ℕ → ℝ) := ∑ k ∈ Finset.Icc 2 Q, w k * v k

theorem fold_row (Q : ℕ) (v : ℕ → ℝ) :
    row weight Q v = -2 * (row leftWeight Q v + row rightWeight Q v) := by
  unfold row
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [fold_weight]; ring

def det (z w : ℂ) := z.re*w.im - z.im*w.re

def reading (z w : ℂ) (Q : ℕ) (v : ℕ → ℝ) : ℂ :=
  (row leftWeight Q v:ℂ)*z + (row rightWeight Q v:ℂ)*w

/-- Cramer's rule for the sum of the two real coefficients. -/
def recover (z w t : ℂ) := -2 * ((w.im-z.im)*t.re + (z.re-w.re)*t.im) / det z w

theorem recover_row {z w : ℂ} (hd : det z w ≠ 0) (Q : ℕ) (v : ℕ → ℝ) :
    recover z w (reading z w Q v) = row weight Q v := by
  rw [fold_row, recover, div_eq_iff hd]
  simp only [reading, det, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Calibration by a logarithmic derivative of the test bump.
The Mellin transform is multiplied by 1 - t*s. At the first positive
pole its signed residue changes from z to z - t*ρ*z. -/
def calibration (ρ z : ℂ) := (z.re + 1) / (ρ*z).re

def calibrated (ρ z : ℂ) := z - (calibration ρ z:ℂ) * (ρ*z)

theorem calibrated_re {ρ z : ℂ} (h : (ρ*z).re ≠ 0) : (calibrated ρ z).re = -1 := by
  have hm : ((calibration ρ z:ℂ) * (ρ*z)).re = calibration ρ z * (ρ*z).re := by
    simp [Complex.mul_re]
  rw [calibrated, Complex.sub_re, hm, calibration, div_mul_cancel₀ _ h]
  ring

/-- If the two response denominators are nonzero, the signed conjugate
pair of the calibrated test gives the complete period-20 arithmetic row.
This is the algebraic part of the residue calculation in the companion note. -/
theorem calibrated_pair {ρ z w : ℂ} (hz : (ρ*z).re ≠ 0) (hw : (ρ*w).re ≠ 0)
    (Q : ℕ) (v : ℕ → ℝ) :
    2 * (reading (calibrated ρ z) (calibrated ρ w) Q v).re = row weight Q v := by
  rw [fold_row]
  simp only [reading, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    calibrated_re hz, calibrated_re hw, zero_mul, sub_zero]
  ring

def carrier (u : ℝ) := markedPrimePrefix 1 15 u

theorem carrier_eq : ∃ γ : ℝ, 62/5 < γ ∧ γ ≤ 15 ∧
    ∀ u : ℝ, carrier u = Complex.exp ((↑(u*γ):ℂ)*Complex.I) := by
  classical
  obtain ⟨ρ,hcut,hlo,hhi,hre,hm⟩ := XiFirstOrdinateCertificate.unique_first_ordinate
  refine ⟨ρ.im,hlo,hhi,fun u => ?_⟩
  have hmark : ρ - 1/2 = (ρ.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [hre]
  rw [carrier, markedPrimePrefix_eq_landauSum zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty, landauSum, ActualZeroOrdinate.sum, hcut]
  simp only [Finset.sum_singleton, hm, Nat.cast_one, one_mul, hmark, Complex.ofReal_mul, mul_assoc]

/-- The determinant exceeds 1/2, so the fixed-height recovery is well conditioned. -/
theorem carrier_det : 1/2 < det (carrier 0) (carrier (1/8)) := by
  obtain ⟨γ,hlo,hhi,h⟩ := carrier_eq
  rw [h,h]
  simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, det, Complex.one_re, Complex.one_im,
    one_mul, sub_zero, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, Real.exp_zero]
  have ha : |(1/8:ℝ)*γ - Real.pi/2| < 1/2 := by
    rw [abs_lt]
    constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_four]
  have hs := (Real.abs_sin_sub_sin_le ((1/8:ℝ)*γ) (Real.pi/2)).trans_lt ha
  rw [Real.sin_pi_div_two, abs_lt] at hs
  linarith [hs.1]

theorem fixed_height_row (Q : ℕ) (v : ℕ → ℝ) :
    recover (carrier 0) (carrier (1/8)) (reading (carrier 0) (carrier (1/8)) Q v) =
      row weight Q v :=
  recover_row (ne_of_gt (lt_trans (by norm_num) carrier_det)) Q v

/-- Exponent bookkeeping for the original smooth train of bumps.
The analytic estimate being rescaled is external. -/
theorem original_power_budget {Q T δ p a b : ℝ} (hQ : 1 ≤ Q) (hT : Q^(1+δ) ≤ T)
    (ha : p ≤ a) (hbudget : 9/2 + (1+δ)*p + b ≤ δ*a) :
    Q^((9/2:ℝ)+a) / T^(a-p) ≤ Q^(-b) := by
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  have hh : 0 < T := (Real.rpow_pos_of_pos hq _).trans_le hT
  have hpow : Q^((9/2:ℝ)+a+b) ≤ T^(a-p) := calc
    _ ≤ Q^((1+δ)*(a-p)) := Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith)
    _ = (Q^(1+δ))^(a-p) := Real.rpow_mul hq.le _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hT (by linarith)
  rw [Real.rpow_neg hq.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hh _)
    (Real.rpow_pos_of_pos hq _), one_mul, ← Real.rpow_add hq]
  exact hpow

/-- info: 'RiemannResearch.Analysis.PrimeFiveLowContour.fold_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fold_row

/-- info: 'RiemannResearch.Analysis.PrimeFiveLowContour.recover_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recover_row

/-- info: 'RiemannResearch.Analysis.PrimeFiveLowContour.fixed_height_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_height_row

/-- info: 'RiemannResearch.Analysis.PrimeFiveLowContour.original_power_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms original_power_budget

/-- info: 'RiemannResearch.Analysis.PrimeFiveLowContour.calibrated_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calibrated_pair

end RiemannResearch.Analysis.PrimeFiveLowContour
