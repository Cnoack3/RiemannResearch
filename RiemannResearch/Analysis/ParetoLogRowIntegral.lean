/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ParetoOddHarmonics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sharp order of the signed product of the logarithmic model rows

These rows are the continuous density terms in the alternating average.
The positive lower bound is for that model term only.
-/

noncomputable section
open Finset MeasureTheory

namespace RiemannResearch.Analysis.ParetoAlternatingLayers

/-- Quantitative one-step drop, including the lower bound. -/
theorem log_drop {X a b : ℝ} (hx : 1 < X) (ha : X ≤ a) (hab : a ≤ b)
    (hb : b ≤ 4 * X) :
    ((b-a)/(4*X)) / (Real.log (4*X))^2 ≤ 1 / Real.log a - 1 / Real.log b ∧
    1 / Real.log a - 1 / Real.log b ≤ Real.log 4 / (Real.log X)^2 := by
  have hx' : 0 < X := by linarith
  have ha' := hx'.trans_le ha
  have hb' := ha'.trans_le hab
  have hla := Real.log_pos (hx.trans_le ha)
  have hlb := Real.log_pos ((hx.trans_le ha).trans_le hab)
  have hlx := Real.log_pos hx
  have h0 : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr (Real.log_le_log ha' hab)
  have hlo : (b-a)/(4*X) ≤ Real.log b - Real.log a := by
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hb' hb).trans ?_
    have h := Real.log_le_sub_one_of_pos (div_pos ha' hb')
    rw [Real.log_div ha'.ne' hb'.ne'] at h
    rw [sub_div, div_self hb'.ne']
    linarith
  have hhi : Real.log b - Real.log a ≤ Real.log 4 := by
    have h := Real.log_le_log hb' hb
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hx'.ne'] at h
    linarith [Real.log_le_log hx' ha]
  have hid : 1 / Real.log a - 1 / Real.log b =
      (Real.log b - Real.log a) / (Real.log a * Real.log b) := by
    field_simp
  rw [hid, sq, sq]
  constructor
  · exact (div_le_div_of_nonneg_left (div_nonneg (sub_nonneg.mpr hab) (by positivity))
      (mul_pos hla hlb) (mul_le_mul (Real.log_le_log ha' (hab.trans hb))
        (Real.log_le_log hb' hb) hlb.le (hla.le.trans (Real.log_le_log ha' (hab.trans hb))))).trans
          (div_le_div_of_nonneg_right hlo (mul_pos hla hlb).le)
  · exact (div_le_div_of_nonneg_left h0 (mul_pos hlx hlx)
      (mul_le_mul (Real.log_le_log hx' ha) (Real.log_le_log hx' (ha.trans hab))
        hlx.le hla.le)).trans (div_le_div_of_nonneg_right hhi (mul_pos hlx hlx).le)

def density (y t : ℝ) (i : ℕ) := 1 / Real.log (y + (i:ℝ)*t)

theorem log_row {X y t : ℝ} {n : ℕ} (hx : 1 < X) (hy : X ≤ y) (ht : 0 ≤ t)
    (hl : X ≤ (2 * n : ℕ) * t) (hu : y + (2 * n : ℕ) * t ≤ 4 * X) :
    (1/8) / (Real.log (4*X))^2 ≤ alt (2 * n) (density y t) ∧
    alt (2 * n) (density y t) ≤ Real.log 4 / (Real.log X)^2 := by
  have hx' : 0 < X := by linarith
  have hy' : 1 < y := hx.trans_le hy
  have mono : Antitone (density y t) := by
    intro i j hij
    have hi : 1 < y + (i:ℝ)*t := hy'.trans_le (le_add_of_nonneg_right (by positivity))
    exact one_div_le_one_div_of_le (Real.log_pos hi)
      (Real.log_le_log (show 0 < y + (i:ℝ)*t by linarith)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) ht)))
  constructor
  · have hp (r : ℕ) (hr : r ≤ n) :
        (r:ℝ) * ((t / (4*X)) / (Real.log (4*X))^2) ≤ alt (2*r) (density y t) := by
      induction r with
      | zero => simp [alt]
      | succ r ih =>
        have hb : y + ((2*r+1 : ℕ):ℝ)*t ≤ 4*X :=
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show 2*r+1 ≤ 2 * n by omega)) ht)).trans hu
        have h := (log_drop hx
          (show X ≤ y + ((2*r : ℕ):ℝ)*t from hy.trans (le_add_of_nonneg_right (by positivity)))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (show 2*r ≤ 2*r+1 by omega)) ht)) hb).1
        rw [show (y + ((2*r+1 : ℕ):ℝ)*t) - (y + ((2*r : ℕ):ℝ)*t) = t by
          push_cast; ring] at h
        have hs : alt (2*(r+1)) (density y t) = alt (2*r) (density y t) +
            density y t (2*r) - density y t (2*r+1) := by
          rw [Nat.mul_succ, alt, sum_range_succ, sum_range_succ, pow_succ, pow_mul, alt]
          norm_num
          ring
        rw [hs, Nat.cast_succ, add_mul, one_mul, add_sub_assoc]
        exact add_le_add (ih (by omega)) h
    refine le_trans ?_ (hp n le_rfl)
    rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [le_div_iff₀ (by positivity : 0 < 4*X)]
    push_cast at hl
    linarith
  · have h := (log_drop hx hy (le_add_of_nonneg_right (by positivity)) hu).2
    refine (alt_even n _ mono).2.trans ?_
    simpa only [density, Nat.cast_zero, zero_mul, add_zero] using h

def fullProduct (X t : ℝ) (n : ℕ) (y : ℝ) :=
  alt (2 * n) (density (X+y) t) * alt (2 * n) (density (X+y+2) t)

/-- Two-sided estimates for the actual continuous lattice product, before
clipping the last cell. In the frozen case 2nt=X there is no clipping. -/
theorem full_integral {X t : ℝ} {n : ℕ} (hx : 1 < X) (ht : 0 ≤ t)
    (hl : X ≤ (2 * n : ℕ) * t) (hu : X + t + 2 + (2 * n : ℕ) * t ≤ 4 * X) :
    t * ((1/8) / (Real.log (4*X))^2)^2 ≤ (∫ y in (0:ℝ)..t, fullProduct X t n y) ∧
    (∫ y in (0:ℝ)..t, fullProduct X t n y) ≤ t * (Real.log 4 / (Real.log X)^2)^2 := by
  have hc (u : ℝ → ℝ) (huc : Continuous u)
      (hup : ∀ y ∈ Set.Icc 0 t, X ≤ u y) :
      ContinuousOn (fun y => alt (2 * n) (density (u y) t)) (Set.Icc 0 t) := by
    unfold alt density
    refine continuousOn_finset_sum _ ?_
    intro i _
    refine ContinuousOn.mul continuousOn_const ?_
    have h1 (y : ℝ) (hy : y ∈ Set.Icc 0 t) : 1 < u y + (i:ℝ)*t :=
      hx.trans_le ((hup y hy).trans (le_add_of_nonneg_right (by positivity)))
    have h2 : ContinuousOn (fun y => u y + (i:ℝ)*t) (Set.Icc 0 t) :=
      huc.continuousOn.add continuousOn_const
    exact continuousOn_const.div
      (h2.log (fun y hy => (lt_trans zero_lt_one (h1 y hy)).ne'))
      (fun y hy => (Real.log_pos (h1 y hy)).ne')
  have hint : IntervalIntegrable (fullProduct X t n) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact (hc (fun y => X+y) (by fun_prop) (fun y hy => le_add_of_nonneg_right hy.1)).mul
      (hc (fun y => X+y+2) (by fun_prop) (fun y hy => by linarith [hy.1]))
  have hb (y : ℝ) (hy : y ∈ Set.Icc 0 t) :
      ((1/8) / (Real.log (4*X))^2)^2 ≤ fullProduct X t n y ∧
      fullProduct X t n y ≤ (Real.log 4 / (Real.log X)^2)^2 := by
    have h0 := log_row hx (show X ≤ X+y by linarith [hy.1]) ht hl (by linarith [hy.2])
    have h2 := log_row hx (show X ≤ X+y+2 by linarith [hy.1]) ht hl (by linarith [hy.2])
    have hz : 0 ≤ (1/8) / (Real.log (4*X))^2 := by positivity
    rw [sq ((1/8) / _), sq (Real.log 4 / _)]
    exact ⟨mul_le_mul h0.1 h2.1 hz (hz.trans h0.1),
      mul_le_mul h0.2 h2.2 (hz.trans h2.1) ((hz.trans h0.1).trans h0.2)⟩
  constructor
  · simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on ht
        (intervalIntegrable_const (c := ((1/8) / (Real.log (4*X))^2)^2)) hint
        (fun y hy => (hb y hy).1)
  · simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on ht hint
        (intervalIntegrable_const (c := (Real.log 4 / (Real.log X)^2)^2))
        (fun y hy => (hb y hy).2)

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.log_drop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms log_drop

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.log_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms log_row

/--
info: 'RiemannResearch.Analysis.ParetoAlternatingLayers.full_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms full_integral

end RiemannResearch.Analysis.ParetoAlternatingLayers
