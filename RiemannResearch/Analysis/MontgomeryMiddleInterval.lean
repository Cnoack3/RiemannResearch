import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import Mathlib.Tactic

/-!
# The count in (r,2r] along an entire dyadic chain

A telescoping majorant has no factor for the number of scales. The
diagonal atom disappears in the exact difference of two right slopes.
All bounds in this file are finite, with no window support restriction.
-/

noncomputable section
namespace RiemannResearch.Analysis.MontgomeryPositiveGap

def middleMass (T r : ℝ) := positiveGapMass T (2*r) - positiveGapMass T r

theorem middleMass_eq_slopes (T r : ℝ) :
    2*middleMass T r = rightGapSlope T (2*r) - rightGapSlope T r := by
  unfold middleMass rightGapSlope
  ring

def middleReserve (T a : ℝ) (n : ℕ) :=
  slopeReserve T a n + 2*slopeReserve T a (n+1) + windowRatio T (gapWidth a (n+1))

theorem middleReserve_nonneg {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (n : ℕ) :
    0 ≤ middleReserve T a n := by
  have h := slopeReserve_bounds ht ha n
  unfold middleReserve
  linarith only [h.1,h.2,windowRatio_nonneg ht (gapWidth a (n+1))]

theorem middleReserve_initial {T a : ℝ} (ht : 1 < T) (ha : 0 < a) :
    middleReserve T a 0 ≤ 10*windowRatio T a := by
  have h := (slopeReserve_bounds ht ha 0).2
  have he : slopeReserve T a 0 = 3*windowRatio T a := by
    rw [slopeReserve,slopeAllowance,gapWidth_zero]
    ring
  rw [middleReserve,gapWidth_succ,gapWidth_zero]
  linarith only [he,h,windowRatio_double ht ha]

theorem middleMass_deviation {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (n : ℕ) :
    |middleMass T (gapWidth a n) / gapWidth a n - windowRatio T (gapWidth a (n+2))| ≤
      middleReserve T a n - middleReserve T a (n+1) := by
  have h0 := abs_le.mp (sharpSlope_deviation ht ha n)
  have h1 := abs_le.mp (sharpSlope_deviation ht ha (n+1))
  have hd : windowRatio T (gapWidth a (n+2)) ≤ windowRatio T (gapWidth a (n+1)) := by
    rw [gapWidth_succ a (n+1)]
    exact windowRatio_double ht (gapWidth_pos ha _)
  have he : middleMass T (gapWidth a n) / gapWidth a n =
      2*(rightGapSlope T (gapWidth a (n+1))/(2*gapWidth a (n+1))) -
      rightGapSlope T (gapWidth a n)/(2*gapWidth a n) := by
    have hh := gapWidth_pos ha n
    rw [gapWidth_succ]
    field_simp
    have hs := middleMass_eq_slopes T (gapWidth a n)
    rw [mul_comm (2:ℝ) (gapWidth a n)] at hs
    linarith only [hs]
  rw [he,abs_le]
  unfold middleReserve
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,hd]

theorem sum_drops (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (f n - f (n+1))) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem middleMass_sum_deviation {T a : ℝ} (ht : 1 < T) (ha : 0 < a) (N : ℕ) :
    (∑ n ∈ Finset.range N, |middleMass T (gapWidth a n) / gapWidth a n -
      windowRatio T (gapWidth a (n+2))|) ≤ 10*windowRatio T a := by
  refine (Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) =>
    middleMass_deviation ht ha n).trans ?_
  rw [sum_drops (middleReserve T a)]
  exact (sub_le_self _ (middleReserve_nonneg ht ha N)).trans (middleReserve_initial ht ha)

/-- A chain may continue past the height. The same initial energy
bounds all its finite sections. -/
theorem middleMass_summable {T a : ℝ} (ht : 1 < T) (ha : 0 < a) :
    Summable (fun n => |middleMass T (gapWidth a n) / gapWidth a n -
      windowRatio T (gapWidth a (n+2))|) :=
  summable_of_sum_range_le (fun _ => abs_nonneg _) (middleMass_sum_deviation ht ha)

end RiemannResearch.Analysis.MontgomeryPositiveGap
