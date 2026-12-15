import RiemannResearch.Analysis.FZAnnularJensen
import RiemannResearch.Analysis.FZJensenTube
import Mathlib.Tactic

/-!
# A fixed grid for the two-circle test

One disk for each signed unit of scaled horizontal displacement.
The deterministic centers need no avoidance condition at zeros.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric

def horizontalGrid (T δ : ℝ) : Finset ℤ :=
  Finset.Icc ⌊-(Real.log T * δ)⌋ ⌊Real.log T * δ⌋

def annularRow (T c δ t h : ℝ) :=
  ∑ n ∈ horizontalGrid T δ, Real.exp (c * (|(n:ℝ)|+1)) *
    (circleGain riemannZeta (center T t n) (1 / Real.log T + h) / Real.log 2)

theorem horizontalGrid_cover {T δ t h : ℝ} (hT : 1 < T) {u : ℂ} (hu : InTube δ t h u) :
    ∃ n ∈ horizontalGrid T δ, Real.log T * |u.re - 1 / 2| ≤ |(n:ℝ)|+1 ∧
      dist u (center T t n) ≤ 1 / Real.log T + h := by
  have hl := Real.log_pos hT
  let x := Real.log T * (u.re - 1 / 2)
  let n := ⌊x⌋
  have hx : (n:ℝ) ≤ x := Int.floor_le _
  have hx' : x < (n:ℝ) + 1 := Int.lt_floor_add_one _
  obtain ⟨h1, h2⟩ := abs_le.mp hu.1
  have hc : -(Real.log T * δ) ≤ x := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left h1 hl.le
  have hd : x ≤ Real.log T * δ := mul_le_mul_of_nonneg_left h2 hl.le
  refine ⟨n, Finset.mem_Icc.mpr ⟨Int.floor_mono hc, Int.floor_mono hd⟩, ?_, ?_⟩
  · rw [← abs_of_pos hl, ← abs_mul]
    change |x| ≤ _
    exact abs_le.mpr ⟨by linarith [neg_abs_le (n:ℝ)], by linarith [le_abs_self (n:ℝ)]⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [center, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
  refine add_le_add ?_ hu.2
  have he : u.re - (1 / 2 + (n:ℝ) / Real.log T) = (x - (n:ℝ)) / Real.log T := by
    unfold x
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hl, abs_of_nonneg (sub_nonneg.mpr hx)]
  exact div_le_div_of_nonneg_right (by linarith) hl.le

theorem grid_avoids_pole {T δ t h : ℝ} (hT : 1 < T)
    (hδ : δ + 2 * (1 / Real.log T + h) < 1 / 2) {n : ℤ} (hn : n ∈ horizontalGrid T δ) :
    (1:ℂ) ∉ closedBall (center T t n) (2 * (1 / Real.log T + h)) := by
  have hl := Real.log_pos hT
  have hx : (n:ℝ) / Real.log T ≤ δ := by
    rw [div_le_iff₀ hl, mul_comm δ]
    exact (Int.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Int.floor_le _)
  intro h1
  rw [mem_closedBall, dist_eq_norm] at h1
  have hh := (Complex.re_le_norm _).trans h1
  simp only [center, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero] at hh
  linarith

theorem tubeMass_le_annularRow {T c δ t h : ℝ} (hT : 1 < T) (hc : 0 ≤ c)
    (hw : 0 ≤ h) (hδ : δ + 2 * (1 / Real.log T + h) < 1 / 2) :
    tubeMass T c δ t h ≤ annularRow T c δ t h := by
  classical
  have hl := Real.log_pos hT
  refine le_trans (b := ∑ n ∈ horizontalGrid T δ, Real.exp (c * (|(n:ℝ)|+1)) *
    diskCount T (center T t n) (1 / Real.log T + h)) ?_ ?_
  · simp_rw [diskCount_eq, Finset.mul_sum]
    rw [Finset.sum_comm, tubeMass]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      obtain ⟨n, hn, hc', hd⟩ := horizontalGrid_cover hT hi
      refine le_trans ?_ (Finset.single_le_sum (fun m _ => ?_) hn)
      · rw [if_pos hd, mul_one, tilt, Real.exp_le_exp, mul_assoc]
        exact mul_le_mul_of_nonneg_left hc' hc
      split <;> positivity
    exact Finset.sum_nonneg fun m _ => by split <;> positivity
  refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
    (diskCount_le_circleGain T (by positivity) (grid_avoids_pole hT hδ hn)) (Real.exp_nonneg _)

#print axioms tubeMass_le_annularRow

end RiemannResearch.Analysis.FZInterval
