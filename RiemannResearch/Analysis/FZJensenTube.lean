import RiemannResearch.Analysis.FZMollifiedJensen
import RiemannResearch.Analysis.FZExteriorMass
import Mathlib.Tactic

/-!
# A local analytic test on vertical tubes

This is the small-disk step of RH/FZEndpointEstimates.md §2. Each certificate
is expressed through values of a holomorphic product. Reflection enforces
the same horizontal cutoff on the left. We keep the whole disk count, so
neither simple zeros nor a spacing bound are needed.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate

open Metric

/-- Scaled displacement in the center, actual vertical ordinate t. -/
def center (T t r : ℝ) : ℂ :=
  (((1/2 + r / Real.log T : ℝ) : ℂ) + (t : ℂ) * Complex.I)

def InTube (δ t h : ℝ) (u : ℂ) : Prop :=
  |u.re - 1/2| ≤ δ ∧ |u.im - t| ≤ h

def tubeMass (T c δ t h : ℝ) : ℝ := by
  classical
  exact ∑ i : Copies T, if InTube δ t h i.1.1 then tilt T c i else 0

/-- A lower bound at the center, an upper bound on the outer circle and
a right-hand estimate only in the part of the tube outside radius r. -/
def DiskTest (T δ t h r K : ℝ) : Prop :=
  (1 : ℂ) ∉ closedBall (center T t r) (6 * (r / Real.log T)) ∧
  ∃ m : ℂ → ℂ, AnalyticOnNhd ℂ m (closedBall (center T t r) (6 * (r / Real.log T))) ∧
    1 / 2 ≤ ‖(riemannZeta * m) (center T t r)‖ ∧
    (∀ w ∈ sphere (center T t r) (6 * (r / Real.log T)),
      ‖(riemannZeta * m) w‖ ≤ Real.exp (K*r)) ∧
    ∀ w : ℂ, |w.im - t| ≤ h → r / Real.log T < w.re - 1/2 → w.re - 1/2 ≤ δ →
      ‖(riemannZeta * m) w - 1‖ < 1

theorem diskTest_displacement {T δ t h r K : ℝ} (test : DiskTest T δ t h r K)
    {u : ℂ} (hu : u ∈ cutoff T) (hw : InTube δ t h u) :
    |u.re - 1/2| ≤ r / Real.log T := by
  obtain ⟨_,m,_,_,_,hl⟩ := test
  have hr (v : ℂ) (hv : v ∈ cutoff T) (he : |v.im - t| ≤ h) (hd : v.re - 1/2 ≤ δ) :
      v.re - 1/2 ≤ r / Real.log T := by
    by_contra! hgt
    have hb := hl v he hgt hd
    simp [(mem_cutoff.mp hv).1.1] at hb
  obtain ⟨h1,h2⟩ := abs_le.mp hw.1
  have hv := hr (reflect u) (reflect_mem hu) (by simpa [reflect_im] using hw.2)
    (by rw [reflect_re]; linarith)
  rw [reflect_re] at hv
  exact abs_le.mpr ⟨by linarith,hr u hu hw.2 h2⟩


theorem diskTest_tube_le {T c δ t h r K : ℝ} (hT : 1 < T)
    (hc : 0 ≤ c) (hr : 1 ≤ r) (hw : h ≤ r / Real.log T)
    (test : DiskTest T δ t h r K) :
    tubeMass T c δ t h ≤ Real.exp (c*r) * diskCount T (center T t r) (3*(r/Real.log T)) := by
  classical
  have hl := Real.log_pos hT
  have hr' := zero_lt_one.trans_le hr
  have hv := div_pos hr' hl
  rw [tubeMass,diskCount_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : InTube δ t h i.1.1
  · have hd := diskTest_displacement test i.1.2 hi
    have hz : dist i.1.1 (center T t r) ≤ 3*(r/Real.log T) := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [center,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
        Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero]
      have hi' := hi.2
      rw [abs_le] at hd
      have hq : |i.1.1.re - (1/2+r/Real.log T)| ≤ 2*(r/Real.log T) :=
        abs_le.mpr ⟨by linarith,by linarith⟩
      linarith
    rw [if_pos hi,if_pos hz,mul_one,tilt,Real.exp_le_exp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc
    rw [mul_comm,← le_div_iff₀ hl]
    exact hd
  · rw [if_neg hi]
    split <;> positivity

theorem diskTest_count_le {T δ t h r K : ℝ} (hT : 1 < T) (hr : 1 ≤ r)
    (hK : 0 ≤ K) (test : DiskTest T δ t h r K) :
    diskCount T (center T t r) (3*(r/Real.log T)) ≤
      ((K+Real.log 2) / Real.log 2) * r := by
  obtain ⟨hp,m,hm,hz,hM,_⟩ := test
  have hl := Real.log_pos hT
  have hr' := zero_lt_one.trans_le hr
  have hv := div_pos hr' hl
  have hn : 0 < ‖(riemannZeta * m) (center T t r)‖ := by linarith
  have hu := diskCount_jensen (r:=3*(r/Real.log T)) (by positivity) (by linarith)
    hp hm (norm_pos_iff.mp hn) (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ K*r)) hM T
  rw [show 6*(r/Real.log T) / (3*(r/Real.log T)) = 2 by field_simp; ring] at hu
  refine hu.trans ?_
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 1/2) hz
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at h'
  rw [Real.log_div (Real.exp_pos _).ne' hn.ne',Real.log_exp,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith) h2.le

/-- The payment per tube is proportional to r exp(c r). -/
theorem diskTest_weighted {T c δ t h r K : ℝ} (hT : 1 < T)
    (hc : 0 ≤ c) (hr : 1 ≤ r) (hw : h ≤ r / Real.log T)
    (hK : 0 ≤ K) (test : DiskTest T δ t h r K) :
    tubeMass T c δ t h ≤ ((K + Real.log 2) / Real.log 2) * (r * Real.exp (c*r)) := by
  refine (diskTest_tube_le hT hc hr hw test).trans ?_
  exact (mul_le_mul_of_nonneg_left (diskTest_count_le hT hr hK test)
    (Real.exp_nonneg _)).trans_eq (by ring)

end RiemannResearch.Analysis.FZInterval
