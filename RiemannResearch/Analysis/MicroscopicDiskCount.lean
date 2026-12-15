import RiemannResearch.Analysis.MollifiedVerticalDisk
import RiemannResearch.Analysis.AnalyticCircleSquareBounds
import RiemannResearch.Analysis.FZMollifiedJensen
import RiemannResearch.Analysis.FZJensenTube
import RiemannResearch.Analysis.ActualZeroTailLayerCake
import RiemannResearch.Analysis.ActualZeroSelbergDensity
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.MovingOrdinatePhysicalMoments
import RiemannResearch.Analysis.SievedLandauAnnuli
import Mathlib.Tactic

/-! # Crowded microscopic intervals from a mollified Jensen disk

A crowded interval either costs a unit of disk error or meets the
exterior of the narrow strip. We integrate the latter directly using
the one-log density theorem. All roots, with their full orders, enter.
-/
noncomputable section
open Set Metric Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.VerticalDisk
open ActualZeroOrdinate FZInterval AnalyticCircleSquareBounds

theorem good_disk_count {T t : ℝ} {k : ℕ} (ht : 8 ≤ T) (hi : t ∈ inner T)
    (hk : 2 ≤ k) (hr : 12*(k/Real.log T) ≤ 1/8) (hg : diskCost T k t < 1) :
    diskCount T (FZInterval.center T t k) (3*(k/Real.log T)) ≤ 30000*(k:ℝ) := by
  let a := (k:ℝ)/Real.log T
  let c := FZInterval.center T t k
  let P := riemannZeta * mult T k
  let E := Real.exp (12290*(k:ℝ))
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hl := Real.log_pos (by linarith : 1 < T)
  have ha : 0 < a := by unfold a; positivity
  change 12*a ≤ 1/8 at hr
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have h0 : 1/2 ≤ ‖P c‖ := by
    have hx := mul_nonneg (Real.exp_pos (-12290*(k:ℝ))).le (rim_nonneg T k t)
    unfold diskCost err at hg
    rw [add_zero] at hg
    change 4*‖P c - 1‖^2 + _ < 1 at hg
    have hh' := norm_sub_norm_le (1:ℂ) (P c)
    rw [norm_one,norm_sub_rev] at hh'
    nlinarith
  have hrim : rim T k t ≤ E := by
    unfold diskCost at hg
    have hh : Real.exp (-12290*(k:ℝ)) * rim T k t ≤ 1 := by
      linarith only [hg,sq_nonneg ‖err T k 0 t‖]
    rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at hh
    exact hh
  have hb (w : ℂ) (hw : w ∈ sphere c (6*a)) : ‖P w‖ ≤ 6*E := by
    have hw' : w-c ∈ closedBall (0:ℂ) (6*a) := by
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm,mem_sphere.mp hw]
    have hd : DiffContOnCl ℂ (fun z => err T k z t) (ball 0 |12*a|) := by
      have hh := err_analytic ht k t hi
      rw [abs_of_pos (by positivity : 0 < 12*a)]
      exact ⟨hh.differentiableOn.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hr)),
        hh.continuousOn.mono (by rw [closure_ball _ (by positivity : 12*a ≠ 0)]
                                 exact closedBall_subset_closedBall hr)⟩
    have h := sq_norm_le_circleAverage_innerDisk (by positivity : 0 ≤ 6*a)
      (by linarith : 6*a < 12*a) hd hw'
    rw [show 12*a/(12*a-6*a) = 2 by field_simp <;> ring] at h
    have he : err T k (w-c) t = P w - 1 := by
      change P (c+(w-c))-1 = _
      rw [show c+(w-c) = w by ring]
    rw [he] at h
    change ‖P w-1‖^2 ≤ 2^2 * rim T k t at h
    have hn := norm_sub_norm_le (P w) (1:ℂ)
    rw [norm_one] at hn
    nlinarith [sq_nonneg (‖P w-1‖ - 1)]
  have hne : (1:ℂ) ∉ closedBall c (6*a) := by
    intro h
    have hh : ‖(1:ℂ)-c‖ ≤ 1/8 := (mem_closedBall_iff_norm.mp h).trans (by linarith)
    exact pole_free ht hi k hh (by change c+(1-c)=1; ring)
  have h := diskCount_jensen (by positivity : 0 < 3*a) (by linarith : 3*a < 6*a)
    hne (m:=mult T k) (fun z _ => analytic_mult T k z) (by exact norm_pos_iff.mp (by
      change 0 < ‖P c‖; linarith)) (by linarith : 1 ≤ 6*E) hb T
  apply h.trans
  rw [show 6*a/(3*a) = 2 by field_simp <;> ring]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  have hh : 6*E / ‖P c‖ ≤ 12*E := by
    apply (div_le_iff₀ (by linarith : 0 < ‖P c‖)).mpr
    linarith only [mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 12*E)]
  have hpp : 0 < ‖P c‖ := by linarith
  have he0 : 0 < E := by linarith
  apply (Real.log_le_log (by positivity) hh).trans
  rw [Real.log_mul (by norm_num) (by unfold E; positivity),show Real.log E = 12290*(k:ℝ)
    from Real.log_exp _]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12),
    mul_le_mul_of_nonneg_left IntervalSieve.half_le_log_two (Nat.cast_nonneg (α:=ℝ) k)]


end RiemannResearch.Analysis.VerticalDisk
