import RiemannResearch.Analysis.FZMollifiedJensen
import Mathlib.Tactic

/-!
# Two circles with a common, possibly vanishing center

Subtract Jensen at two radii. The trailing coefficient cancels even
when the center is a multiple zero. All logarithms are real.
-/

noncomputable section
open Set Filter Zeta23
open scoped Topology Real BigOperators
namespace RiemannResearch.Analysis.FZInterval
open ActualZeroOrdinate Metric MeromorphicOn

def circleGain (f : ℂ → ℂ) (z : ℂ) (r : ℝ) :=
  Real.circleAverage (fun v => Real.log ‖f v‖) z (2 * r) -
  Real.circleAverage (fun v => Real.log ‖f v‖) z r

def annulusWeight (z : ℂ) (r : ℝ) (u : ℂ) :=
  if dist u z ≤ r then Real.log 2 else Real.log (2 * r) - Real.log ‖z - u‖

theorem finite_log_mean {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z r)) {S : Finset ℂ} (hz : z ∈ S)
    (hs : Function.support (divisor f (closedBall z r)) ⊆ (S : Set ℂ)) :
    Real.circleAverage (fun v => Real.log ‖f v‖) z r =
      (∑ u ∈ S, (divisor f (closedBall z r) u : ℝ) *
        (Real.log r - Real.log ‖z - u‖)) + Real.log ‖meromorphicTrailingCoeffAt f z‖ := by
  classical
  have h := MeromorphicOn.circleAverage_log_norm (f := f) (c := z) hr.ne'
    (by rw [abs_of_pos hr]; exact hf.meromorphicOn)
  rw [abs_of_pos hr] at h
  rw [h]
  congr 1
  let D := divisor f (closedBall z r)
  have hp : Function.support (fun u => (D u : ℝ) * Real.log (r * ‖z - u‖⁻¹)) ⊆ (S : Set ℂ) := by
    intro u hu
    apply hs
    change D u ≠ 0
    intro he
    exact hu (by simp [he])
  rw [finsum_eq_sum_of_support_subset _ hp]
  have he : (D z : ℝ) * Real.log r =
      ∑ u ∈ S, if u = z then (D z : ℝ) * Real.log r else 0 := by simp [hz]
  rw [he, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases e : u = z
  · simp [e, D]
  have hn : ‖z - u‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm e))
  rw [if_neg e, add_zero, Real.log_mul hr.ne' (inv_ne_zero hn), Real.log_inv, ← sub_eq_add_neg]

theorem circleGain_eq {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z (2 * r))) {S : Finset ℂ} (hz : z ∈ S)
    (hs : Function.support (divisor f (closedBall z (2 * r))) ⊆ (S : Set ℂ)) :
    circleGain f z r = ∑ u ∈ S, (divisor f (closedBall z (2 * r)) u : ℝ) *
      annulusWeight z r u := by
  have hb := closedBall_subset_closedBall (x := z) (by linarith : r ≤ 2 * r)
  have hi := hf.mono hb
  have he (u : ℂ) (hu : u ∈ closedBall z r) :
      divisor f (closedBall z r) u = divisor f (closedBall z (2 * r)) u := by
    rw [hi.divisor_apply hu, hf.divisor_apply (hb hu)]
  have hs' : Function.support (divisor f (closedBall z r)) ⊆ (S : Set ℂ) := by
    intro u hu
    have hm := (divisor f (closedBall z r)).supportWithinDomain hu
    apply hs
    rw [Function.mem_support, ← he u hm]
    exact hu
  rw [circleGain, finite_log_mean (by positivity) hf hz hs, finite_log_mean hr hi hz hs',
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : dist u z ≤ r
  · rw [annulusWeight, if_pos hu, he u (mem_closedBall.mpr hu), Real.log_mul (by norm_num) hr.ne']
    ring
  rw [annulusWeight, if_neg hu, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _
    (show u ∉ closedBall z r from hu)]
  simp

theorem diskCount_le_circleGain {z : ℂ} {r : ℝ} (T : ℝ) (hr : 0 < r)
    (hp : (1 : ℂ) ∉ closedBall z (2 * r)) :
    diskCount T z r ≤ circleGain riemannZeta z r / Real.log 2 := by
  classical
  have hf : AnalyticOnNhd ℂ riemannZeta (closedBall z (2 * r)) := fun w hw =>
    analyticAt_riemannZeta (by rintro rfl; exact hp hw)
  let D := divisor riemannZeta (closedBall z (2 * r))
  have hs := D.finiteSupport (isCompact_closedBall z (2 * r))
  let S := insert z (cutoff T ∪ hs.toFinset)
  have hz : z ∈ S := Finset.mem_insert_self ..
  have hd : Function.support D ⊆ (S : Set ℂ) := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (hs.mem_toFinset.mpr hu))
  have ht : cutoff T ⊆ S := fun u hu => Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)
  have hpos (u : ℂ) : 0 ≤ (D u : ℝ) * annulusWeight z r u := by
    by_cases hu : u ∈ closedBall z (2 * r)
    · refine mul_nonneg (by exact_mod_cast hf.divisor_nonneg u) ?_
      rw [annulusWeight]
      split
      · exact Real.log_nonneg (by norm_num)
      · rename_i h
        rw [mem_closedBall, dist_eq_norm'] at hu
        rw [dist_eq_norm', not_le] at h
        exact sub_nonneg.mpr (Real.log_le_log (hr.trans h) hu)
    rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem D hu]
    simp
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), circleGain_eq hr hf hz hd]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ht
    (f := fun u => (D u : ℝ) * annulusWeight z r u) (fun u _ _ => hpos u))
  rw [diskCount, realSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  split
  · rename_i hu
    have hu' : u ∈ closedBall z (2 * r) := mem_closedBall.mpr (by linarith)
    have he : D u = (zeroMult u : ℤ) := by
      unfold D
      rw [hf.divisor_apply hu']
      change _ = (analyticOrderNatAt riemannZeta u : ℤ)
      rw [analyticOrderNatAt]
      generalize analyticOrderAt riemannZeta u = n
      induction n using ENat.recTopCoe <;> simp
    rw [mul_one, he, Int.cast_natCast, annulusWeight, if_pos hu]
  · rw [mul_zero, zero_mul]
    exact hpos u

#print axioms diskCount_le_circleGain

end RiemannResearch.Analysis.FZInterval
