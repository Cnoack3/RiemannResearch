import RiemannResearch.Analysis.ReflectedPassageVariance
import RiemannResearch.Analysis.ReflectedPassagePressure
import RiemannResearch.Analysis.ReflectedPassageTilt
import RiemannResearch.Analysis.ReflectedPassageMellinDetector
import RiemannResearch.Analysis.ReflectedPassageGrowth
import RiemannResearch.Analysis.ActualZeroCountAsymptotics
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing response at both ends of the temperature range

The Bhatia–Davis inequality for the interval [0,D] bounds the response
by the product of the mean and its distance to D. Thus either extreme
temperature regime alone has vanishing variance, even if D is positive.
See Bhatia and Davis, *A Better Bound on the Variance* (2000),
https://doi.org/10.1080/00029890.2000.12005203, for the scalar inequality.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open ActualZeroOrdinate

theorem edgeTiltVariance_bounds (order : RowOrder) {n : ℕ} (hn : 0 < n)
    {T t : ℝ} (hN : 0 < Ncount 0 T) (ht : 0 ≤ t) :
    0 ≤ edgeTiltVariance order n T t ∧
    edgeTiltVariance order n T t ≤ edgeTiltMean order n T t *
      (maximalDisplacement - edgeTiltMean order n T t) := by
  have hZ := (Nat.cast_nonneg (Ncount 0 T) : (0:ℝ) ≤ Ncount 0 T).trans
    (count_le_edgePartition order n T ht)
  constructor
  · rw [edgeTiltVariance_centered order n hN t]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hZ
  rw [edgeTiltVariance, mul_sub, sq]
  apply sub_le_sub_right
  rw [edgeTiltMean, div_mul_eq_mul_div, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hZ
  apply Finset.sum_le_sum
  intro c _
  exact mul_le_mul_of_nonneg_left ((passageDisplacement_le order hn _).trans
    (displacement_le_maximal c.1.2)) (mul_nonneg (Real.exp_pos _).le
      (passageDisplacement_nonneg _ _ _))

theorem edgeTiltVariance_large_tilt (order : RowOrder) {n : ℝ → ℕ}
    (hn : Tendsto n atTop atTop) {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun T => edgeTiltVariance order (n T) T (u T * Real.log (Ncount 0 T)))
      atTop (𝓝 0) := by
  have hm := edgeTiltMean_maximal order hn hu
  have hlim := hm.mul ((tendsto_const_nhds (x := maximalDisplacement)).sub hm)
  rw [sub_self, mul_zero] at hlim
  have hb : ∀ᶠ T : ℝ in atTop, 0 ≤ u T * Real.log (Ncount 0 T) := by
    filter_upwards [hu.eventually_ge_atTop 0, eventually_count_pos] with T huT hN
    have hh : (1 : ℝ) ≤ Ncount 0 T := by
      exact_mod_cast (show 1 ≤ Ncount 0 T from hN)
    exact mul_nonneg huT (Real.log_nonneg hh)
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hn.eventually_gt_atTop 0, eventually_count_pos, hb] with T hi hN ht
    exact (edgeTiltVariance_bounds order hi hN ht).1
  · filter_upwards [hn.eventually_gt_atTop 0, eventually_count_pos, hb] with T hi hN ht
    exact (edgeTiltVariance_bounds order hi hN ht).2

theorem edgeTiltVariance_ingham (order : RowOrder) {n : ℝ → ℕ}
    (hn : ∀ᶠ T in atTop, 0 < n T) (v : ℝ → ℝ) (r : ℝ)
    (hv : ∀ᶠ T : ℝ in atTop, 0 ≤ v T ∧ v T ≤ (4 / 3) * Real.log T + r * Real.sqrt (Real.log T)) :
    Tendsto (fun T => edgeTiltVariance order (n T) T (v T)) atTop (𝓝 0) := by
  have hm := edgeTiltMean_ingham order hn v r hv
  have hlim := hm.mul ((tendsto_const_nhds (x := maximalDisplacement)).sub hm)
  rw [zero_mul] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [hn, eventually_count_pos, hv] with T hi hN ht
    exact (edgeTiltVariance_bounds order hi hN ht.1).1
  · filter_upwards [hn, eventually_count_pos, hv] with T hi hN ht
    exact (edgeTiltVariance_bounds order hi hN ht.1).2

end RiemannResearch.Analysis.PrimePhasePassage.SharedArray
