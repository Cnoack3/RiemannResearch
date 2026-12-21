import RiemannResearch.Analysis.FZMixedDifference
import RiemannResearch.Analysis.FZMixedGrid
import RiemannResearch.Analysis.FZMixedQuadrature
import RiemannResearch.Analysis.FZAnnularPairCuts
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FejerFrequencyGrid
import RiemannResearch.Analysis.FZShiftBalance
import Mathlib.Tactic

/-!
# A signed prediction with a controlled zero-pair remainder

The Fejér kernel of the grid is nonnegative for each pair.
Only the difference remainder uses an absolute bound. The estimate
itself retains every sign. The zero lag is excluded from the prediction.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace
open FejerFrequencyGrid

private theorem defect_mean (T : ℝ) (m : ℕ) (f : ℕ → ℝ → ℝ → ℝ) :
    lagDefect m (fun k => pairMean T (f k)) =
      pairMean T (fun x y => lagDefect m (fun k => f k x y)) := by
  unfold pairMean
  simp only [div_eq_inv_mul]
  rw [lagDefect_mul,lagDefect_sum _ m (fun k i => ∑ j : Copies T,
    f k (copyOrdinate T i) (copyOrdinate T j))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => lagDefect_sum _ _ (fun k j =>
    f k (copyOrdinate T i) (copyOrdinate T j))

def lagWave (T c x y : ℝ) (k : ℕ) := Real.cos (c*(Real.log T*(x-y)) + k*(x/(2*T)))

theorem sample_defect (T r c : ℝ) (M m : ℕ) :
    sampleLag T r c M 0 - lagEstimate m (sampleLag T r c M) =
      pairMean T (fun x y =>
        gridWindow T r M (x-y) * lagDefect m (lagWave T c x y)) := by
  have he : sampleLag T r c M = fun k => pairMean T
      (fun x y => gridWindow T r M (x-y) * lagWave T c x y k) := by
    funext k
    rw [sampleLag_exact]
    congr 1
    funext x y
    exact mul_comm _ _
  change lagDefect m (sampleLag T r c M) = _
  rw [he,defect_mean T m (fun k x y => gridWindow T r M (x-y) * lagWave T c x y k)]
  simp only [lagDefect_mul]

theorem sample_defect_bound {T : ℝ} (ht : 1 < T) (r c : ℝ) {M : ℕ} (hM : 0 < M)
    (m : ℕ) :
    |sampleLag T r c M 0 - lagEstimate m (sampleLag T r c M)| ≤
      (1/2 : ℝ)^m * sampleLag T r 0 M 0 := by
  rw [sample_defect,sampleLag_exact,← pair_scale]
  apply pair_dom ht
  intro x y hx hx' _ _
  have hg : 0 ≤ gridWindow T r M (x-y) := (gridKernel_mem_unit M hM _).1
  have hd : |x/(2*T)| ≤ 1/2 := by
    rw [abs_of_pos (by positivity : 0 < x/(2*T)),div_le_iff₀ (by positivity)]
    linarith
  simp only [zero_mul,Nat.cast_zero,add_zero,Real.cos_zero,one_mul,
    abs_mul,abs_of_nonneg hg]
  rw [mul_comm ((1/2 : ℝ)^m)]
  exact mul_le_mul_of_nonneg_left (lagDefect_cos_le m _ hd) hg

theorem reconstruction_error {T r : ℝ} (ht : 1 < T) (hr : 0 < r) (hr' : r ≤ 1)
    {M : ℕ} (hm : T * Real.log T ≤ M) (c : ℝ) (m : ℕ) :
    |shiftedPairs T r c - lagEstimate m (sampleLag T r c M)| ≤
      labelFactor T * (1/(M : ℝ)^2) +
      (1/2 : ℝ)^m * (shiftedPairs T r 0 + labelFactor T * (1/(M : ℝ)^2)) := by
  have hM : 0 < M :=
    Nat.cast_pos.mp ((mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)).trans_le hm)
  refine (abs_sub_le _ (sampleLag T r c M 0) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    exact grid_gap_bound ht hr hr' hm c
  refine (sample_defect_bound ht r c hM m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [(abs_le.mp (grid_gap_bound ht hr hr' hm 0)).2]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.sample_defect' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_defect

/-- info: 'RiemannResearch.Analysis.AnnularPairs.sample_defect_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sample_defect_bound

/-- info: 'RiemannResearch.Analysis.AnnularPairs.reconstruction_error' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reconstruction_error

end RiemannResearch.Analysis.AnnularPairs
