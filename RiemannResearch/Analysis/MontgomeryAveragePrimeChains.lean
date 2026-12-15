import RiemannResearch.Analysis.MontgomeryAveragePrimeMiddle
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MontgomeryMiddleFloor
import RiemannResearch.Analysis.MontgomeryMiddleInterval
import RiemannResearch.Analysis.MontgomeryDyadicSlopeControl
import RiemannResearch.Analysis.MontgomeryWindowTranslationLoss
import RiemannResearch.Analysis.ActualZeroOrdinate
import Mathlib.Tactic

/-!
# Signed arithmetic shortages on dyadic chains with no lower cutoff

The normalized error above unit width is paid for by a squared translation
loss. Below unit width the quadratic determinant bound is summable all the
way to zero. Only the upper endpoint of the chain is restricted.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap ActualZeroOrdinate

def averagePrimeShortage (T r : ℝ) :=
  max (2*(averagePrimeMiddle T r - middleIntegral T r)/r^2) 0

theorem averagePrimeShortage_small {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    averagePrimeShortage T r ≤ 4*Real.pi^2*copyIntensity T^2*r^2 := by
  apply max_le _ (by positivity)
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  linarith only [averagePrimeMiddle_quartic ht hr.le,middleIntegral_nonneg ht hr.le]

theorem signed_average_decomposition {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    2*(averagePrimeMiddle T r-middleIntegral T r)/r^2 =
      (2*averagePrimeMiddle T r/r^2 - copyIntensity T^2) +
      (copyIntensity T^2 - windowRatio T (2*r)) + windowLoss T r r/(2*r)^2 := by
  rw [← windowRatio_drop ht hr,mul_sub,sub_div,middleIntegral_ratio ht hr]
  ring

theorem averagePrimeShortage_drop {T r : ℝ} (ht : 1 < T) (hr : 0 < r) :
    averagePrimeShortage T r ≤ windowRatio T r - windowRatio T (2*r) +
      2*copyIntensity T^2*r/unfoldedLength T := by
  rw [averagePrimeShortage,signed_average_decomposition ht hr,← windowRatio_drop ht hr]
  have h : 2*averagePrimeMiddle T r/r^2 ≤ copyIntensity T^2 :=
    (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by linarith only [averagePrimeMiddle_square ht hr.le])
  refine max_le ?_ (add_nonneg (sub_nonneg.mpr (windowRatio_double ht hr))
    (div_nonneg (by positivity) (unfoldedLength_pos ht).le))
  rw [show 2*copyIntensity T^2*r = copyIntensity T^2*(2*r) by ring]
  linarith only [h,windowRatio_floor_linear ht (show 0 < 2*r by positivity)]

/-- Use the actual ratio above one, a quadratic allowance below one. -/
def averageReserve (T C r : ℝ) :=
  if 1 ≤ r then windowRatio T r else C + 2*Real.pi^2*copyIntensity T^2*(4-r^2)

theorem averageReserve_bounds {T C r : ℝ} (ht : 1 < T) (hc : 0 ≤ C)
    (hu : ∀ x : ℝ, 1 ≤ x → windowRatio T x ≤ C) (hr : 0 < r) :
    0 ≤ averageReserve T C r ∧ averageReserve T C r ≤ C + 8*Real.pi^2*copyIntensity T^2 := by
  rw [averageReserve]
  split_ifs with hx
  · exact ⟨windowRatio_nonneg ht _,(hu _ hx).trans (le_add_of_nonneg_right (by positivity))⟩
  have hb : 0 ≤ 4-r^2 := by nlinarith
  constructor
  · positivity
  · linarith only [show 0 ≤ Real.pi^2*copyIntensity T^2*r^2 by positivity]

theorem averageReserve_step {T C r : ℝ} (ht : 1 < T)
    (hu : ∀ x : ℝ, 1 ≤ x → windowRatio T x ≤ C) (hr : 0 < r) :
    averagePrimeShortage T r ≤ averageReserve T C r - averageReserve T C (2*r) +
      2*copyIntensity T^2*(2*r-r)/unfoldedLength T := by
  rw [show 2*r-r=r by ring,averageReserve,averageReserve]
  by_cases h : 1 ≤ r
  · rw [if_pos h,if_pos (show 1 ≤ 2*r by linarith)]
    exact averagePrimeShortage_drop ht hr
  rw [if_neg h]
  refine (averagePrimeShortage_small ht hr).trans
    (le_add_of_le_of_nonneg ?_ (div_nonneg (by positivity) (unfoldedLength_pos ht).le))
  split_ifs with h2
  · have h3 : 0 ≤ 4-3*r^2 := by nlinarith
    linarith only [hu (2*r) h2,mul_nonneg
      (show 0 ≤ Real.pi^2*copyIntensity T^2 by positivity) h3]
  · linarith only [show 0 ≤ Real.pi^2*copyIntensity T^2*r^2 by positivity]

theorem averagePrimeShortage_chain {T C a : ℝ} (ht : 1 < T) (hc : 0 ≤ C)
    (hu : ∀ x : ℝ, 1 ≤ x → windowRatio T x ≤ C) (ha : 0 < a) (N : ℕ) :
    ∑ j ∈ Finset.range N, averagePrimeShortage T (gapWidth a j) ≤
      C + 8*Real.pi^2*copyIntensity T^2 +
        2*copyIntensity T^2*(gapWidth a N-a)/unfoldedLength T := by
  have hs (j : ℕ) : averagePrimeShortage T (gapWidth a j) ≤
      averageReserve T C (gapWidth a j) - averageReserve T C (gapWidth a (j+1)) +
      2*copyIntensity T^2*(gapWidth a (j+1)-gapWidth a j)/unfoldedLength T := by
    rw [gapWidth_succ]
    exact averageReserve_step ht hu (gapWidth_pos ha j)
  refine (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range N) => hs j)).trans ?_
  rw [Finset.sum_add_distrib,sum_drops (fun j => averageReserve T C (gapWidth a j)),
    ← Finset.sum_div,← Finset.mul_sum,Finset.sum_range_sub (gapWidth a),gapWidth_zero]
  exact add_le_add ((sub_le_self _ (averageReserve_bounds ht hc hu (gapWidth_pos ha N)).1).trans
    (averageReserve_bounds ht hc hu ha).2) le_rfl

theorem averagePrimeShortage_uniform :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, 0 < a → ∀ N : ℕ,
      gapWidth a N ≤ unfoldedLength T →
      ∑ j ∈ Finset.range N, averagePrimeShortage T (gapWidth a j) ≤ K := by
  obtain ⟨C,hc,hu⟩ := windowRatio_uniform
  have hv : Tendsto (fun T => copyIntensity T) atTop (𝓝 1) := tendsto_count_div_mainTerm
  refine ⟨C + 16*Real.pi^2 + 4,by positivity,?_⟩
  filter_upwards [hu,(hv.pow 2).eventually_le_const (by norm_num : (1:ℝ)^2 < 2),
    eventually_gt_atTop (1:ℝ)] with T hT hν ht
  intro a ha N hn
  refine (averagePrimeShortage_chain ht hc hT ha N).trans (add_le_add ?_ ?_)
  · linarith only [mul_le_mul_of_nonneg_left hν (sq_nonneg Real.pi)]
  apply (div_le_iff₀ (unfoldedLength_pos ht)).mpr
  have hh := mul_le_mul_of_nonneg_left (show gapWidth a N-a ≤ unfoldedLength T by linarith)
    (sq_nonneg (copyIntensity T))
  linarith only [hh,mul_le_mul_of_nonneg_right hν (unfoldedLength_pos ht).le]

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.averagePrimeShortage_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms averagePrimeShortage_uniform

end RiemannResearch.Analysis.MontgomeryPrimeTrace
