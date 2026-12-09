import RiemannResearch.Analysis.PrimeGramMoments

/-!
# A numerical relative bound for the prime determinant

The constant uses the explicit prime-square discrepancy obtained by Abel
summation and the Chebyshev majorant for the higher prime powers.
-/
noncomputable section
open Finset Set
open RiemannResearch.RH
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature
open MontgomeryPrimeTrace

theorem numerical_cdf {T : ℝ} (ht : 1 < T) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    |cdf T v - v| ≤ (10 * Real.log 4 + 42) / Real.log T := by
  have hc : cdf T v = (∑ n ∈ (range (⌊T⌋₊+1)).filter
      (fun n : ℕ ↦ Real.log n / Real.log T ≤ v), primeSquareWeight n) / Real.log T := by
    unfold cdf rows freq weight
    rw [Finset.sum_filter, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : Real.log n / Real.log T ≤ v <;> simp [hn]
  have h := primeSquareDiscrepancy_explicit (Real.one_le_rpow ht.le hv.1 : 1 ≤ T^v)
  rw [primeSquareDiscrepancy, Real.log_rpow (zero_lt_one.trans ht)] at h
  rw [hc, primeOnly_cdf_event ht hv, div_sub' (Real.log_pos ht).ne', abs_div,
    abs_of_pos (Real.log_pos ht)]
  simpa only [mul_comm v (Real.log T)] using div_le_div_of_nonneg_right h (Real.log_pos ht).le

theorem numerical_relative_pair_bound {T g : ℝ} (ht : 1 < T)
    (hL : 10 * Real.log 4 + 42 ≤ Real.log T) (hg : g ≠ 0) :
    |rawDet T g / g^2 - Real.pi^2/3| ≤
      40 * Real.pi^2 * ((10 * Real.log 4 + 42) / Real.log T) + (4/3:ℝ)*Real.pi^4*g^2 := by
  have hq := sq_pos_of_ne_zero hg
  rw [div_sub' hq.ne', abs_div, abs_of_pos hq]
  apply (div_le_iff₀ hq).mpr
  calc
    _ = |rawDet T g - Real.pi^2/3*g^2| := by congr 1 <;> ring
    _ ≤ _ := (pair_bound_of_cdf ht (numerical_cdf ht) hL g).trans_eq (by ring)

end RiemannResearch.Analysis.PrimeGramCurvature
