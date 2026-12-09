import RiemannResearch.Analysis.PrimeGramSignedComparison
import RiemannResearch.Analysis.ActualZeroReciprocalConstant

/-!
# A stop-loss secant for the actual zero-mode contour

The count uses all ordered distinct occurrence labels, including labels that
share a height. At positive width its normalization is the original factorial
scan of the signed detector.
-/
noncomputable section
open Finset MeasureTheory
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimeGramCurvature
open SignedOccurrenceSlidingDetector PrimeMellinJumps PrimeMellinSlidingEnergy

def orderedInclusive (s : Finset ℝ) (m : ℝ → ℝ) (q : ℝ) : ℝ :=
  (∑ x ∈ s, ∑ y ∈ s, m x*m y*(if |x-y| ≤ q then 1 else 0)) - ∑ x ∈ s, m x

def overlapLoss (s : Finset ℝ) (m : ℝ → ℝ) (h : ℝ) : ℝ :=
  (∑ x ∈ s, ∑ y ∈ s, m x*m y*max (h-|x-y|) 0) - h*∑ x ∈ s, m x

theorem overlap_secant (s : Finset ℝ) (m : ℝ → ℝ) (hm : ∀ x ∈ s, 0 ≤ m x)
    {q h : ℝ} (hq : q ≤ h) :
    (h-q)*orderedInclusive s m q ≤ overlapLoss s m h - overlapLoss s m q := by
  have ht (r : ℝ) : (h-q)*(if r ≤ q then (1:ℝ) else 0) ≤ max (h-r) 0 - max (q-r) 0 := by
    by_cases hr : r ≤ q
    · rw [if_pos hr,max_eq_left (sub_nonneg.mpr (hr.trans hq)),max_eq_left (sub_nonneg.mpr hr)]
      linarith
    · rw [if_neg hr,max_eq_right (sub_nonpos.mpr (le_of_not_ge hr)),mul_zero,sub_zero]
      exact le_max_right _ _
  have hs : (h-q)*(∑ x ∈ s, ∑ y ∈ s, m x*m y*(if |x-y| ≤ q then 1 else 0)) ≤
      (∑ x ∈ s, ∑ y ∈ s, m x*m y*max (h-|x-y|) 0) -
      ∑ x ∈ s, ∑ y ∈ s, m x*m y*max (q-|x-y|) 0 := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    calc
      _ = (m x*m y)*((h-q)*(if |x-y| ≤ q then 1 else 0)) := by ring
      _ ≤ (m x*m y)*(max (h-|x-y|) 0 - max (q-|x-y|) 0) :=
        mul_le_mul_of_nonneg_left (ht _) (mul_nonneg (hm _ hx) (hm _ hy))
      _ = _ := by ring
  unfold orderedInclusive overlapLoss
  linarith only [hs]

theorem factorialScan_overlap (A l r : ℝ) {s : ℝ} (hs : 0 < s) :
    s*factorialScan A l r s = overlapLoss (heights l r) (fun x ↦ jumpMoment A x 0 0) s := by
  rw [factorialScan_eq_energy_sub _ _ _ hs, slidingEnergy_eq _ _ hs]
  unfold overlapLoss
  rw [mul_sub]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have he : s*max (1-|x-y|/s) 0 = max (s-|x-y|) 0 := by
    rw [mul_max_of_nonneg _ _ hs.le,mul_zero,mul_sub,mul_one, show s*(|x-y|/s)=|x-y| by field_simp]
  rw [← he]
  ring

theorem zeroMode_inclusive_secant (l r : ℝ) {q h : ℝ} (hq : 0 < q) (hqh : q < h) :
    (h-q)*orderedInclusive (heights l r) (fun x ↦ jumpMoment 1 x 0 0) q ≤
      h*factorialScan 1 l r h - q*factorialScan 1 l r q := by
  rw [factorialScan_overlap _ _ _ (hq.trans hqh),factorialScan_overlap _ _ _ hq]
  apply overlap_secant _ _ _ hqh.le
  intro x hx
  rw [zeroModeJump_eq_heightOrder zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty
    (Finset.mem_filter.mp hx).2.2]
  exact Nat.cast_nonneg _

end RiemannResearch.Analysis.PrimeGramCurvature
