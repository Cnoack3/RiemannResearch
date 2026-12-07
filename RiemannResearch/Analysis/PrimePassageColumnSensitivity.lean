/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.PrimePassageCellSensitivity

/-! # Passage sensitivity in a single time column

The signed score difference is a weighted sum of changes to the row rewards.
A monotone path traverses a fraction of the column just once, even if it switches
rows inside that column. Its total absolute overlap is an endpoint quantity.
See the four-cell passage argument in
`RiemannResearch/RH/SparsePrimePassageUniformIntegrability.md`.
-/

noncomputable section
open Set
open scoped BigOperators
namespace RiemannResearch.Analysis.PrimePhasePassage.Cells

theorem overlap_monotone (m r : ℕ) : Monotone (overlap m r) := by
  intro x y hxy
  exact max_le_max le_rfl (min_le_min le_rfl
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (add_le_add_left hxy _) (Nat.cast_nonneg m)) _))

/-- Summing all row intervals gives exactly the column fraction traversed
between the two endpoints. This includes decreasing and coincident endpoints. -/
theorem column_total_overlap {n : ℕ} (m r : ℕ) (a b : ℝ)
    {s : Fin (n+1) → unitInterval} (hs : s ∈ cuts n) :
    (∑ i : Fin n, |overlap m r (cutTime a b (s i.succ)) -
      overlap m r (cutTime a b (s i.castSucc))|) =
      |overlap m r b - overlap m r a| := by
  let f := fun i : Fin (n+1) => overlap m r (cutTime a b (s i))
  have ht : (∑ i : Fin n, (f i.succ - f i.castSucc)) = overlap m r b - overlap m r a := by
    have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    have h0 : f 0 = overlap m r a := by simp [f, hs.1, cutTime]
    have h1 : f (Fin.last n) = overlap m r b := by simp [f, hs.2.1, cutTime]
    rw [Finset.sum_sub_distrib]
    linarith only [h, h0, h1]
  change (∑ i : Fin n, |f i.succ - f i.castSucc|) = _
  have hcut (i : Fin n) : (s i.castSucc : ℝ) ≤ (s i.succ : ℝ) :=
    hs.2.2 (show i.castSucc ≤ i.succ from Nat.le_succ i.val)
  rcases le_total a b with hab | hba
  · have hf (i : Fin n) : 0 ≤ f i.succ - f i.castSucc := sub_nonneg.mpr
      (overlap_monotone m r (add_le_add_right
        (mul_le_mul_of_nonneg_left (hcut i) (sub_nonneg.mpr hab)) a))
    have hAbs (i : Fin n) := abs_of_nonneg (hf i)
    simpa only [hAbs, abs_of_nonneg (sub_nonneg.mpr (overlap_monotone m r hab))] using ht
  · have hf (i : Fin n) : f i.succ - f i.castSucc ≤ 0 := sub_nonpos.mpr
      (overlap_monotone m r (add_le_add_right
        (mul_le_mul_of_nonpos_left (hcut i) (sub_nonpos.mpr hba)) a))
    have hAbs (i : Fin n) := abs_of_nonpos (hf i)
    simp only [hAbs, abs_of_nonpos (sub_nonpos.mpr (overlap_monotone m r hba)),
      Finset.sum_neg_distrib, ht]

/-- Exact signed perturbation on an individual path. The reward differences
may have either sign and depend on the row. -/
theorem score_column_difference {n : ℕ} (m r : ℕ) (hr : r < 3*m)
    (X Y : Fin n → ℕ → ℝ) (hcol : ∀ i k, k < 3*m → k ≠ r → X i k = Y i k)
    (a b : ℝ) (s : Fin (n+1) → unitInterval) :
    score (row m X) a b s - score (row m Y) a b s =
      (∑ i : Fin n, (X i r - Y i r) * (overlap m r (cutTime a b (s i.succ)) -
        overlap m r (cutTime a b (s i.castSucc)))) / Real.sqrt m := by
  unfold score
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [row_increment_difference]
  congr 1
  apply Finset.sum_eq_single r
  · intro k hk hkr
    simp [hcol i k (Finset.mem_range.mp hk) hkr]
  · exact fun h => (h (Finset.mem_range.mpr hr)).elim

/-- Changing any number of rows in one column costs one maximum reward
change times the traversed fraction, on every admissible path. -/
theorem score_column_bound {n : ℕ} (m r : ℕ) (hr : r < 3*m)
    (X Y : Fin n → ℕ → ℝ) (hcol : ∀ i k, k < 3*m → k ≠ r → X i k = Y i k)
    (B : ℝ) (hB : ∀ i, |X i r - Y i r| ≤ B) (a b : ℝ)
    {s : Fin (n+1) → unitInterval} (hs : s ∈ cuts n) :
    |score (row m X) a b s - score (row m Y) a b s| ≤
      B * |overlap m r b - overlap m r a| / Real.sqrt m := by
  rw [score_column_difference m r hr X Y hcol a b s, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _), ← column_total_overlap m r a b hs, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB i) (abs_nonneg _)

/-- Maximizing over the same path simplex preserves the endpoint-dependent bound. -/
theorem passage_column_bound {n : ℕ} (hn : 0 < n) (m r : ℕ) (hr : r < 3*m)
    (X Y : Fin n → ℕ → ℝ) (hcol : ∀ i k, k < 3*m → k ≠ r → X i k = Y i k)
    (B : ℝ) (hB : ∀ i, |X i r - Y i r| ≤ B) (a b : ℝ) :
    |passage (row m X) a b - passage (row m Y) a b| ≤
      B * |overlap m r b - overlap m r a| / Real.sqrt m := by
  obtain ⟨s, hs, hX, hXs⟩ := exists_max_score hn (row m X) (continuous_row m X) a b
  obtain ⟨t, ht, hY, hYt⟩ := exists_max_score hn (row m Y) (continuous_row m Y) a b
  rw [hX, hY, abs_le]
  have h1 := (abs_le.mp (score_column_bound m r hr X Y hcol B hB a b hs)).2
  have h2 := (abs_le.mp (score_column_bound m r hr X Y hcol B hB a b ht)).1
  constructor <;> linarith only [h1, h2, hXs t ht, hYt s hs]

/-- Compact sup-norm sensitivity to a column, independent of the number of rows changed. -/
theorem endpointField_column_dist_le (K : Set (ℝ × ℝ)) [CompactSpace K]
    {n : ℕ} (hn : 0 < n) (m r : ℕ) (hr : r < 3*m)
    (X Y : Fin n → ℕ → ℝ) (hcol : ∀ i k, k < 3*m → k ≠ r → X i k = Y i k)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ i, |X i r - Y i r| ≤ B) :
    dist (endpointField K m X) (endpointField K m Y) ≤
      (n : ℝ)^(1/6 : ℝ) * (B / Real.sqrt m) := by
  have hn0 : 0 ≤ (n : ℝ)^(1/6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply (ContinuousMap.dist_le (by positivity)).2
  intro z
  rw [Real.dist_eq]
  change |(n : ℝ)^(1/6 : ℝ) * (_ - _ - _) - (n : ℝ)^(1/6 : ℝ) * (_ - _ - _)| ≤ _
  rw [← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hn0]
  apply mul_le_mul_of_nonneg_left _ hn0
  apply (passage_column_bound hn m r hr X Y hcol B hB _ _).trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_of_le_one_right hB0
  have ha := overlap_mem m r (SharedArray.left n z.1.1)
  have hb := overlap_mem m r (SharedArray.right n z.1.2)
  exact abs_le.mpr ⟨by linarith [ha.2,hb.1], by linarith [ha.1,hb.2]⟩

end RiemannResearch.Analysis.PrimePhasePassage.Cells
