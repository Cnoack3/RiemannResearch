import RiemannResearch.Analysis.SharedPrimeArrayBounds

/-!
# Sensitivity of the prime passage field to its individual cells

The actual occurrence and the Haar comparison use the same deterministic map
from mesh increments to a compact endpoint field. This file bounds a change
of that map by the sum of the changes of the individual cells, each at its
mesh scale. The bound also applies to a change in just one angle. The
growing-torus smoothing argument is described in `RH/PrimePhasePassageAirySheet.md`.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimePhasePassage.Cells

/-- Fraction of cell r already traversed at time x on the physical clock. -/
def overlap (m r : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 ((m : ℝ) * (x + 1) - r))

theorem overlap_mem (m r : ℕ) (x : ℝ) : overlap m r x ∈ Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Rows are indexed in the order travelled by a path. -/
def row {n : ℕ} (m : ℕ) (X : Fin n → ℕ → ℝ) (j : Fin n) (x : ℝ) : ℝ :=
  (∑ r ∈ Finset.range (3*m), X j r * overlap m r x) / Real.sqrt m

theorem continuous_row {n : ℕ} (m : ℕ) (X : Fin n → ℕ → ℝ) (j : Fin n) :
    Continuous (row m X j) := by
  unfold row overlap
  fun_prop

theorem row_increment_difference {n : ℕ} (m : ℕ) (X Y : Fin n → ℕ → ℝ)
    (j : Fin n) (u v : ℝ) :
    (row m X j v - row m X j u) - (row m Y j v - row m Y j u) =
      (∑ r ∈ Finset.range (3*m), (X j r - Y j r) * (overlap m r v - overlap m r u)) /
        Real.sqrt m := by
  unfold row
  simp only [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem row_increment_abs_le {n : ℕ} (m : ℕ) (X Y : Fin n → ℕ → ℝ)
    (j : Fin n) (u v : ℝ) :
    |(row m X j v - row m X j u) - (row m Y j v - row m Y j u)| ≤
      (∑ r ∈ Finset.range (3*m), |X j r-Y j r|) / Real.sqrt m := by
  rw [row_increment_difference, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  have hv := overlap_mem m r v
  have hu := overlap_mem m r u
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [hv.1, hu.2], by linarith [hv.2, hu.1]⟩

/-- One path traverses at most a whole cell. This estimate is uniform in
the endpoints, including reversed and coincident endpoints. -/
theorem passage_cells_bound {n : ℕ} (hn : 0 < n) (m : ℕ) (X Y : Fin n → ℕ → ℝ)
    (a b : ℝ) :
    |passage (row m X) a b - passage (row m Y) a b| ≤
      (∑ j, ∑ r ∈ Finset.range (3*m), |X j r-Y j r|) / Real.sqrt m := by
  have hscore (t : Fin (n+1) → unitInterval) :
      |score (row m X) a b t - score (row m Y) a b t| ≤
        (∑ j, ∑ r ∈ Finset.range (3*m), |X j r-Y j r|) / Real.sqrt m := by
    unfold score
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => row_increment_abs_le m X Y j _ _)
  obtain ⟨s, hs, hX, hXs⟩ := exists_max_score hn (row m X) (continuous_row m X) a b
  obtain ⟨t, ht, hY, hYt⟩ := exists_max_score hn (row m Y) (continuous_row m Y) a b
  rw [hX, hY, abs_le]
  constructor <;> linarith [(abs_le.mp (hscore s)).2, (abs_le.mp (hscore t)).1, hXs t ht, hYt s hs]

/-- The centered endpoint field formed from a numerical array in path order. -/
def endpointField (K : Set (ℝ × ℝ)) {n : ℕ} (m : ℕ) (X : Fin n → ℕ → ℝ) : C(K, ℝ) :=
  ⟨fun z => (n : ℝ)^(1/6 : ℝ) *
    (passage (row m X) (SharedArray.left n z.1.1) (SharedArray.right n z.1.2) -
      2 * Real.sqrt n - 2 * (z.1.2-z.1.1) * (n : ℝ)^(1/6 : ℝ)),
    by
      have h := continuous_passage (X := K) (fun _ => row m X)
        (fun j => (continuous_row m X j).comp continuous_snd)
        (fun z => SharedArray.left n z.1.1) (fun z => SharedArray.right n z.1.2)
        (by unfold SharedArray.left; fun_prop) (by unfold SharedArray.right; fun_prop)
      exact continuous_const.mul ((h.sub continuous_const).sub (by fun_prop))⟩

theorem endpointField_actual (K : Set (ℝ × ℝ)) (n m : ℕ) (γ : ℝ) (order : RowOrder) :
    endpointField K m (fun j : Fin n => fun r => primeStep m (order.index j) r γ) =
      restrictedField K n m γ order := by
  ext z
  rfl

/-- Summing the separate cell sensitivities yields the torus Lipschitz bound. -/
theorem endpointField_dist_le (K : Set (ℝ × ℝ)) [CompactSpace K] {n : ℕ} (hn : 0 < n)
    (m : ℕ) (X Y : Fin n → ℕ → ℝ) :
    dist (endpointField K m X) (endpointField K m Y) ≤
      (n : ℝ)^(1/6 : ℝ) * ((∑ j, ∑ r ∈ Finset.range (3*m), |X j r-Y j r|) / Real.sqrt m) := by
  have hpos : 0 ≤ (n : ℝ)^(1/6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply (ContinuousMap.dist_le (by positivity)).2
  intro z
  rw [Real.dist_eq]
  change |(n : ℝ)^(1/6 : ℝ) * (_ - _ - _) - (n : ℝ)^(1/6 : ℝ) * (_ - _ - _)| ≤ _
  rw [← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, abs_mul,
    abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left (passage_cells_bound hn m X Y _ _) hpos

end RiemannResearch.Analysis.PrimePhasePassage.Cells
