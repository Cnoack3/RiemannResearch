import RiemannResearch.Analysis.PrimePassageCellSensitivity
import RiemannResearch.Analysis.ActualConsecutiveOrdinates
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Edge error when successive prime rows use successive actual zeros

Source: the consecutive-ordinate comparison for the common-clock construction
in `RH/PrimePhasePassageAirySheet.md`. Rows traverse one partition of the
physical clock. The path length therefore occurs once in the error.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators

namespace RiemannResearch.Analysis.PrimePhasePassage.Chronological
open ActualZeroOrdinate ActualInfinitePrimeTorus SharedArray

/-- The height is attached to the physical prime row, before traversal order is applied. -/
def field (K : Set (ℝ × ℝ)) (order : RowOrder) (n m : ℕ) (u : Fin n → ℝ) : C(K, ℝ) :=
  Cells.endpointField K m (fun j : Fin n => fun r => primeStep m (order.index j) r (u (order.index j)))

theorem constant_field (K : Set (ℝ × ℝ)) (order : RowOrder) (n m : ℕ) (t : ℝ) :
    field K order n m (fun _ => t) = restrictedField K n m t order :=
  Cells.endpointField_actual K n m t order

private theorem increment_le {n : ℕ} (m : ℕ) (X Y : Fin n → ℕ → ℝ)
    (j : Fin n) {a b D : ℝ} (hab : a ≤ b) (hD : 0 ≤ D)
    (hxy : ∀ r < 3*m, |X j r - Y j r| ≤ D) :
    |(Cells.row m X j b - Cells.row m X j a) - (Cells.row m Y j b - Cells.row m Y j a)| ≤
      Real.sqrt m * D * (b-a) := by
  let u := (m : ℝ)*(a+1)
  let z := (m : ℝ)*(b+1)
  have huz : u ≤ z := by dsimp [u,z]; gcongr
  have hov (r : ℕ) : 0 ≤ Cells.overlap m r b - Cells.overlap m r a := by
    apply sub_nonneg.mpr
    change max 0 (min 1 (u-r)) ≤ max 0 (min 1 (z-r))
    gcongr
  have hm : (∑ r ∈ Finset.range (3*m), (Cells.overlap m r b - Cells.overlap m r a)) ≤
      (m:ℝ)*(b-a) := by
    calc
      _ ≤ z-u := sum_clipped_increment_le _ huz
      _ = _ := by dsimp [z,u]; ring
  rw [Cells.row_increment_difference, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · simp
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hp))).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ Finset.range (3*m), D * (Cells.overlap m r b - Cells.overlap m r a) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [abs_mul, abs_of_nonneg (hov r)]
      exact mul_le_mul_of_nonneg_right (hxy r (Finset.mem_range.mp hr)) (hov r)
    _ ≤ D * ((m:ℝ)*(b-a)) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hm hD
    _ = _ := by linear_combination (D*(b-a)) * (Real.sq_sqrt (Nat.cast_nonneg m)).symm

/-- The error per unit of physical time, after edge normalization. -/
def edgeSpeed (n m : ℕ) (H : ℝ) :=
  3 * (n:ℝ)^(1/6:ℝ) * Real.sqrt m * Real.sqrt 2 * H

theorem edgeSpeed_nonneg (n m : ℕ) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ edgeSpeed n m H := by
  unfold edgeSpeed
  positivity

/-- Sharp in the row count: the duration is at most three regardless of how many
ordered row segments are used. H may be the actual maximum prime logarithm. -/
theorem field_dist_le (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder)
    {n m : ℕ} (hn : 0 < n) (u v : Fin n → ℝ) {H δ : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hlog : ∀ j : Fin n, ∀ r < 3*m, logCell m j r ≤ H)
    (hheight : ∀ j, |u j - v j| ≤ δ)
    (hclock : ∀ z : K, left n z.val.1 ≤ right n z.val.2 ∧ right n z.val.2 - left n z.val.1 ≤ 3) :
    dist (field K order n m u) (field K order n m v) ≤ edgeSpeed n m H * δ := by
  let X := fun j : Fin n => fun r => primeStep m (order.index j) r (u (order.index j))
  let Y := fun j : Fin n => fun r => primeStep m (order.index j) r (v (order.index j))
  let D := Real.sqrt 2 * (δ * H)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd (j : Fin n) (r : ℕ) (hr : r < 3*m) : |X j r-Y j r| ≤ D := by
    let i := order.index j
    let l := logCell m i r
    have hl : 0 ≤ l := Real.log_nonneg (by exact_mod_cast (orderedPrime _).property.one_le)
    change |Real.sqrt 2 * Real.cos (u i * l) - Real.sqrt 2 * Real.cos (v i * l)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ |u i*l-v i*l| := Real.abs_cos_sub_cos_le _ _
      _ = |u i-v i| * l := by rw [← sub_mul, abs_mul, abs_of_nonneg hl]
      _ ≤ δ * H := mul_le_mul (hheight i) (hlog i r hr) hl hδ
  have hpow := Real.rpow_nonneg (Nat.cast_nonneg n) (1/6:ℝ)
  apply (ContinuousMap.dist_le (mul_nonneg (edgeSpeed_nonneg n m hH) hδ)).2
  intro z
  have hc := hclock z
  have hp := passage_stability_of_increment_bound hn (Cells.row m X) (Cells.row m Y)
    (Cells.continuous_row m X) (Cells.continuous_row m Y) hc.1
    (fun i a b _ hab _ => increment_le m X Y i hab hD (hd i))
  rw [Real.dist_eq]
  change |(n:ℝ)^(1/6:ℝ) * (_-_-_) - (n:ℝ)^(1/6:ℝ) * (_-_-_)| ≤ _
  rw [← mul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hpow]
  calc
    _ ≤ (n:ℝ)^(1/6:ℝ) * (Real.sqrt m * D * (right n z.val.2 - left n z.val.1)) :=
      mul_le_mul_of_nonneg_left hp hpow
    _ ≤ (n:ℝ)^(1/6:ℝ) * (Real.sqrt m * D * 3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc.2 (mul_nonneg (Real.sqrt_nonneg _) hD)) hpow
    _ = _ := by dsimp [edgeSpeed,D]; ring

/-- Genuine consecutive rows whenever the last index is below the cutoff count. -/
def actualField (K : Set (ℝ × ℝ)) (order : RowOrder) (T : ℝ) (j : ℕ) : C(K,ℝ) :=
  field K order (rows T) (mesh T) (fun i => cutoffOrdinate T (j+i.val))

def anchorField (K : Set (ℝ × ℝ)) (order : RowOrder) (T : ℝ) (j : ℕ) : C(K,ℝ) :=
  restrictedField K (rows T) (mesh T) (cutoffOrdinate T j) order

/-- The number of starts for which the complete prime array uses true zero occurrences. -/
def starts (T : ℝ) := Ncount 0 T - (rows T - 1)

theorem actual_dist_le (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder)
    (T : ℝ) (hn : 0 < rows T) {H : ℝ} (hH : 0 ≤ H)
    (hlog : ∀ i : Fin (rows T), ∀ r < 3*mesh T, logCell (mesh T) i r ≤ H)
    (hclock : ∀ z : K, left (rows T) z.val.1 ≤ right (rows T) z.val.2 ∧
      right (rows T) z.val.2 - left (rows T) z.val.1 ≤ 3) (j : ℕ) :
    dist (actualField K order T j) (anchorField K order T j) ≤
      edgeSpeed (rows T) (mesh T) H * (cutoffOrdinate T (j+(rows T-1))-cutoffOrdinate T j) := by
  rw [anchorField, ← constant_field]
  apply field_dist_le K order hn _ _ hH (sub_nonneg.mpr (cutoffOrdinate_monotone T (Nat.le_add_right ..)))
    hlog _ hclock
  intro i
  rw [abs_of_nonneg (sub_nonneg.mpr (cutoffOrdinate_monotone T (Nat.le_add_right ..)))]
  exact sub_le_sub_right (cutoffOrdinate_monotone T (Nat.add_le_add_left (by omega : i.val ≤ rows T-1) j)) _

/-- Mean bound with the exact number of admissible anchors in the denominator. -/
theorem valid_mean_error_le (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder)
    (T : ℝ) (hT : 0 ≤ T) (hn : 0 < rows T) {H : ℝ} (hH : 0 ≤ H)
    (hlog : ∀ i : Fin (rows T), ∀ r < 3*mesh T, logCell (mesh T) i r ≤ H)
    (hclock : ∀ z : K, left (rows T) z.val.1 ≤ right (rows T) z.val.2 ∧
      right (rows T) z.val.2 - left (rows T) z.val.1 ≤ 3) :
    (∑ j ∈ Finset.range (starts T), dist (actualField K order T j) (anchorField K order T j)) / (starts T : ℝ) ≤
      edgeSpeed (rows T) (mesh T) H * ((rows T-1:ℕ):ℝ) * T / (starts T : ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h0 : 0 ≤ cutoffOrdinate T 0 := by
    by_cases h : 0 < Ncount 0 T
    · exact (cutoffOrdinate_bounds h).1.le
    · rw [cutoffOrdinate_of_count_le (by omega)]; exact hT
  have hs := OrdinateLagPhase.lag_gap_sum_le _ (cutoffOrdinate_monotone T) (starts T) (rows T-1)
  have he := cutoffOrdinate_le T (starts T+(rows T-1))
  calc
    _ ≤ ∑ j ∈ Finset.range (starts T), edgeSpeed (rows T) (mesh T) H *
          (cutoffOrdinate T (j+(rows T-1))-cutoffOrdinate T j) :=
      Finset.sum_le_sum fun j _ => actual_dist_le K order T hn hH hlog hclock j
    _ = edgeSpeed (rows T) (mesh T) H * ∑ j ∈ Finset.range (starts T),
          (cutoffOrdinate T (j+(rows T-1))-cutoffOrdinate T j) := by rw [Finset.mul_sum]
    _ ≤ edgeSpeed (rows T) (mesh T) H * (((rows T-1:ℕ):ℝ)*T) := by
      have hb : cutoffOrdinate T (starts T + (rows T-1)) - cutoffOrdinate T 0 ≤ T := by linarith
      exact mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
        (edgeSpeed_nonneg _ _ hH)
    _ = _ := by ring

/-- Changing the single anchor by one label uses one boundary span, even
when the prime array has many rows. The same cutoff convention is used at
the final label as in the chronological comparison. -/
theorem valid_mean_reanchor_le (K : Set (ℝ × ℝ)) [CompactSpace K] (order : RowOrder)
    (T : ℝ) (hT : 0 ≤ T) (hn : 0 < rows T) {H : ℝ} (hH : 0 ≤ H)
    (hlog : ∀ i : Fin (rows T), ∀ r < 3*mesh T, logCell (mesh T) i r ≤ H)
    (hclock : ∀ z : K, left (rows T) z.val.1 ≤ right (rows T) z.val.2 ∧
      right (rows T) z.val.2 - left (rows T) z.val.1 ≤ 3) :
    (∑ j ∈ Finset.range (starts T), dist (anchorField K order T (j+1)) (anchorField K order T j)) /
      (starts T : ℝ) ≤ edgeSpeed (rows T) (mesh T) H * T / (starts T : ℝ) := by
  let γ := cutoffOrdinate T
  have hmono : Monotone γ := cutoffOrdinate_monotone T
  have hzero : 0 ≤ γ 0 := by
    by_cases hN : 0 < Ncount 0 T
    · exact (cutoffOrdinate_bounds hN).1.le
    · change 0 ≤ cutoffOrdinate T 0
      rw [cutoffOrdinate_of_count_le (by omega)]
      exact hT
  have hsum := OrdinateLagPhase.lag_gap_sum_identity γ (starts T) 1
  simp only [Finset.sum_range_one,Nat.add_zero] at hsum
  have hspan : γ (starts T) - γ 0 ≤ T := by
    have := cutoffOrdinate_le T (starts T)
    dsimp [γ] at *
    linarith
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.range (starts T), edgeSpeed (rows T) (mesh T) H * (γ (j+1)-γ j) := by
      apply Finset.sum_le_sum
      intro j _
      have hd := sub_nonneg.mpr (hmono (Nat.le_succ j))
      simp only [anchorField, ← constant_field]
      apply field_dist_le K order hn _ _ hH hd hlog _ hclock
      intro i
      exact (abs_of_nonneg hd).le
    _ = edgeSpeed (rows T) (mesh T) H * (γ (starts T)-γ 0) := by rw [← Finset.mul_sum, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hspan (edgeSpeed_nonneg _ _ hH)

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.Chronological.valid_mean_reanchor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms valid_mean_reanchor_le

end RiemannResearch.Analysis.PrimePhasePassage.Chronological
