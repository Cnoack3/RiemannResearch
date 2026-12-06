import RiemannResearch.Analysis.CellOccupancyOverlap
import RiemannResearch.Analysis.MontgomeryLocalMass
import RiemannResearch.Analysis.DyadicSparseContourBound
import RiemannResearch.Analysis.FejerFrequencyGrid

/-! # Positive-width Fejér bounds on the signed dyadic contour

The kernel is evaluated on every actual occurrence rank, including distinct
ranks of equal height. Removing each self term before majorizing the box
preserves the exact diagonal at one. The remaining Fourier upper estimate
must hold eventually in height at a bandwidth fixed in unfolded units.
-/
noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.DyadicGapVarianceDuality
open ActualZeroOrdinate DyadicPrimeGapZeroMode OrdinateCollisionCertificate

/-- The triangular-band Fourier energy per occurrence in unfolded units. -/
def unfoldedBandMean (T B : ℝ) : ℝ :=
  triangularBandEnergy (fun i : ↥(ranks T) => scale T * blockRankHeight T i) B /
    ((ranks T).card : ℝ)

/-- An exact expansion of the normalized Fourier energy into its diagonal
and the off-diagonal sinc-squared sum. The physical frequency bandwidth is
B times the dyadic unfolding scale. -/
theorem unfoldedBandMean_eq {T B : ℝ} (hB : 0 < B) (hn : (ranks T).Nonempty) :
    unfoldedBandMean T B = 1 +
      (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, sincSquared B
        (scale T * cutoffOrdinate (2*T) i - scale T * cutoffOrdinate (2*T) j)) /
          ((ranks T).card : ℝ) := by
  classical
  let X (i : ℕ) := scale T * cutoffOrdinate (2 * T) i
  let K (i j : ℕ) := sincSquared B (X i - X j)
  have lift (f : ℕ → ℝ) : (∑ i : ↥(ranks T), f i.val) = ∑ i ∈ ranks T, f i :=
    Finset.sum_attach _ _
  have hsum : (∑ i : ↥(ranks T), ∑ j : ↥(ranks T), K i.val j.val) =
      ∑ i ∈ ranks T, ∑ j ∈ ranks T, K i j := by
    calc
      _ = ∑ i : ↥(ranks T), ∑ j ∈ ranks T, K i.val j :=
        Finset.sum_congr rfl fun i _ => lift (K i.val)
      _ = _ := lift (fun i => ∑ j ∈ ranks T, K i j)
  have hs : (∑ i ∈ ranks T, ∑ j ∈ ranks T, K i j) =
      (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, K i j) + ((ranks T).card : ℝ) := by
    calc
      _ = ∑ i ∈ ranks T, ((∑ j ∈ (ranks T).erase i, K i j) + 1) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simpa only [K,sub_self,sincSquared_zero] using
          (Finset.sum_erase_add (ranks T) (K i) hi).symm
      _ = _ := by simp [Finset.sum_add_distrib]
  have hD : ((ranks T).card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  rw [unfoldedBandMean,triangularBandEnergy_eq_sincEnergy _ hB]
  change (∑ i : ↥(ranks T), ∑ j : ↥(ranks T), K i.val j.val) / _ = _
  rw [hsum,hs,add_div,div_self hD,add_comm] <;> rfl

/-- Finite positive-radius comparison. The loss multiplies only the
factorial count, leaving the self contribution at exactly one. -/
theorem closedBox_le_unfoldedBandExcess {T B r : ℝ} (hB : 0 < B)
    (hn : (ranks T).Nonempty) :
    (1 - (B * r)^2 / 12) * actualIntervalMean T (-r) r ≤ unfoldedBandMean T B - 1 := by
  classical
  let X (i : ℕ) := scale T * cutoffOrdinate (2 * T) i
  let K (i j : ℕ) := sincSquared B (X i - X j)
  have point (i j : ℕ) : (1 - (B * r)^2 / 12) * weight T (-r) r i j ≤ K i j := by
    unfold weight
    split_ifs with h
    · rw [mul_one]
      have hneg : X i - X j = -(scale T * (cutoffOrdinate (2*T) j - cutoffOrdinate (2*T) i)) := by
        dsimp [X]
        ring
      have hab : |B * (X i - X j) / 2| ≤ B * r / 2 := by
        rw [abs_div, abs_mul, abs_of_pos hB, hneg,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mpr h) hB.le)
          (by norm_num)
      have hh := sq_le_sq' (abs_le.mp hab).1 (abs_le.mp hab).2
      have hf := FejerFrequencyGrid.sinc_sq_complement_le (B * (X i-X j)/2)
      change _ ≤ Real.sinc (B * (X i-X j)/2) ^ 2
      nlinarith only [hh,hf]
    · rw [mul_zero]
      exact sincSquared_nonneg _ _
  have hsum := Finset.sum_le_sum (s := ranks T) (fun i _ =>
    Finset.sum_le_sum (s := (ranks T).erase i) (fun j _ => point i j))
  rw [unfoldedBandMean_eq hB hn]
  unfold actualIntervalMean
  change (1 - (B * r)^2 / 12) * ((∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i,
      weight T (-r) r i j) / ((ranks T).card : ℝ)) ≤ 1 +
      (∑ i ∈ ranks T, ∑ j ∈ (ranks T).erase i, K i j) / ((ranks T).card : ℝ) - 1
  rw [← mul_div_assoc,Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  simpa only [add_sub_cancel_left] using
    (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (ranks T).card : (0:ℝ) ≤ _))

/-- The same upper bound for the unrounded signed cutoff-two mean, retaining
the omitted Euler correction with its finite sign. -/
theorem cutoffTwo_box_le_unfoldedBandExcess {T B r : ℝ} (ht : 2 * Real.pi < T)
    (hB : 0 < B) (hr : 0 ≤ r) (hn : (signedRanks T).Nonempty) :
    (1 - (B*r)^2 / 12) *
      (truncatedIntervalMean 2 T (-r) r - cutoffTwoTail T (-r) r) ≤ unfoldedBandMean T B - 1 := by
  have h := closedBox_le_unfoldedBandExcess (r := r) hB (signedRanks_eq T ▸ hn)
  have hl : -r ≤ r := by linarith
  rw [cutoffTwo_edge_split ht hl hn]
  rw [actual_zeroMode_edge_split ht hl hn] at h
  simpa only [add_sub_cancel_right] using h

/-- Sufficient microscopic frequency estimate. Each tolerance requires just
one bandwidth fixed before the height tends to infinity. -/
theorem sparseVarianceUpper_of_fixed_band_excess
    (h : ∀ e : ℝ, 0 < e → ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
      unfoldedBandMean T B ≤ 1 + e) : SparseVarianceUpper := by
  apply sparseVarianceUpper_iff_closed_boxes.mpr
  intro c hc
  obtain ⟨B,hB,hup⟩ := h (c/2) (half_pos hc)
  refine ⟨1/B,by positivity,?_⟩
  filter_upwards [hup,eventually_anchor_nonempty] with T hT hn
  have hbox := closedBox_le_unfoldedBandExcess (r := 1/B) hB (signedRanks_eq T ▸ hn)
  rw [show B * (1/B) = 1 by field_simp [hB.ne']] at hbox
  change actualIntervalMean T (-(1/B)) (1/B) ≤ c
  linarith only [hbox,hT,hc]

/-- Conditional horizontal conclusion, with exactly the dyadic fixed-width
quantifiers and no additive loss in the diagonal. -/
theorem horizontal_upper_of_fixed_band_excess
    (h : ∀ e : ℝ, 0 < e → ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
      unfoldedBandMean T B ≤ 1 + e) :
    ∀ η : ℝ, 0 < η → ∀ J : ℕ, ∃ j ≥ J, ∀ᶠ T : ℝ in atTop,
      horizontalMean T (-((1/2:ℝ)^j)) ((1/2:ℝ)^j) ≤ 1 + η :=
  sparseVarianceUpper_iff_horizontal.mp (sparseVarianceUpper_of_fixed_band_excess h)

open GaussianCellGeometry MontgomeryLocalMass MontgomeryPoisson

private theorem sinc_box_cauchy {U : ℝ} (hU : 0 < U) (d : ℝ) :
    sincSquared U d ≤ (if |d| ≤ 1 then 1 else 0) + (5/U^2) * cauchyWeight d := by
  by_cases h : |d| ≤ 1
  · rw [if_pos h]
    have hk := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (U*d/2)) 2
    rw [sq_abs,one_pow] at hk
    have hp := mul_nonneg (show 0 ≤ 5 / U ^ 2 by positivity) (cauchyWeight_nonneg d)
    exact hk.trans (by linarith)
  · rw [if_neg h,zero_add]
    have hab : 1 < |d| := lt_of_not_ge h
    have hd : d ≠ 0 := by intro he; norm_num [he] at hab
    have hu : U * d / 2 ≠ 0 := div_ne_zero (mul_ne_zero hU.ne' hd) (by norm_num)
    have hds : 1 ≤ d^2 := by
      simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one hab.le 2
    have hb := sq_le_sq' (Real.neg_one_le_sin (U*d/2)) (Real.sin_le_one _)
    have hmul : sincSquared U d * (U*d/2)^2 ≤ 1 := by
      rw [sincSquared, Real.sinc_of_ne_zero hu, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hu)]
      simpa only [one_pow] using hb
    calc
      _ ≤ 4 / (U^2 * d^2) := by
        apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hU) (sq_pos_of_ne_zero hd))).mpr
        linarith only [hmul]
      _ ≤ _ := by
        rw [cauchyWeight,div_mul_div_comm]
        apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hU) (sq_pos_of_ne_zero hd))
          (mul_pos (sq_pos_of_pos hU) (by positivity))).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hds (sq_nonneg U)]

/-- On rescaled coordinates, one unit box controls the long sinc tails.
Grouping into integer cells costs only the squared occupancies, themselves
bounded by the full number of pairs in the box. -/
theorem sinc_pair_sum_le_closed_box {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    {U : ℝ} (hU : 0 < U) :
    (∑ i ∈ s, ∑ j ∈ s, sincSquared U (y i-y j)) ≤
      (1+160/U^2) * (∑ i ∈ s, ∑ j ∈ s, if |y i-y j| ≤ 1 then (1 : ℝ) else 0) := by
  classical
  let cell := fun i => Int.floor (y i)
  let K := fun a b : ℤ => inverseSquareEnvelope (a-b)
  let box := fun i j => if |y i-y j| ≤ 1 then (1 : ℝ) else 0
  let S := ∑ i ∈ s, ∑ j ∈ s, box i j
  have hocc : (∑ a ∈ s.image cell, occupancy s cell a ^ 2) ≤ S := by
    rw [square_occupancy_eq_same_cell_pairs]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    by_cases he : cell i = cell j
    · have hd := abs_sub_lt_one_of_floor_eq he
      simp [he,box,hd.le]
    · simp only [if_neg he]
      dsimp [box]
      split <;> norm_num
  have hK : (∑ i ∈ s, ∑ j ∈ s, K (cell i) (cell j)) ≤ 32*S := by
    rw [pair_sum_by_cells]
    apply le_trans _ (mul_le_mul_of_nonneg_left hocc (by norm_num : (0:ℝ) ≤ 32))
    apply MarkedFourierTail.symmetric_kernel_quadratic_le_row_bound
    · intro a _ b _
      exact inverseSquareEnvelope_nonneg _
    · intro a _ b _
      dsimp [K,inverseSquareEnvelope]
      rw [show a-b = -(b-a) by ring,Int.natAbs_neg]
    · intro a _
      exact inverseSquareEnvelope_row_le _ _
  have ht (i j : ι) : sincSquared U (y i-y j) ≤ box i j + 5/U^2 * K (cell i) (cell j) := by
    exact (sinc_box_cauchy hU _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (cauchyWeight_le_cell_envelope (y i) (y j)) (by positivity)))
  have hsum := Finset.sum_le_sum (s := s) (fun i _ =>
    Finset.sum_le_sum (s := s) (fun j _ => ht i j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  change (∑ i ∈ s, ∑ j ∈ s, sincSquared U (y i-y j)) ≤ (1+160/U^2)*S
  calc
    _ ≤ S + 5/U^2 * (∑ i ∈ s, ∑ j ∈ s, K (cell i) (cell j)) := hsum
    _ ≤ S + 5/U^2 * (32*S) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hK (by positivity))
    _ = _ := by ring

private theorem full_sum_diagonal {s : Finset ℕ} (g : ℕ → ℕ → ℝ) (hg : ∀ i, g i i = 1) :
    (∑ i ∈ s, ∑ j ∈ s, g i j) =
      (∑ i ∈ s, ∑ j ∈ s.erase i, g i j) + (s.card : ℝ) := by
  calc
    _ = ∑ i ∈ s, ((∑ j ∈ s.erase i, g i j) + 1) := by
      exact Finset.sum_congr rfl fun i hi => by
        simpa only [hg i] using (Finset.sum_erase_add s (g i) hi).symm
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Reverse finite comparison, uniform in height, with all distant pairs
included. The additive loss tends to zero as B tends to infinity at fixed r. -/
theorem unfoldedBandMean_le_closed_box {T B r : ℝ} (hB : 0 < B) (hr : 0 < r)
    (hn : (ranks T).Nonempty) :
    unfoldedBandMean T B ≤ (1+160/(B*r)^2) * (1+actualIntervalMean T (-r) r) := by
  classical
  let x := fun i : ℕ => scale T * cutoffOrdinate (2*T) i
  let y := fun i => x i / r
  let K := fun i j => sincSquared B (x i-x j)
  have he (i j : ℕ) : sincSquared (B*r) (y i-y j) = K i j := by
    change Real.sinc ((B*r)*(x i/r-x j/r)/2)^2 = Real.sinc (B*(x i-x j)/2)^2
    rw [show (B*r)*(x i/r-x j/r)/2 = B*(x i-x j)/2 by field_simp [hr.ne'] <;> ring]
  have hw (i j : ℕ) : (if |y i-y j| ≤ 1 then (1:ℝ) else 0) = weight T (-r) r i j := by
    unfold weight
    have hdist : y i-y j = -(scale T * (cutoffOrdinate (2*T) j-cutoffOrdinate (2*T) i)) / r := by
      dsimp [y,x]
      ring
    simp only [hdist,abs_div,abs_neg,abs_of_pos hr, div_le_one hr,abs_le]
  have h := sinc_pair_sum_le_closed_box (ranks T) y (mul_pos hB hr)
  simp_rw [he,hw] at h
  rw [full_sum_diagonal K (fun i => by simp [K]),
    full_sum_diagonal (weight T (-r) r)
      (fun i => by simp [weight,hr.le])] at h
  have hD : 0 < ((ranks T).card : ℝ) := by exact_mod_cast hn.card_pos
  have hdiv := div_le_div_of_nonneg_right h hD.le
  rw [add_div,div_self hD.ne',mul_div_assoc,add_div,div_self hD.ne'] at hdiv
  rw [unfoldedBandMean_eq hB hn]
  unfold actualIntervalMean
  simpa only [K,x,add_comm (1:ℝ)] using hdiv

/-- Fejér saturation at one fixed bandwidth per tolerance is equivalent to
the sparse variance upper bound. No choice of bandwidth may depend on T. -/
theorem sparseVarianceUpper_iff_fixed_band_excess :
    SparseVarianceUpper ↔ ∀ e : ℝ, 0 < e → ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop,
      unfoldedBandMean T B ≤ 1 + e := by
  refine ⟨?_,sparseVarianceUpper_of_fixed_band_excess⟩
  intro H e he
  obtain ⟨r,hr,ha⟩ := sparseVarianceUpper_iff_closed_boxes.mp H (e/2) (half_pos he)
  let U := Real.sqrt (320 * (1+e/2) / e)
  have hU : 0 < U := Real.sqrt_pos.mpr (by positivity)
  have hU2 : U^2 = 320*(1+e/2)/e := Real.sq_sqrt (by positivity)
  refine ⟨U/r,div_pos hU hr,?_⟩
  filter_upwards [ha,eventually_anchor_nonempty] with T ht hn
  have hb := unfoldedBandMean_le_closed_box (T := T) (div_pos hU hr) hr (signedRanks_eq T ▸ hn)
  rw [div_mul_cancel₀ U hr.ne'] at hb
  apply hb.trans
  calc
    _ ≤ (1+160/U^2) * (1+e/2) := mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (by positivity)
    _ = 1+e := by
      rw [hU2]
      field_simp [he.ne',show 1+e/2 ≠ 0 by positivity]
      <;> ring

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.cutoffTwo_box_le_unfoldedBandExcess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cutoffTwo_box_le_unfoldedBandExcess

/-- info: 'RiemannResearch.Analysis.DyadicGapVarianceDuality.sparseVarianceUpper_iff_fixed_band_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sparseVarianceUpper_iff_fixed_band_excess

end RiemannResearch.Analysis.DyadicGapVarianceDuality
