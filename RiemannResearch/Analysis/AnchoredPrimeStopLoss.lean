/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import RiemannResearch.Analysis.ActualConsecutiveTieDensity
import RiemannResearch.Analysis.InghamMovingBandZeroGaps
import RiemannResearch.Analysis.LandauPrimeCountingWindow
import RiemannResearch.Analysis.ReciprocalHeightExclusion

/-!
# Stop loss at a uniform occurrence anchor

We anchor the signed zero-frequency rectangle at each inclusive contour rank.
Across a run of m labels, the arrivals are m,0,…,0. Their mean over a
complete prefix is one. The total positive excess above one equals the
total shortage below one, namely the number of adjacent ties. We transport
the bounded shortage when shifting the index origin. The observation is
made on the actual infinite ordered sequence, with no tie across a seam.

Sources are the signed prefix in `LandauPrimeCountingWindow`, the rank
inversion in `AriasRodgersHeightCondition`, and the reflection and deletion
bounds in `ActualConsecutiveTieDensity` and `InghamMovingBandZeroGaps`.
The unresolved estimate is a vanishing mean of positive excess.
-/

noncomputable section
open Filter Set Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.AnchoredPrimeStopLoss
open ActualZeroOrdinate ActualZeroCollisionCertificate PrimeCountingWindow
open ThreePrimeFirstGap ActualMontgomeryExceptionalPairs
open OrdinateCollisionCertificate ZeroDPPCorrelation

/-- End of the rank block containing the zero-based occurrence j, in one-based units. -/
def endRank (j : ℕ) : ℕ := Ncount 0 (ordinate j)

theorem endRank_eq_contour (j : ℕ) :
    (endRank j : ℝ) = primePrefix 1 (contourOrdinate 1 j) := by
  rw [primePrefix_eq_count zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
    contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty]
  rfl

theorem lt_endRank (j : ℕ) : j < endRank j :=
  (AriasRodgersHeight.ordinate_le_iff_count j _).mp le_rfl

theorem endRank_le {j : ℕ} {H : ℝ} (h : j < Ncount 0 H) : endRank j ≤ Ncount 0 H := by
  by_contra! he
  have h0 := (AriasRodgersHeight.ordinate_le_iff_count _ _).mpr he
  have h1 := (AriasRodgersHeight.ordinate_le_iff_count _ _).mpr h
  exact (Nat.lt_irrefl _) ((AriasRodgersHeight.ordinate_le_iff_count _ _).mp (h0.trans h1))

/-- Number of arrivals accumulated through n anchors, starting with an empty prefix. -/
def through : ℕ → ℕ
  | 0 => 0
  | j+1 => endRank j

def arrivals (j : ℕ) : ℕ := through (j+1) - through j

/-- Positive part in natural-number arithmetic. -/
def excess (j : ℕ) : ℕ := arrivals j - 1

/-- The forward tie mark, a call on the overshoot capped at one. -/
def mark (j : ℕ) : ℕ := min 1 (endRank j - (j+1))

theorem mark_le_one (j : ℕ) : mark j ≤ 1 := min_le_left _ _

theorem mark_eq (j : ℕ) : mark j = if j+1 < endRank j then 1 else 0 := by
  unfold mark
  split_ifs <;> omega

theorem through_le_succ (j : ℕ) : through j ≤ through (j+1) := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    change endRank j ≤ endRank (j+1)
    exact endRank_le (lt_trans (Nat.lt_succ_self j) (lt_endRank (j+1)))

theorem through_count (T : ℝ) : through (Ncount 0 T) = Ncount 0 T := by
  cases h : Ncount 0 T with
  | zero => rfl
  | succ j =>
    have hx := endRank_le (H:=T) (show j < Ncount 0 T by omega)
    have hy := lt_endRank j
    change endRank j = j+1
    omega

theorem shortage_succ (j : ℕ) : 1 - arrivals (j+1) = mark j := by
  change 1 - (endRank (j+1) - endRank j) = mark j
  rw [mark_eq]
  by_cases h : j+1 < endRank j
  · have he : endRank (j+1) ≤ endRank j := endRank_le h
    rw [if_pos h]
    omega
  · have he := lt_endRank (j+1)
    rw [if_neg h]
    omega

theorem total_arrivals (n : ℕ) : ∑ j ∈ Finset.range n, arrivals j = through n := by
  induction n with
  | zero => simp [through]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, arrivals]
    have h := through_le_succ n
    omega

/-- Uniform rank sampling on a nonempty complete prefix gives mean one exactly. -/
theorem total_arrivals_count (T : ℝ) :
    ∑ j ∈ Finset.range (Ncount 0 T), arrivals j = Ncount 0 T := by
  rw [total_arrivals, through_count]

theorem call_put (T : ℝ) :
    ∑ j ∈ Finset.range (Ncount 0 T), excess j =
      ∑ j ∈ Finset.range (Ncount 0 T), (1 - arrivals j) := by
  have row (j : ℕ) : excess j + 1 = (1 - arrivals j) + arrivals j := by
    unfold excess
    omega
  have hs := Finset.sum_congr (s₁:=Finset.range (Ncount 0 T)) rfl (fun j _ => row j)
  simp only [Finset.sum_add_distrib, total_arrivals_count, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_id] at hs
  omega

theorem interior_marks (T : ℝ) :
    ∑ j ∈ Finset.range (Ncount 0 T - 1), mark j = zeroInteriorGapCount T := by
  classical
  rw [zeroInteriorGapCount, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h0 : j < Ncount 0 T := by omega
  have h1 : j+1 < Ncount 0 T := by omega
  have he : j+1 < endRank j ↔ cutoffGap T j = 0 := by
    rw [endRank, ← AriasRodgersHeight.ordinate_le_iff_count, ordinate_eq_cutoff h1,
      ordinate_eq_cutoff h0, cutoffGap, sub_eq_zero]
    exact ⟨fun h => le_antisymm h (cutoffOrdinate_monotone T (Nat.le_succ j)), fun h => h.le⟩
  simp only [mark_eq, he]

theorem sum_marks (T : ℝ) :
    ∑ j ∈ Finset.range (Ncount 0 T), mark j = zeroInteriorGapCount T := by
  rw [← interior_marks]
  cases h : Ncount 0 T with
  | zero => rfl
  | succ n =>
    have he := through_count T
    rw [h] at he
    change endRank n = n+1 at he
    simp [Finset.sum_range_succ, mark, he]

/-- Exact stop-loss identity on actual analytic occurrence labels. -/
theorem sum_excess (T : ℝ) :
    ∑ j ∈ Finset.range (Ncount 0 T), excess j = zeroInteriorGapCount T := by
  rw [call_put, ← interior_marks]
  cases h : Ncount 0 T with
  | zero => simp
  | succ n =>
    have h0 : 1 - arrivals 0 = 0 := by
      have h0 := lt_endRank 0
      change 1 - (endRank 0 - 0) = 0
      omega
    simp [Finset.sum_range_succ', shortage_succ, h0]

/-- A permutation of the uniform labels preserves the law of every anchored observation.
In particular cyclic shifts preserve the sum. The observed gaps remain the actual forward gaps. -/
theorem uniform_anchor_reindex {n : ℕ} (e : Equiv.Perm (Fin n)) (f : Fin n → ℝ) :
    (∑ i, f (e i)) / (n:ℝ) = (∑ i, f i) / (n:ℝ) := by
  rw [Equiv.sum_comp e f]

/-- Move the anchor along the true infinite sequence, without wrapping. -/
def block (f : ℕ → ℕ) (k n : ℕ) := ∑ j ∈ Finset.range n, f (k+j)

theorem block_shift (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 1) (k n : ℕ) :
    block f k n ≤ block f 0 n + k ∧ block f 0 n ≤ block f k n + k := by
  have small (a : ℕ) : block f a k ≤ k := by
    unfold block
    calc
      _ ≤ ∑ _ ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ => hf (a+j)
      _ = k := by simp
  have h := small 0
  have h' := small n
  have balance : block f 0 k + block f k n = block f 0 n + block f n k := by
    simp only [block, Nat.zero_add, ← Finset.sum_range_add]
    rw [Nat.add_comm k n]
  omega

theorem anchor_shift (T : ℝ) (k : ℕ) :
    block mark k (Ncount 0 T) ≤ zeroInteriorGapCount T + k ∧
      zeroInteriorGapCount T ≤ block mark k (Ncount 0 T) + k := by
  have h : block mark 0 (Ncount 0 T) = zeroInteriorGapCount T := by
    simpa [block] using sum_marks T
  simpa only [h] using block_shift mark mark_le_one k (Ncount 0 T)

def anchoredLoss (T : ℝ) := (↑(∑ j ∈ Finset.range (Ncount 0 T), excess j) : ℝ) / Ncount 0 T

theorem anchoredLoss_eq (T : ℝ) : anchoredLoss T = (zeroInteriorGapCount T : ℝ) / Ncount 0 T := by
  rw [anchoredLoss, sum_excess]

def bandTies (T z : ℝ) := retainedZeroGapCount T
  (centralStrip T (Real.log T * (inghamDensityBandEdge T z - 1/2)))

theorem bandTies_le_excess (T z : ℝ) :
    bandTies T z ≤ ∑ j ∈ Finset.range (Ncount 0 T), excess j := by
  rw [sum_excess]
  exact (retainedZeroGapCount_deletion T _).1

theorem anchoredLoss_zero_iff_simple :
    Tendsto anchoredLoss atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / Ncount 0 T) atTop (𝓝 1) := by
  have h : anchoredLoss = fun T => (zeroInteriorGapCount T : ℝ) / Ncount 0 T :=
    funext anchoredLoss_eq
  rw [h]
  exact zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one

theorem anchoredLoss_zero_iff_band (g : ℝ → ℝ) (hg : Tendsto g atTop atTop) :
    Tendsto anchoredLoss atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => (bandTies T (g T) : ℝ) / Ncount 0 T) atTop (𝓝 0) :=
  anchoredLoss_zero_iff_simple.trans (simpleCritical_density_iff_ingham_zeroGapCount g hg)

theorem block_add (f : ℕ → ℕ) (k m n : ℕ) :
    block f k (m+n) = block f k m + block f (k+m) n := by
  simp only [block, Finset.sum_range_add, Nat.add_assoc]

/-- The shift error is uniform in the starting rank and hence also in the dyadic block. -/
theorem block_reanchor (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 1) (a k n : ℕ) :
    block f (a+k) n ≤ block f a n + k ∧ block f a n ≤ block f (a+k) n + k := by
  simpa [block, Nat.add_assoc] using block_shift (fun j => f (a+j)) (fun j => hf (a+j)) k n

/-- Two consecutive complete height cutoffs never split a run of tied occurrences.
This identity applies even at heights equal to zero ordinates. -/
theorem window_balance {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (f : ℕ → ℕ) :
    block f 0 (Ncount 0 a) + block f (Ncount 0 a) (Ncount a b) = block f 0 (Ncount 0 b) := by
  rw [Ncount_add ha hab, block_add, Nat.zero_add]

theorem window_arrivals {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    block arrivals (Ncount 0 a) (Ncount a b) = Ncount a b := by
  have hs := window_balance ha hab arrivals
  have hp (x : ℝ) : block arrivals 0 (Ncount 0 x) = Ncount 0 x := by
    simpa [block] using total_arrivals_count x
  rw [hp, hp, Ncount_add ha hab] at hs
  omega

theorem window_stop_loss {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    block excess (Ncount 0 a) (Ncount a b) = block mark (Ncount 0 a) (Ncount a b) ∧
    zeroInteriorGapCount a + block mark (Ncount 0 a) (Ncount a b) = zeroInteriorGapCount b := by
  have h1 := window_balance ha hab excess
  have h2 := window_balance ha hab mark
  have hp (x : ℝ) : block excess 0 (Ncount 0 x) = zeroInteriorGapCount x := by
    simpa [block] using sum_excess x
  have hq (x : ℝ) : block mark 0 (Ncount 0 x) = zeroInteriorGapCount x := by
    simpa [block] using sum_marks x
  rw [hp, hp] at h1
  rw [hq, hq] at h2
  omega

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.sum_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_excess

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.window_stop_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms window_stop_loss

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.block_reanchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms block_reanchor

/-- info: 'RiemannResearch.Analysis.AnchoredPrimeStopLoss.anchoredLoss_zero_iff_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchoredLoss_zero_iff_band

end RiemannResearch.Analysis.AnchoredPrimeStopLoss
