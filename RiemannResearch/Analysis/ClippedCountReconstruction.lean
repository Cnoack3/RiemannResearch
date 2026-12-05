import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reconstructing ordered occurrences from an integrated counting function

The clipped-level argument was supplied by Christian Noack. Rank `j` starts
at zero, so its level is the clipping of `A(t) - j` to the unit interval.
The labels in a finite prefix are counted individually, including at ties.
The reading `A` can be signed and need only be integrable on the interval.
-/

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace RiemannResearch.Analysis.ClippedCount

/-- Clipping to the interval with lower endpoint zero and upper endpoint `m ≥ 0`. -/
def clip (m z : ℝ) : ℝ := min (max z 0) m

/-- Fraction of the occurrence at zero-based rank `j` recorded by a scalar reading. -/
def level (j : ℕ) (z : ℝ) : ℝ := clip 1 (z - j)

theorem clip_mono (m : ℝ) : Monotone (clip m) :=
  fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl

theorem level_mono (j : ℕ) : Monotone (level j) :=
  fun _ _ h => clip_mono 1 (sub_le_sub_right h _)

theorem level_antitone (z : ℝ) : Antitone (fun j => level j z) :=
  fun _ _ h => clip_mono 1 (sub_le_sub_left (Nat.cast_le.mpr h) _)

theorem level_mem (j : ℕ) (z : ℝ) : level j z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private theorem clip_add_level (m : ℕ) (z : ℝ) :
    clip m z + level m z = clip (m + 1 : ℕ) z := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  simp only [level, clip, Nat.cast_add, Nat.cast_one]
  by_cases h : z ≤ (m : ℝ)
  · have h' : max z 0 ≤ (m : ℝ) := max_le h hm
    rw [min_eq_left h', max_eq_right (sub_nonpos.mpr h), min_eq_left zero_le_one,
      min_eq_left (show max z 0 ≤ (m : ℝ) + 1 by linarith), add_zero]
  · have h' : (m : ℝ) ≤ z := le_of_not_ge h
    rw [max_eq_left (hm.trans h'), min_eq_right h', max_eq_left (sub_nonneg.mpr h')]
    by_cases h'' : z ≤ (m : ℝ) + 1
    · rw [min_eq_left (show z - (m : ℝ) ≤ 1 by linarith), min_eq_left h'']
      linarith
    · rw [min_eq_right (show 1 ≤ z - (m : ℝ) by linarith), min_eq_right (le_of_not_ge h'')]

theorem sum_level (M : ℕ) (z : ℝ) :
    ∑ j ∈ Finset.range M, level j z = clip M z := by
  induction M with
  | zero => simp [clip]
  | succ m ih => rw [Finset.sum_range_succ, ih, clip_add_level]

/-- At a fixed point every level difference has the same sign. -/
theorem sum_abs_level_sub (M : ℕ) (z w : ℝ) :
    ∑ j ∈ Finset.range M, |level j z - level j w| = |clip M z - clip M w| := by
  rcases le_total w z with h | h
  · have he (j : ℕ) := abs_of_nonneg (sub_nonneg.mpr (level_mono j h))
    simp_rw [he, Finset.sum_sub_distrib, sum_level]
    rw [abs_of_nonneg (sub_nonneg.mpr (clip_mono _ h))]
  · have he (j : ℕ) := abs_of_nonpos (sub_nonpos.mpr (level_mono j h))
    simp_rw [he, neg_sub, Finset.sum_sub_distrib, sum_level]
    rw [abs_of_nonpos (sub_nonpos.mpr (clip_mono _ h)), neg_sub]

theorem abs_clip_sub_le (m z w : ℝ) : |clip m z - clip m w| ≤ |z - w| := by
  have h := le_abs_self (z - w)
  have h' := neg_le_abs (z - w)
  rw [abs_le]
  unfold clip
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

/-- Count labels, including all occurrences at the queried position. -/
def count (M : ℕ) (x : ℕ → ℝ) (t : ℝ) : ℕ :=
  ((Finset.range M).filter (fun j => x j ≤ t)).card

theorem rank_lt_count_iff {M : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i j, i ≤ j → j < M → x i ≤ x j) {j : ℕ} (hj : j < M) (t : ℝ) :
    j < count M x t ↔ x j ≤ t := by
  constructor
  · intro h
    by_contra! ht
    have hs : (Finset.range M).filter (fun i => x i ≤ t) ⊆ Finset.range j := by
      intro i hi
      obtain ⟨hi, hit⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_range.mpr (lt_of_not_ge fun hji =>
        (not_le_of_gt ht) ((hx j i hji (Finset.mem_range.mp hi)).trans hit))
    have hc : count M x t ≤ j := by simpa [count] using Finset.card_le_card hs
    exact (not_lt_of_ge hc) h
  · intro ht
    have hs : Finset.range (j + 1) ⊆ (Finset.range M).filter (fun i => x i ≤ t) := by
      intro i hi
      have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hij.trans_lt hj), (hx i j hij hj).trans ht⟩
    have hc : j + 1 ≤ count M x t := by simpa [count] using Finset.card_le_card hs
    exact hc

theorem level_nat (j k : ℕ) : level j k = if j < k then 1 else 0 := by
  unfold level clip
  split_ifs with h
  · have hk : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact min_eq_right ((show 1 ≤ (k : ℝ) - j by linarith).trans (le_max_left _ _))
  · have hk : (k : ℝ) ≤ j := Nat.cast_le.mpr (le_of_not_gt h)
    rw [max_eq_right (sub_nonpos.mpr hk), min_eq_left zero_le_one]

theorem level_count {M : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i j, i ≤ j → j < M → x i ≤ x j) {j : ℕ} (hj : j < M) (t : ℝ) :
    level j (count M x t) = (Ici (x j)).indicator (fun _ => (1 : ℝ)) t := by
  simp [level_nat, rank_lt_count_iff hx hj t, Set.indicator_apply]

/-- The unit-level areas are measured in the same coordinate as the positions. -/
def reconstruct (a b : ℝ) (A : ℝ → ℝ) (j : ℕ) : ℝ :=
  b - ∫ t in Icc a b, level j (A t)

/-- Integrated absolute error in a finite inclusive count. -/
def error (a b : ℝ) (A C : ℝ → ℝ) : ℝ := ∫ t in Icc a b, |A t - C t|

theorem reconstruct_count {a b : ℝ} {M : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i j, i ≤ j → j < M → x i ≤ x j) {j : ℕ} (hj : j < M) (hxj : x j ∈ Icc a b) :
    reconstruct a b (fun t => count M x t) j = x j := by
  unfold reconstruct
  simp_rw [level_count hx hj]
  have he : Icc a b ∩ Ici (x j) = Icc (x j) b := by
    ext t
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hxj.1.trans h.1, h.2⟩, h.1⟩⟩
  rw [setIntegral_indicator measurableSet_Ici, he, setIntegral_const,
    Real.volume_real_Icc_of_le hxj.2]
  simp

variable {a b : ℝ} {A C : ℝ → ℝ}

private theorem const_int (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Icc a b) :=
  integrableOn_const (by simp [Real.volume_Icc])

theorem level_integrable (hA : IntegrableOn A (Icc a b)) (j : ℕ) :
    IntegrableOn (fun t => level j (A t)) (Icc a b) :=
  ((hA.sub (const_int j)).sup
    (const_int 0)).inf (const_int 1)

theorem count_mono (M : ℕ) (x : ℕ → ℝ) : Monotone (fun t => (count M x t : ℝ)) := by
  intro t u htu
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (fun _ hi => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans htu⟩)

theorem count_integrable (M : ℕ) (x : ℕ → ℝ) :
    IntegrableOn (fun t => (count M x t : ℝ)) (Icc a b) :=
  ((count_mono M x).monotoneOn _).integrableOn_isCompact isCompact_Icc

theorem reconstruct_monotone (hA : IntegrableOn A (Icc a b)) :
    Monotone (reconstruct a b A) := by
  intro i j hij
  exact sub_le_sub_left (integral_mono (level_integrable hA j) (level_integrable hA i)
    (fun t => level_antitone (A t) hij)) b

theorem reconstruct_mem (hab : a ≤ b) (hA : IntegrableOn A (Icc a b)) (j : ℕ) :
    reconstruct a b A j ∈ Icc a b := by
  have h₀ : 0 ≤ ∫ t in Icc a b, level j (A t) :=
    integral_nonneg (fun t => (level_mem j (A t)).1)
  have h₁ : (∫ t in Icc a b, level j (A t)) ≤ ∫ _t in Icc a b, (1 : ℝ) :=
    integral_mono (level_integrable hA j) (const_int 1) (fun t => (level_mem j (A t)).2)
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_one] at h₁
  unfold reconstruct
  constructor <;> linarith

/-- The signed position difference before estimation. -/
theorem reconstruct_sub (hA : IntegrableOn A (Icc a b)) (hC : IntegrableOn C (Icc a b)) (j : ℕ) :
    reconstruct a b A j - reconstruct a b C j = ∫ t in Icc a b, level j (C t) - level j (A t) := by
  rw [integral_sub (level_integrable hC j) (level_integrable hA j)]
  unfold reconstruct
  abel

/-- Contraction from integrated counts to the sum of absolute rank errors. -/
theorem sum_abs_reconstruct_sub_le (hA : IntegrableOn A (Icc a b)) (hC : IntegrableOn C (Icc a b))
    (M : ℕ) :
    ∑ j ∈ Finset.range M, |reconstruct a b A j - reconstruct a b C j| ≤ error a b A C := by
  have hi (j : ℕ) : IntegrableOn (fun t => |level j (A t) - level j (C t)|) (Icc a b) :=
    ((level_integrable hA j).sub (level_integrable hC j)).abs
  calc
    _ ≤ ∑ j ∈ Finset.range M, ∫ t in Icc a b, |level j (A t) - level j (C t)| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_sub_comm, reconstruct_sub hC hA]
      exact abs_integral_le_integral_abs
    _ = ∫ t in Icc a b, ∑ j ∈ Finset.range M, |level j (A t) - level j (C t)| :=
      (integral_finsetSum _ (fun j _ => hi j)).symm
    _ ≤ error a b A C := by
      apply integral_mono (integrable_finsetSum _ (fun j _ => hi j)) (hA.sub hC).abs
      intro t
      change (∑ j ∈ Finset.range M, |level j (A t) - level j (C t)|) ≤ |A t - C t|
      rw [sum_abs_level_sub]
      exact abs_clip_sub_le _ _ _

theorem integrated_rank_error {M : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i j, i ≤ j → j < M → x i ≤ x j) (hmem : ∀ j < M, x j ∈ Icc a b)
    (hA : IntegrableOn A (Icc a b)) :
    ∑ j ∈ Finset.range M, |reconstruct a b A j - x j| ≤ error a b A (fun t => count M x t) := by
  apply le_trans _ (sum_abs_reconstruct_sub_le hA (count_integrable M x) M)
  apply Finset.sum_le_sum
  intro j hj
  rw [reconstruct_count hx (Finset.mem_range.mp hj) (hmem j (Finset.mem_range.mp hj))]


/-- Extend a reading by the empty prefix below the chart and the full count above it. -/
def complete (M : ℕ) (a b : ℝ) (A : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < a then 0 else if b < s then M else A s

/-- After extension the absolute error vanishes off the chart. The integral over
the entire real line therefore has precisely the budget used for inversion. -/
theorem complete_error_eq {a b : ℝ} {M : ℕ} {x : ℕ → ℝ} (hmem : ∀ j < M, x j ∈ Icc a b)
    (A : ℝ → ℝ) :
    (∫ s, |complete M a b A s - count M x s|) = error a b A (fun s => count M x s) := by
  have he (s : ℝ) : |complete M a b A s - count M x s| =
      (Icc a b).indicator (fun t => |A t - count M x t|) s := by
    by_cases ha : s < a
    · have hc : count M x s = 0 := by
        unfold count
        rw [Finset.card_eq_zero]
        apply Finset.filter_eq_empty_iff.mpr
        intro j hj
        exact not_le_of_gt (ha.trans_le (hmem j (Finset.mem_range.mp hj)).1)
      simp [complete, ha, hc, not_le_of_gt ha]
    · by_cases hb : b < s
      · have hc : count M x s = M := by
          unfold count
          rw [Finset.filter_eq_self.mpr (fun j hj =>
            (hmem j (Finset.mem_range.mp hj)).2.trans hb.le), Finset.card_range]
        simp [complete, ha, hb, hc, not_le_of_gt hb]
      · simp [complete, ha, hb, le_of_not_gt ha, le_of_not_gt hb]
  simp_rw [he]
  exact integral_indicator measurableSet_Icc

/-- Keep the given initial segment exactly and invert the counting function of
the remaining labels. This preserves blocks that straddle the cut. -/
def splice (x : ℕ → ℝ) (r : ℕ) (a b : ℝ) (A : ℝ → ℝ) (j : ℕ) : ℝ :=
  if j < r then x j else reconstruct a b A (j - r)

theorem splice_error_eq (x : ℕ → ℝ) (r M : ℕ) (a b : ℝ) (A : ℝ → ℝ) :
    ∑ j ∈ Finset.range (r + M), |splice x r a b A j - x j| =
      ∑ j ∈ Finset.range M, |reconstruct a b A j - x (r + j)| := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero
    (fun j hj => show |splice x r a b A j - x j| = 0 by simp [splice, Finset.mem_range.mp hj]),
    zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp [splice]

end RiemannResearch.Analysis.ClippedCount
