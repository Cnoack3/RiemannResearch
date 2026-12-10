import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Whole-line coverage of labelled occurrences

An occurrence at x belongs to (t,t+h] precisely for starts t in [x-h,x).
List elements are labels and may repeat. Measures and integrals below use every
real start. The half-open windows and multiplicities follow the signed detector coverage note, §1.
-/

noncomputable section

open MeasureTheory Set
namespace RiemannResearch.Analysis.SignedCoverageGeometry

/-- All starts whose window contains at least one listed label. -/
def starts (h : ℝ) : List ℝ → Set ℝ
  | [] => ∅
  | a :: xs => Ico (a-h) a ∪ starts h xs

/-- Number of labels in the moving window, as a real-valued step function. -/
def labelCount (h : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: xs, t => (Ico (a-h) a).indicator (fun _ : ℝ => (1 : ℝ)) t + labelCount h xs t

/-- Sum of triangular stop-loss weights on consecutive labels. -/
def gapLoss (h : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => max (1 - (b-a)/h) 0 + gapLoss h (b :: xs)

/-- h for the final label and min(h,gap) for each preceding label. -/
def coveredLength (h : ℝ) : List ℝ → ℝ
  | [] => 0
  | [_] => h
  | a :: b :: xs => min h (b-a) + coveredLength h (b :: xs)

theorem mem_starts {h t : ℝ} (xs : List ℝ) :
    t ∈ starts h xs ↔ ∃ x ∈ xs, t ∈ Ico (x-h) x := by
  induction xs with
  | nil => simp [starts]
  | cons a xs ih =>
    simp only [starts, mem_union, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨x, hx, ht⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨x, Or.inr hx, ht⟩
    · rintro ⟨x, (rfl | hx), ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨x, hx, ht⟩

theorem measurableSet_starts (h : ℝ) (xs : List ℝ) : MeasurableSet (starts h xs) := by
  induction xs with
  | nil => exact MeasurableSet.empty
  | cons a xs ih => exact measurableSet_Ico.union ih

theorem volume_starts_lt_top (h : ℝ) (xs : List ℝ) : volume (starts h xs) < ⊤ := by
  induction xs with
  | nil => simp [starts]
  | cons a xs ih =>
    exact measure_union_lt_top (by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top) ih

private theorem head_le_of_mem {a x : ℝ} {xs : List ℝ}
    (hs : (a :: xs).Pairwise (· ≤ ·)) (hx : x ∈ a :: xs) : a ≤ x := by
  rcases List.mem_cons.mp hx with he | hx
  · exact he.ge
  · exact (List.pairwise_cons.mp hs).1 x hx

/-- For a sorted list, the overlap of its first window with the remaining
windows is determined by the second occurrence alone, even when they coincide. -/
theorem head_inter_starts {h a b : ℝ} {xs : List ℝ}
    (hs : (a :: b :: xs).Pairwise (· ≤ ·)) :
    Ico (a-h) a ∩ starts h (b :: xs) = Ico (b-h) a := by
  have hab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
  ext t
  constructor
  · rintro ⟨ha, ht⟩
    obtain ⟨x, hx, hxt⟩ := (mem_starts _).1 ht
    have hbx := head_le_of_mem (List.pairwise_cons.mp hs).2 hx
    exact ⟨(sub_le_sub_right hbx h).trans hxt.1, ha.2⟩
  · intro ht
    exact ⟨⟨(sub_le_sub_right hab h).trans ht.1, ht.2⟩,
      (mem_starts _).2 ⟨b, by simp, ht.1, ht.2.trans_le hab⟩⟩

theorem volume_starts_eq {h : ℝ} (hh : 0 ≤ h) (xs : List ℝ)
    (hs : xs.Pairwise (· ≤ ·)) :
    volume.real (starts h xs) = coveredLength h xs := by
  induction xs with
  | nil => simp [starts, coveredLength]
  | cons a xs ih =>
    cases xs with
    | nil => simp [starts, coveredLength, Real.volume_real_Ico, max_eq_left hh]
    | cons b ys =>
      have hvol := measureReal_union_add_inter (μ := (volume : Measure ℝ))
        (s := Ico (a-h) a) (measurableSet_starts h (b :: ys))
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        (volume_starts_lt_top _ _).ne
      rw [head_inter_starts hs, Real.volume_real_Ico, Real.volume_real_Ico,
        ih (List.pairwise_cons.mp hs).2] at hvol
      change volume.real (Ico (a-h) a ∪ starts h (b :: ys)) =
        min h (b-a) + coveredLength h (b :: ys)
      have hsub : a - (a-h) = h := by ring
      rw [hsub, max_eq_left hh] at hvol
      by_cases hg : b-a ≤ h
      · rw [min_eq_right hg]
        rw [max_eq_left (show 0 ≤ a-(b-h) by linarith)] at hvol
        linarith
      · rw [min_eq_left (le_of_not_ge hg)]
        rw [max_eq_right (show a-(b-h) ≤ 0 by linarith)] at hvol
        linarith

private theorem triangle_mul {h d : ℝ} (hh : 0 < h) :
    h * max (1-d/h) 0 = h - min h d := by
  by_cases hd : d ≤ h
  · rw [min_eq_right hd, max_eq_left (sub_nonneg.mpr ((div_le_one hh).mpr hd))]
    field_simp [hh.ne'] <;> ring
  · rw [min_eq_left (le_of_not_ge hd),
      max_eq_right (sub_nonpos.mpr ((one_le_div hh).mpr (le_of_not_ge hd)))]
    ring

theorem length_sub_coveredLength {h : ℝ} (hh : 0 < h) (xs : List ℝ) :
    (xs.length : ℝ) * h - coveredLength h xs = h * gapLoss h xs := by
  induction xs with
  | nil => simp [coveredLength, gapLoss]
  | cons a xs ih =>
    cases xs with
    | nil => simp [coveredLength, gapLoss]
    | cons b ys =>
      change (((b :: ys).length + 1 : ℕ) : ℝ) * h -
        (min h (b-a) + coveredLength h (b :: ys)) =
        h * (max (1-(b-a)/h) 0 + gapLoss h (b :: ys))
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_add, triangle_mul hh]
      linarith

theorem labelCount_nonneg (h : ℝ) (xs : List ℝ) (t : ℝ) : 0 ≤ labelCount h xs t := by
  classical
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    by_cases ha : t ∈ Ico (a-h) a
    · simpa [labelCount, ha] using add_nonneg (show (0 : ℝ) ≤ 1 by norm_num) ih
    · simpa [labelCount, ha] using ih

theorem labelCount_vanishes {h t : ℝ} (xs : List ℝ) (ht : t ∉ starts h xs) :
    labelCount h xs t = 0 := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : t ∉ Ico (a-h) a := fun ha => ht (Or.inl ha)
    have hb : t ∉ starts h xs := fun hb => ht (Or.inr hb)
    simp [labelCount, ha, ih hb]

theorem one_le_labelCount {h t : ℝ} (xs : List ℝ) (ht : t ∈ starts h xs) :
    1 ≤ labelCount h xs t := by
  classical
  induction xs with
  | nil => simp [starts] at ht
  | cons a xs ih =>
    by_cases ha : t ∈ Ico (a-h) a
    · simpa [labelCount, ha] using labelCount_nonneg h xs t
    · have hmem : t ∈ Ico (a-h) a ∨ t ∈ starts h xs := ht
      have hb : t ∈ starts h xs := hmem.resolve_left ha
      simpa [labelCount, ha] using ih hb

private theorem integrable_occ (s : Set ℝ) (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    Integrable (s.indicator (fun _ : ℝ => (1 : ℝ))) :=
  (integrable_indicator_iff hs).2 (integrableOn_const hf)

theorem integrable_labelCount (h : ℝ) (xs : List ℝ) : Integrable (labelCount h xs) := by
  induction xs with
  | nil => exact integrable_zero _ _ _
  | cons a xs ih =>
    exact (integrable_occ _ measurableSet_Ico (by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).add ih

theorem integral_labelCount {h : ℝ} (hh : 0 ≤ h) (xs : List ℝ) :
    (∫ t : ℝ, labelCount h xs t) = (xs.length : ℝ) * h := by
  induction xs with
  | nil => simp [labelCount]
  | cons a xs ih =>
    change (∫ t : ℝ, (Ico (a-h) a).indicator (fun _ : ℝ => (1 : ℝ)) t +
      labelCount h xs t) = _
    rw [integral_add (integrable_occ _ measurableSet_Ico (by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) (integrable_labelCount h xs),
      integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, sub_sub_cancel,
      max_eq_left hh, ih]
    simp [add_mul, add_comm]

theorem integral_labelLoss {h : ℝ} (hh : 0 < h) (xs : List ℝ)
    (hs : xs.Pairwise (· ≤ ·)) :
    (∫ t : ℝ, max (labelCount h xs t - 1) 0) / h = gapLoss h xs := by
  classical
  have he : (fun t : ℝ => max (labelCount h xs t - 1) 0) =
      fun t : ℝ => labelCount h xs t -
        (starts h xs).indicator (fun _ : ℝ => (1 : ℝ)) t := by
    funext t
    by_cases ht : t ∈ starts h xs
    · simp [ht, max_eq_left (sub_nonneg.mpr (one_le_labelCount xs ht))]
    · simp [ht, labelCount_vanishes xs ht]
  rw [he, integral_sub (integrable_labelCount h xs)
    (integrable_occ _ (measurableSet_starts _ _) (volume_starts_lt_top _ _).ne),
    integral_labelCount hh.le, integral_indicator_const _ (measurableSet_starts _ _),
    smul_eq_mul, mul_one, volume_starts_eq hh.le xs hs, length_sub_coveredLength hh]
  field_simp [hh.ne'] <;> ring

/-- Exact set outside the allowed start interval [l,r), when every height
is in (l,r]. In particular, the whole-line union can extend only on the left. -/
theorem starts_outside_block {l r h a : ℝ} {xs : List ℝ}
    (hs : (a :: xs).Pairwise (· ≤ ·)) (hl : l < a)
    (hr : ∀ x ∈ a :: xs, x ≤ r) :
    starts h (a :: xs) \ Ico l r = Ico (a-h) l := by
  classical
  ext t
  constructor
  · rintro ⟨ht, hn⟩
    obtain ⟨x, hx, hxt⟩ := (mem_starts _).1 ht
    have htr := hxt.2.trans_le (hr x hx)
    exact ⟨(sub_le_sub_right (head_le_of_mem hs hx) h).trans hxt.1,
      lt_of_not_ge (fun hlt => hn ⟨hlt, htr⟩)⟩
  · intro ht
    exact ⟨(mem_starts _).2 ⟨a, by simp, ht.1, ht.2.trans hl⟩,
      fun hin => (not_le_of_gt ht.2) hin.1⟩

/-- Each adjacent pair contributes one on the overlap of its start intervals. -/
def adjacentOverlap (h : ℝ) : List ℝ → ℝ → ℝ
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: xs, t =>
      (Ico (b-h) a).indicator (fun _ : ℝ => (1 : ℝ)) t + adjacentOverlap h (b :: xs) t

/-- At a start with k hits there are exactly (k-1)₊ adjacent hit pairs. -/
theorem labelLoss_eq_adjacentOverlap (h t : ℝ) (xs : List ℝ) (hs : xs.Pairwise (· ≤ ·)) :
    max (labelCount h xs t - 1) 0 = adjacentOverlap h xs t := by
  classical
  induction xs with
  | nil => norm_num [labelCount, adjacentOverlap]
  | cons a xs ih =>
    cases xs with
    | nil =>
      by_cases ha : t ∈ Ico (a-h) a <;> simp [labelCount, adjacentOverlap, ha]
    | cons b ys =>
      have hover : t ∈ Ico (b-h) a ↔ t ∈ Ico (a-h) a ∧ t ∈ starts h (b :: ys) := by
        rw [← head_inter_starts (h := h) hs] <;> rfl
      change max ((Ico (a-h) a).indicator (fun _ : ℝ => (1 : ℝ)) t +
          labelCount h (b :: ys) t - 1) 0 =
        (Ico (b-h) a).indicator (fun _ : ℝ => (1 : ℝ)) t + adjacentOverlap h (b :: ys) t
      rw [← ih (List.pairwise_cons.mp hs).2]
      by_cases ha : t ∈ Ico (a-h) a
      · by_cases hb : t ∈ starts h (b :: ys)
        · have hn := one_le_labelCount _ hb
          have hpos : 0 ≤ 1 + labelCount h (b :: ys) t - 1 := by linarith
          rw [indicator_of_mem ha, indicator_of_mem (hover.mpr ⟨ha, hb⟩),
            max_eq_left hpos, max_eq_left (sub_nonneg.mpr hn)]
          ring
        · have hno : t ∉ Ico (b-h) a := fun hm => hb (hover.mp hm).2
          simp [ha, hno, labelCount_vanishes _ hb]
      · have hno : t ∉ Ico (b-h) a := fun hm => ha (hover.mp hm).1
        simp [ha, hno]

/-- Number of tied adjacent labels. A group of multiplicity m contributes m-1. -/
def adjacentTies : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if a = b then 1 else 0) + adjacentTies (b :: xs)

theorem adjacentTies_le_gapLoss (h : ℝ) (xs : List ℝ) :
    (adjacentTies xs : ℝ) ≤ gapLoss h xs := by
  classical
  induction xs with
  | nil => simp [adjacentTies, gapLoss]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacentTies, gapLoss]
    | cons b ys =>
      by_cases he : a = b
      · subst b
        simpa [adjacentTies, gapLoss, Nat.cast_add] using
          add_le_add_left ih (1 : ℝ)
      · simpa [adjacentTies, gapLoss, he, Nat.cast_add] using
          add_le_add (le_max_right (1-(b-a)/h) (0 : ℝ)) ih

/-- Every sufficiently small width realizes the exact minimum, simultaneously
for all widths in the given interval. The radius may depend on the block. -/
theorem exists_small_gapLoss_eq_adjacentTies (xs : List ℝ) (hs : xs.Pairwise (· ≤ ·)) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 < h → h ≤ η →
      gapLoss h xs = (adjacentTies xs : ℝ) := by
  classical
  induction xs with
  | nil => exact ⟨1, zero_lt_one, fun _ _ _ => by simp [gapLoss, adjacentTies]⟩
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨1, zero_lt_one, fun _ _ _ => by simp [gapLoss, adjacentTies]⟩
    | cons b ys =>
      obtain ⟨η, hη, heq⟩ := ih (List.pairwise_cons.mp hs).2
      by_cases he : a = b
      · subst b
        refine ⟨η, hη, ?_⟩
        intro h hh hle
        simp [gapLoss, adjacentTies, heq h hh hle]
      · have hab : a < b := lt_of_le_of_ne
          ((List.pairwise_cons.mp hs).1 b (by simp)) he
        refine ⟨min η (b-a), lt_min hη (sub_pos.mpr hab), ?_⟩
        intro h hh hle
        have hsmall := (le_min_iff.mp hle).2
        have hweight : 1-(b-a)/h ≤ 0 := sub_nonpos.mpr ((one_le_div hh).mpr hsmall)
        simp [gapLoss, adjacentTies, he, max_eq_right hweight,
          heq h hh (le_min_iff.mp hle).1]

theorem minimum_gapLoss_eq_adjacentTies (xs : List ℝ) (hs : xs.Pairwise (· ≤ ·)) :
    sInf ((fun h : ℝ => gapLoss h xs) '' Ioi (0 : ℝ)) = (adjacentTies xs : ℝ) := by
  obtain ⟨η, hη, heq⟩ := exists_small_gapLoss_eq_adjacentTies xs hs
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨η, hη, heq η hη le_rfl⟩
  · rintro _ ⟨h, _, rfl⟩
    exact adjacentTies_le_gapLoss h xs

end RiemannResearch.Analysis.SignedCoverageGeometry
