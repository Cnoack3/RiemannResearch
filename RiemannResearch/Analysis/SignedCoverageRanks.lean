import RiemannResearch.Analysis.SignedCoverageGeometry
import RiemannResearch.Analysis.SignedCoverageTail
import RiemannResearch.Analysis.SignedOccurrenceSlidingDetector

/-!
# Actual dyadic occurrence ranks and signed coverage

The global ordinate at rank j agrees with the finite chronological ordinate
whenever j is below the upper cutoff count. Summing over all such ranks and
then grouping by height identifies the signed occurrence detector pointwise.
The internal gap sum omits the final occurrence in the block.
The endpoint convention follows the signed detector coverage note, §§2 and 4.
-/

noncomputable section
open Set Filter MeasureTheory Zeta23
open scoped BigOperators Topology
namespace RiemannResearch.Analysis.SignedCoverageRanks

open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open ThreePrimeFirstGap AriasRodgersHeight AriasRodgersSpacing MontgomeryPositiveGap
open SignedOccurrenceSlidingDetector PrimeMellinSlidingEnergy
open SignedCoverageGeometry SignedCoverageTail DyadicFirstGapContour

/-- Consecutive global occurrence heights, retaining repeated values. -/
def rankList : ℕ → ℕ → List ℝ
  | _, 0 => []
  | j, n + 1 => ordinate j :: rankList (j + 1) n

private theorem ordinate_monotone : Monotone ordinate := fun _ _ hij =>
  (ordinate_le_iff_count _ _).2 (hij.trans_lt ((ordinate_le_iff_count _ _).1 le_rfl))

private theorem lower_rankList (j n : ℕ) (y : ℝ) (hy : y ∈ rankList j n) :
    ordinate j ≤ y := by
  induction n generalizing j with
  | zero => simp [rankList] at hy
  | succ n ih =>
    rw [rankList, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact le_rfl
    · exact (ordinate_monotone (Nat.le_succ j)).trans (ih (j+1) hy)

theorem sorted_rankList (j n : ℕ) : (rankList j n).Pairwise (· ≤ ·) := by
  induction n generalizing j with
  | zero => simp [rankList]
  | succ n ih =>
    rw [rankList, List.pairwise_cons]
    exact ⟨fun y hy => (ordinate_monotone (Nat.le_succ j)).trans
      (lower_rankList (j+1) n y hy), ih _⟩

private theorem sum_head (f : ℕ → ℝ) (j n : ℕ) :
    (∑ k ∈ Finset.Ico j (j + (n+1)), f k) =
      f j + ∑ k ∈ Finset.Ico (j+1) ((j+1)+n), f k := by
  have he : Finset.Ico j (j+(n+1)) = insert j (Finset.Ico (j+1) ((j+1)+n)) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hn : j ∉ Finset.Ico (j+1) ((j+1)+n) := by simp
  rw [he, Finset.sum_insert hn]

private def hit (h t x : ℝ) : ℝ :=
  (Ico (x-h) x).indicator (fun _ : ℝ => (1 : ℝ)) t

private theorem labelCount_rankList (j n : ℕ) (h t : ℝ) :
    labelCount h (rankList j n) t =
      ∑ k ∈ Finset.Ico j (j+n), hit h t (ordinate k) := by
  induction n generalizing j with
  | zero => simp [rankList, labelCount]
  | succ n ih =>
    rw [sum_head]
    change hit h t (ordinate j) + labelCount h (rankList (j+1) n) t = _
    rw [ih]

private theorem group_copies (r : ℝ) (f : ℝ → ℝ) :
    (∑ c : Copies r, f (copyOrdinate r c)) =
      ∑ x ∈ actualOrdinateSupport r, (actualOrdinateMultiplicity r x : ℝ) * f x := by
  classical
  have hm : ∀ c ∈ (Finset.univ : Finset (Copies r)), copyOrdinate r c ∈ actualOrdinateSupport r :=
    fun c hc => Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have he := Finset.sum_fiberwise_of_maps_to'
    (s := (Finset.univ : Finset (Copies r))) (t := actualOrdinateSupport r)
    (g := copyOrdinate r) hm f
  simpa only [actualOrdinateMultiplicity, OrdinateCollisionCertificate.ordinateMultiplicity, Finset.sum_const,
    nsmul_eq_mul] using he.symm

/-- The actual indexed dyadic list, beginning immediately after the inclusive lower cutoff. -/
def dyadicLabels (T : ℝ) : List ℝ :=
  rankList (Ncount 0 T) (Ncount T (2*T))

theorem count_eq_global_labels {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 ≤ T) (h t : ℝ) :
    count A T (2*T) h t = labelCount h (dyadicLabels T) t := by
  classical
  let f (x : ℝ) : ℝ := if T < x ∧ x ≤ 2*T then hit h t x else 0
  have he := Ncount_add (a := 0) (b := T) hT (show T ≤ 2*T by linarith)
  have hI : Finset.Ico (Ncount 0 T) (Ncount 0 T + Ncount T (2*T)) = dyadicGapStarts T := by
    unfold dyadicGapStarts
    congr 1 <;> omega
  have hroots : dyadicGapStarts T = (Finset.range (Ncount 0 (2*T))).filter
      (fun k => T < ordinate k ∧ ordinate k ≤ 2*T) := by
    ext k
    simp only [mem_dyadicGapStarts_iff, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk => ⟨(ordinate_le_iff_count k _).1 hk.2, hk⟩, And.right⟩
  symm
  calc
    labelCount h (dyadicLabels T) t =
        ∑ k ∈ dyadicGapStarts T, hit h t (ordinate k) := by
          rw [dyadicLabels, labelCount_rankList, hI]
    _ = ∑ k ∈ Finset.range (Ncount 0 (2*T)), f (ordinate k) := by
          rw [hroots, Finset.sum_filter]
    _ = ∑ k ∈ Finset.range (Ncount 0 (2*T)), f (cutoffOrdinate (2*T) k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [ordinate_eq_cutoff (Finset.mem_range.mp hk)]
    _ = ∑ c : Copies (2*T), f (copyOrdinate (2*T) c) := cutoffOrdinate_sum _ _
    _ = ∑ x ∈ actualOrdinateSupport (2*T), (actualOrdinateMultiplicity (2*T) x : ℝ) * f x :=
          group_copies _ _
    _ = ∑ x ∈ heights T (2*T), (actualOrdinateMultiplicity (2*T) x : ℝ) * hit h t x := by
          rw [heights, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : T < x ∧ x ≤ 2*T <;> simp [f, hx]
    _ = count A T (2*T) h t := by
          unfold count slidingJump
          refine Finset.sum_congr rfl fun x hx => ?_
          change _ = (Ico (x-h) x).indicator (fun _ : ℝ => PrimeMellinJumps.jumpMoment A x 0 0) t
          rw [zeroModeJump_eq_heightOrder hA hb (Finset.mem_filter.mp hx).2.2]
          by_cases ht : t ∈ Ico (x-h) x <;> simp [hit, ht]

/-- The detector is the difference of inclusive counts at the two clipped
endpoints. Collapsing an empty intersection to its left endpoint gives zero. -/
theorem count_eq_clipped_counts {A T : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 0 ≤ T) (h t : ℝ) :
    let a := max t T
    let b := max a (min (t+h) (2*T))
    count A T (2*T) h t = (Ncount 0 b : ℝ) - (Ncount 0 a : ℝ) := by
  classical
  let a := max t T
  let u := min (t+h) (2*T)
  let b := max a u
  change count A T (2*T) h t = (Ncount 0 b : ℝ) - (Ncount 0 a : ℝ)
  have clip (x : ℝ) :
      ((T < x ∧ x ≤ 2*T) ∧ (t < x ∧ x ≤ t+h)) ↔ (a < x ∧ x ≤ b) := by
    by_cases hau : a ≤ u
    · simp only [b, max_eq_right hau, a, u, max_lt_iff, le_min_iff]
      tauto
    · rw [show b = a from max_eq_left (le_of_not_ge hau)]
      constructor
      · rintro ⟨⟨hl,hr⟩,ht,hh⟩
        have hx : a < x := max_lt ht hl
        exact (hau (hx.le.trans (le_min hh hr))).elim
      · rintro ⟨hl,hr⟩
        exact (hl.not_ge hr).elim
  let pred (j : ℕ) := t < ordinate j ∧ ordinate j ≤ t+h
  have hf : (dyadicGapStarts T).filter pred = Finset.Ico (Ncount 0 a) (Ncount 0 b) := by
    ext j
    have hlo : a < ordinate j ↔ Ncount 0 a ≤ j := by
      simpa only [not_le, Nat.not_lt] using not_congr (ordinate_le_iff_count j a)
    simp only [Finset.mem_filter, mem_dyadicGapStarts_iff, Finset.mem_Ico]
    rw [← hlo, ← ordinate_le_iff_count]
    exact clip (ordinate j)
  have he := Ncount_add (a := 0) (b := T) hT (show T ≤ 2*T by linarith)
  rw [count_eq_global_labels hA hb hT, dyadicLabels, labelCount_rankList, ← he]
  change (∑ j ∈ dyadicGapStarts T, hit h t (ordinate j)) = _
  calc
    _ = ∑ j ∈ dyadicGapStarts T, (if pred j then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      have hw : t ∈ Ico (ordinate j - h) (ordinate j) ↔ pred j := by
        change (ordinate j - h ≤ t ∧ t < ordinate j) ↔
          (t < ordinate j ∧ ordinate j ≤ t+h)
        constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
      by_cases hj : pred j
      · simp [hit, hj, hw.mpr hj]
      · simp [hit, hj, mt hw.mp hj]
    _ = (((dyadicGapStarts T).filter pred).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := by
      rw [hf, Nat.card_Ico, Nat.cast_sub (Ncount_mono le_rfl (le_max_left a u))]

private def rankTriangle (h : ℝ) (j : ℕ) : ℝ :=
  max (1 - (ordinate (j+1) - ordinate j) / h) 0

private theorem gapLoss_rankList (j n : ℕ) (h : ℝ) :
    gapLoss h (rankList j n) = ∑ k ∈ Finset.Ico j (j+(n-1)), rankTriangle h k := by
  induction n generalizing j with
  | zero => simp [rankList, gapLoss]
  | succ n ih =>
    cases n with
    | zero => simp [rankList, gapLoss]
    | succ n =>
      have hhead := sum_head (rankTriangle h) j n
      have hh : n.succ.succ - 1 = n+1 := by omega
      rw [hh, hhead]
      change rankTriangle h j + gapLoss h (rankList (j+1) (n+1)) = _
      rw [ih]
      simp

/-- Physical signed loss equals the repository's actual internal-gap shortfalls
at the matching unfolded width. The formula includes an empty dyadic block. -/
theorem coverageLoss_eq_internalRoots {A T q : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hT : 1 < T) (hq : 0 < q) :
    coverageLoss A T (2*T) (q / unfoldingScale T) =
      ∑ j ∈ internalRoots T, shortfall q (gap T j) := by
  have hT0 : 0 ≤ T := (zero_lt_one.trans hT).le
  have he := Ncount_add (a := 0) (b := T) hT0 (show T ≤ 2*T by linarith)
  have hL := DyadicAnchoredSinePairs.scale_pos hT
  have hI : Finset.Ico (Ncount 0 T) (Ncount 0 T + (Ncount T (2*T)-1)) = internalRoots T := by
    ext k
    simp only [internalRoots, dyadicGapStarts, Finset.mem_erase, Finset.mem_Ico]
    omega
  have hcount : count A T (2*T) (q / unfoldingScale T) =
      labelCount (q / unfoldingScale T) (dyadicLabels T) :=
    funext fun t => count_eq_global_labels hA hb hT0 _ t
  rw [coverageLoss, hcount, dyadicLabels, integral_labelLoss (div_pos hq hL) _ (sorted_rankList _ _),
    gapLoss_rankList, hI]
  apply Finset.sum_congr rfl
  intro k _
  have hdiv : (ordinate (k+1) - ordinate k) / (q / unfoldingScale T) = gap T k / q := by
    unfold gap
    field_simp [hq.ne', hL.ne'] <;> ring
  rw [rankTriangle, shortfall_eq_triangle hq, hdiv]

/-- The signed strict survival samples one more successor than the internal scan.
The last gap starts at rank N(2T)-1 and ends at the global rank N(2T). -/
theorem coverageLoss_eq_signedTail_sub_last {A T q : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 1 < T) (hq : 0 < q)
    (hD : 0 < Ncount T (2 * T)) :
    coverageLoss A T (2 * T) (q / unfoldingScale T) / (Ncount T (2 * T) : ℝ) =
      1 - (∫ s in (0 : ℝ)..q, signedTail T s) / (q * (Ncount T (2 * T) : ℝ)) -
        shortfall q (gap T (Ncount 0 (2 * T) - 1)) / (Ncount T (2 * T) : ℝ) := by
  have he := mean_shortfall_eq_signedTail hT hq hD
  rw [global_eq_internal_add_last hT hD q, add_div] at he
  rw [coverageLoss_eq_internalRoots hA hb hT hq]
  linarith only [he]

end RiemannResearch.Analysis.SignedCoverageRanks
