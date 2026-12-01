/-
Copyright (c) 2026 RiemannResearch contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RiemannResearch.Analysis.ActualBGSTBVerticalLog

/-!
# Regular contours for cumulative zeta excess increments

Finite coordinate exclusion lets the two rectangles share their horizontal
sides. Outward perturbation dominates the original increment at every
height and preserves multiplicity at a tied ordinate or abscissa.
-/

noncomputable section
open Complex Set Zeta23
namespace RiemannResearch.Analysis.ActualZeroOrdinate

private theorem increment_enlarge {T U l a s r : ℝ}
    (hTU : T ≤ U) (hla : l ≤ a) (has : a ≤ s) (hsr : s ≤ r) :
    rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s ≤
      rightLogExcessWindow 0 U l - rightLogExcessWindow 0 U r := by
  have hwindow := (rightLogExcessWindow_sub_bounds T U a s has).1
  have hpos := mul_nonneg (sub_nonneg.mpr has) (rightInclusiveWindow_nonneg T U s)
  have hheight : rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s ≤
      rightLogExcessWindow 0 U a - rightLogExcessWindow 0 U s := by
    rw [rightLogExcessWindow_split_height hTU a, rightLogExcessWindow_split_height hTU s]
    linarith only [hwindow, hpos]
  have hanti : Antitone (fun x => rightLogExcessWindow 0 U x) := by
    intro x y hxy
    unfold rightLogExcessWindow
    apply realSum_mono
    intro z _
    by_cases hi : 0 < z.im
    · simp only [if_pos hi]
      exact max_le_max_left _ (sub_le_sub_left hxy _)
    · simp [hi]
  exact hheight.trans (sub_le_sub (hanti hla) (hanti hsr))

/-- At every height and every pair of lines strictly inside (1/2,2),
arbitrarily small outward perturbations give a signed vertical upper bound
for the original cumulative increment, including all boundary ties.
One bottom height and one constant work for every such contour. -/
theorem exists_regular_zeta_vertical_majorant :
    ∃ H C : ℝ, H ∈ Ioo 4 5 ∧ 0 < C ∧ ∀ T a s δ : ℝ, 5 ≤ T → 1 / 2 < a →
      a ≤ s → s < 2 → 0 < δ → ∃ U l r : ℝ,
      U ∈ Ioo T (T+δ) ∧ l ∈ Ioo (a-δ) a ∧ r ∈ Ioo s (s+δ) ∧
      1 / 2 ≤ l ∧ r ≤ 2 ∧ zetaRegularRectangle H U l ∧ zetaRegularRectangle H U r ∧
      2 * Real.pi * (rightLogExcessWindow 0 T a - rightLogExcessWindow 0 T s) ≤
        zetaVerticalLog H U l - zetaVerticalLog H U r + (r-l) * (C * (1+Real.log U)) := by
  classical
  obtain ⟨H,hH,havoidH⟩ :=
    ((Ioo_infinite (by norm_num : (4:ℝ) < 5)).sdiff
      ((cutoff 5).finite_toSet.image Complex.im)).nonempty
  obtain ⟨C,hC,herr⟩ := exists_zeta_cumulative_adjacent_log_error H hH.1.le
  refine ⟨H,C,hH,hC,?_⟩
  intro T a s δ hT ha has hs hδ
  let S : Set ℂ := ↑(cutoff (T+δ))
  have hf : S.Finite := (cutoff (T+δ)).finite_toSet
  obtain ⟨U,hU,havoidU⟩ :=
    ((Ioo_infinite (show T < T+δ by linarith)).sdiff (hf.image Complex.im)).nonempty
  obtain ⟨l,hl,havoidl⟩ :=
    ((Ioo_infinite (max_lt (show a-δ < a by linarith) ha)).sdiff (hf.image Complex.re)).nonempty
  obtain ⟨r,hr,havoidr⟩ :=
    ((Ioo_infinite (lt_min (show s < s+δ by linarith) hs)).sdiff (hf.image Complex.re)).nonempty
  have hl0 := (le_max_right (a-δ) (1/2:ℝ)).trans hl.1.le
  have hr2 := hr.2.le.trans (min_le_right (s+δ) 2)
  have hlr : l ≤ r := hl.2.le.trans (has.trans hr.1.le)
  have hHU : H ≤ U := hH.2.le.trans (hT.trans hU.1.le)
  have hreg (x : ℝ) (hx : 1/2 ≤ x) (hx2 : x ≤ 2) (havoid : x ∉ Complex.re '' S) :
      zetaRegularRectangle H U x := by
    intro z hborder hz
    have hm := (zetaLinePoint_mem_rectangle_iff hx2 hHU z).mp (rectangleBorder_subset_rectangle _ _ hborder)
    have hz1 : z.re < 1 := lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
    have hz0 : 0 < z.re := by linarith [hm.1]
    have hzi : 0 < z.im := by linarith [hm.2.2.1,hH.1]
    have hzS : z ∈ S := mem_cutoff.mpr ⟨⟨hz,hz0,hz1⟩,hzi,hm.2.2.2.trans hU.2.le⟩
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff] at hborder
    rcases hborder with ((⟨_, he⟩ | ⟨he, _⟩) | ⟨_, he⟩) | ⟨he, _⟩
    · have hi : z.im = H := by simpa [zetaLinePoint] using he
      have hz5 : z ∈ cutoff 5 := mem_cutoff.mpr ⟨⟨hz,hz0,hz1⟩,hzi,hi.le.trans hH.2.le⟩
      exact havoidH ⟨z,hz5,hi⟩
    · exact havoid ⟨z,hzS,by simpa [zetaLinePoint] using he⟩
    · exact havoidU ⟨z,hzS,by simpa [zetaLinePoint] using he⟩
    · have hr' : z.re = 2 := by simpa [zetaLinePoint] using he
      linarith only [hr',hz1]
  have hrl := hreg l hl0 (hlr.trans hr2) havoidl
  have hrr := hreg r (hl0.trans hlr) hr2 havoidr
  refine ⟨U,l,r,hU,⟨(le_max_left _ _).trans_lt hl.1,hl.2⟩,
    ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩,hl0,hr2,hrl,hrr,?_⟩
  have hinc := increment_enlarge hU.1.le hl.2.le has hr.1.le
  have hmain := (abs_le.mp (herr U l r hHU hl0 hlr hr2 hrl hrr)).2
  linarith only [mul_le_mul_of_nonneg_left hinc (by positivity : 0 ≤ 2 * Real.pi), hmain]

end RiemannResearch.Analysis.ActualZeroOrdinate
