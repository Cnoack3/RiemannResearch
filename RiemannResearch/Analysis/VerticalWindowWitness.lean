import RiemannResearch.Analysis.VerticalWindowCounts
import RiemannResearch.Analysis.VerticalWindowCofinality
import RiemannResearch.Analysis.XiFirstOrdinateCertificate
import RiemannResearch.Analysis.XiEvenGridZeroWindow
import RiemannResearch.Analysis.MontgomeryFixedAnchorFejer

/-!
# A certified positive width up to a new cutoff

Separate three successive brackets by two zero-free corridors. Windows
ending before the final cutoff can meet at most one bracket when the
width fits both corridors. Both ends of each corridor are accounted for.
-/

noncomputable section
open Zeta23 MeasureTheory Set Filter
open scoped Topology
namespace RiemannResearch.Analysis.VerticalWindows
open ActualZeroOrdinate XiFirstOrdinateCertificate XiEvenGridZeroWindow
open MontgomeryFixedAnchorFejer

theorem three_brackets {a b c d e T h : ℝ}
    (ha : 1 ≤ Ncount 0 a) (hb : Ncount 0 b ≤ 1)
    (hc : 2 ≤ Ncount 0 c) (hd : Ncount 0 d ≤ 2) (he : Ncount 0 e ≤ 3)
    (h₁ : h ≤ b - a) (h₂ : h ≤ d - c) (ht : T + h ≤ e) : V T h = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro t ⟨⟨_,hu⟩,hm⟩
  unfold delta at hm
  by_cases hta : t ≤ a
  · have h1 := (count_mono (show t + h ≤ b by linarith)).trans hb
    omega
  have hl := ha.trans (count_mono (le_of_not_ge hta))
  by_cases htc : t ≤ c
  · have h2 := (count_mono (show t + h ≤ d by linarith)).trans hd
    omega
  have hm' := hc.trans (count_mono (le_of_not_ge htc))
  have h3 := (count_mono (show t + h ≤ e by linarith)).trans he
  omega

theorem empty_of_three (rh : RiemannHypothesis) {T h : ℝ}
    (hw : h ≤ 3961 / 10000) (ht : Ncount 0 (T + h) ≤ 3) : V T h = ∅ := by
  have h1 : 1 ≤ Ncount 0 (359 / 25) := by
    classical
    obtain ⟨z,hz,_⟩ := unique_first_ordinate
    have hm : z ∈ cutoff 15 := by simp [hz]
    have hz' : z ∈ cutoff (359 / 25) := mem_cutoff.mpr
      ⟨(mem_cutoff.mp hm).1,(mem_cutoff.mp hm).2.1,(first_lt_359_div_25 hm).le⟩
    rw [count_eq_sum]
    exact le_trans (multiplicity_pos hz')
      (Finset.single_le_sum (f := zeroMult) (fun _ _ => Nat.zero_le _) hz')
  exact three_brackets h1 count_le_one_through_83_div_5 (two_le_count rh) (at_most_two rh)
    ht (by linarith) (by linarith) le_rfl

/-- Explicit widths. The endpoint condition is on the end of the last window. -/
theorem empty_through_2583 (rh : RiemannHypothesis) {T h : ℝ}
    (hw : h ≤ 3961 / 10000) (ht : T + h ≤ 2583 / 100) : V T h = ∅ :=
  empty_of_three rh hw ((count_mono ht).trans (at_most_three rh))

/-- The cutoff itself may be the right endpoint when the width is taken
sufficiently small. This uses a right buffer, without clipping the windows. -/
theorem empty_full_cutoff (rh : RiemannHypothesis) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, V (2583 / 100) h = ∅ := by
  filter_upwards [eventually_fine (2583 / 100), small (by norm_num : (0:ℝ) < 3961 / 10000)]
    with h f hh
  apply empty_of_three rh hh.le
  apply le_trans _ (at_most_three rh)
  rw [count_eq_sum,count_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg f.buffer (fun _ _ _ => Nat.zero_le _)

theorem positive_width (rh : RiemannHypothesis) {T : ℝ} (ht : 0 < T) (hu : T ≤ 2583 / 100) :
    ∃ h : ℝ, 0 < h ∧ h ≤ T ∧ volume.real (V T h) < h := by
  obtain ⟨h,f,hw,hv⟩ := ((eventually_fine T).and ((small ht).and (empty_full_cutoff rh))).exists
  have hs := V_mono hu h
  rw [hv] at hs
  refine ⟨h,f.pos,hw.le,?_⟩
  simpa [Set.eq_empty_of_subset_empty hs] using f.pos

theorem simple_through_2583 (rh : RiemannHypothesis) :
    ∀ z ∈ cutoff (2583 / 100), zeroMult z = 1 := by
  obtain ⟨h,f,hv⟩ := ((eventually_fine (2583 / 100)).and (empty_full_cutoff rh)).exists
  have he := f.lt_iff.mp (by simpa [hv] using f.pos)
  exact fun z hz => ((bad_eq_zero_iff _).mp he z hz).2

/-- info: 'RiemannResearch.Analysis.VerticalWindows.empty_through_2583' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empty_through_2583

/-- info: 'RiemannResearch.Analysis.VerticalWindows.positive_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positive_width

/-- info: 'RiemannResearch.Analysis.VerticalWindows.simple_through_2583' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms simple_through_2583

end RiemannResearch.Analysis.VerticalWindows
