import RiemannResearch.Analysis.MellinSampleCauchyLimit
import RiemannResearch.Analysis.MellinSampleBoxes
import RiemannResearch.Analysis.MellinSampleLabels
import RiemannResearch.Analysis.MellinSampleLogIntegral
import RiemannResearch.Analysis.MellinSampleLevels
import RiemannResearch.Analysis.MellinSampleTransfer
import RiemannResearch.Analysis.MellinSampleCriteria
import RiemannResearch.Analysis.MellinSampleEntire

/-!
# Sampling criteria using a single zero-count estimate

Source: *Mellin sampling at zeta ordinates*, pp. 6–8. Both the moving
sublevel and strict sign sets use the same uniform Jensen bound. The
fixed-width count follows from the Cauchy profiles under RH.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace RiemannResearch.Analysis.UnitProbe.MellinSampling
open MellinSampleTransfer PoissonWindow

theorem sign_boundary {P Q : Law} (hn : P ≠ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      Boundary (fun t => 0 < gap P Q t) R C := by
  obtain ⟨B,δ,hB,hδ,h⟩ := gap_levels hn
  refine ⟨B+1, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with R hR h1
  obtain ⟨s,hs,hc⟩ := hR 0 (by simpa using hδ.le)
  refine ⟨s, fun x hx => ((hs x).mp hx).1, ?_, by linarith⟩
  intro x y hx hxy hy hdiff
  have ha : ∃ z ∈ Icc x y, gap P Q z = 0 := by
    have hf := (continuous_real_gap P Q).continuousOn (s := Icc x y)
    by_cases h : 0 < gap P Q x
    · have hh : gap P Q y ≤ 0 := le_of_not_gt fun H => hdiff (iff_of_true h H)
      exact intermediate_value_Icc' hxy hf ⟨hh,h.le⟩
    · have hh : 0 < gap P Q y := by
        by_contra H
        exact hdiff (iff_of_false h H)
      exact intermediate_value_Icc hxy hf ⟨le_of_not_gt h,hh.le⟩
  obtain ⟨z,hz,he⟩ := ha
  exact ⟨z, (hs z).mpr ⟨⟨hx.trans_le hz.1,hz.2.trans_lt hy⟩,he⟩,hz⟩

theorem level_boundary {P Q : Law} (hn : P ≠ Q) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      Boundary (fun t => |gap P Q t| ≤ Real.exp (-b * R)) R C := by
  obtain ⟨B,δ,hB,hδ,h⟩ := gap_levels hn
  have he : Tendsto (fun R => Real.exp (-b * R)) atTop (𝓝 0) := by
    have ha : Tendsto (fun R : ℝ => b * R) atTop atTop := tendsto_id.const_mul_atTop hb
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ha
  refine ⟨2*B+1, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), he.eventually (gt_mem_nhds hδ)]
    with R hR h1 hsmall
  let c := Real.exp (-b * R)
  have hs : |c| ≤ δ := (abs_of_pos (Real.exp_pos _)).trans_le hsmall.le
  obtain ⟨s,hs',hcs⟩ := hR c hs
  obtain ⟨t,ht',hct⟩ := hR (-c) (by rwa [abs_neg])
  refine ⟨s ∪ t, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hm | hm
    · exact ((hs' z).mp hm).1
    · exact ((ht' z).mp hm).1
  · intro x y hx hxy hy hdiff
    have ha : ∃ z ∈ Icc x y, |gap P Q z| = c := by
      have hf := (continuous_real_gap P Q).abs.continuousOn (s := Icc x y)
      by_cases h : |gap P Q x| ≤ c
      · have hh : c < |gap P Q y| := lt_of_not_ge fun H => hdiff (iff_of_true h H)
        exact intermediate_value_Icc hxy hf ⟨h,hh.le⟩
      · have hh : |gap P Q y| ≤ c := by
          by_contra H
          exact hdiff (iff_of_false h H)
        exact intermediate_value_Icc' hxy hf ⟨hh, (lt_of_not_ge h).le⟩
    obtain ⟨z,hz,he⟩ := ha
    have hz' : z ∈ Ioo 0 R := ⟨hx.trans_le hz.1,hz.2.trans_lt hy⟩
    refine ⟨z, Finset.mem_union.mpr ?_, hz⟩
    rcases le_total 0 (gap P Q z) with h | h
    · exact Or.inl ((hs' z).mpr ⟨hz', (abs_of_nonneg h).symm.trans he⟩)
    · rw [abs_of_nonpos h] at he
      exact Or.inr ((ht' z).mpr ⟨hz', by linarith⟩)
  · have hcard : ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + (t.card : ℝ) := by
      exact_mod_cast Finset.card_union_le s t
    linarith

theorem actual_small_boxes (rh : RiemannHypothesis) : SmallBoxes := by
  apply boxes_of_majorants
  intro δ hd ε he
  obtain ⟨g,hg,h0,h1,hi⟩ := MellinSampleCauchy.majorant_in_span hd he
  obtain ⟨F,hF,ht⟩ := MellinSampleCauchy.realized_of_mem rh hg
  exact ⟨MellinSampleCauchy.test g,F,_,h0,h1,hF,ht,hi⟩

theorem levels_of_rh (rh : RiemannHypothesis) {P Q : Law} (hn : P ≠ Q) : Levels (gap P Q) where
  log_integral := gap_log_integral hn
  levels b hb := by
    obtain ⟨C,hC,hf⟩ := level_boundary hn hb
    apply variable_boundary_endpoint_of_boxes (actual_small_boxes rh)
      (fun R u => |gap P Q u| ≤ Real.exp (-b * R)) hC
    filter_upwards [hf] with R hR
    exact ⟨measurableSet_le (continuous_real_gap P Q).abs.measurable measurable_const, hR⟩

theorem small_values (rh : RiemannHypothesis) {P Q : Law} (hn : P ≠ Q) (c : ℝ) (hc : 0 < c) :
    Tendsto (fraction (fun u => |gap P Q u| ≤ Real.exp (-c * u))) atTop (𝓝 0) :=
  thin_of_levels (levels_of_ne hn (levels_of_rh rh hn)) c hc

end RiemannResearch.Analysis.UnitProbe.MellinSampling
