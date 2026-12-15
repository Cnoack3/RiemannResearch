import RiemannResearch.Analysis.ParetoGapSurvival
import RiemannResearch.Analysis.DyadicParetoGap
import RiemannResearch.Analysis.DyadicGapCoordinates
import RiemannResearch.Analysis.InfiniteDyadicPrimePath
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From rational lower bounds to the integrated survival distance

Source: Christian Noack's reflected Landau rows note, §3, 15 December 2026.
We use convergence of the means of the actual projections. No uniform
integrability of the decoded gaps is needed.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ParetoGap
open InfiniteDyadicPrimePath (count count_atTop)

theorem mean_projection {d : ℕ} (r : Fin d → ℤ) (a : Fin d → ℝ) :
    Tendsto (fun T => mean T (fun j => projection r a (realGap T j))) atTop
      (𝓝 (∑ i, a i)) := by
  simp only [projection, mean_sum, mean_mul]
  exact tendsto_finsetSum _ fun i _ => by simpa using (mean_gap (r i)).const_mul (a i)

theorem tail_mono (T : ℝ) (f : ℕ → ℝ) : Antitone (tail T f) := by
  intro s u h
  apply mean_mono
  intro j _
  split_ifs <;> norm_num
  linarith

theorem tail_nn (T : ℝ) (f : ℕ → ℝ) (s : ℝ) : 0 ≤ tail T f s := by
  apply mean_nonneg
  intro j _
  split <;> norm_num

theorem tail_integral (T : ℝ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    IntegrableOn (tail T f) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), tail T f s) = mean T f := by
  let g (j : ℕ) := (Ioo 0 (f j)).indicator (fun _ : ℝ => (1 : ℝ))
  have h (j : ℕ) : Integrable (g j) :=
    (integrableOn_const (C := (1 : ℝ))
      (by simp : volume (Ioo (0 : ℝ) (f j)) ≠ ⊤)).integrable_indicator
      measurableSet_Ioo
  have he : (Ioi 0).indicator (tail T f) =
      fun s => (∑ j ∈ Finset.range (count T), g j s) / (count T : ℝ) := by
    funext s
    by_cases hs : 0 < s
    · simp [Set.indicator, hs, g, tail, mean]
    · simp [Set.indicator, hs, g]
  have hg (j : ℕ) : (∫ s, g j s) = f j := by
    unfold g
    change (∫ s, (Ioo 0 (f j)).indicator (1 : ℝ → ℝ) s) = f j
    rw [integral_indicator_one measurableSet_Ioo]
    simp [Measure.real, Real.volume_Ioo, hf j]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, he]
    exact (integrable_finsetSum _ (fun j _ => h j)).div_const _
  rw [← integral_indicator measurableSet_Ioi, he, integral_div,
    integral_finsetSum _ (fun j _ => h j)]
  simp only [hg, mean]

def TailTarget (H : ℝ → ℝ) (m : ℝ) : Prop :=
  IntegrableOn H (Ioi 0) ∧ (∫ s in Ioi (0 : ℝ), H s) = m ∧
  ∀ s : ℝ, 0 < s → 0 ≤ H s ∧ ContinuousWithinAt H (Ioi s) s

theorem TailTarget.above {H : ℝ → ℝ} {m : ℝ} (h : TailTarget H m)
    {s b : ℝ} (hs : 0 < s) (hb : b < H s) : ∃ q : ℚ, s < q ∧ b < H q := by
  have hu := ((h.2.2 s hs).2).eventually (Ioi_mem_nhds hb)
  obtain ⟨u,hu',hu''⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp hu)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (mem_Ioi.mp hu')
  exact ⟨q,hq,hu'' ⟨hq,hq'⟩⟩

theorem TailTarget.right {H : ℝ → ℝ} {m : ℝ} (h : TailTarget H m) : RightTest H := by
  intro s hs b hb
  obtain ⟨u,hu,hb'⟩ := h.above (show 0 < (s : ℝ) by exact_mod_cast hs) hb
  exact ⟨u,by exact_mod_cast hu,hb'⟩

theorem integrated_tail {H : ℝ → ℝ} {m : ℝ} (h : TailTarget H m)
    {X : ℝ → ℕ → ℝ} (hn : ∀ᶠ T : ℝ in atTop, ∀ j, 0 ≤ X T j)
    (hm : Tendsto (fun T => mean T (X T)) atTop (𝓝 m))
    (hl : Lower (fun T => tail T (X T)) H) :
    Tendsto (fun T => ∫ s in Ioi (0 : ℝ), |tail T (X T) s - H s|) atTop (𝓝 0) := by
  let D (T s : ℝ) := max (H s - tail T (X T) s) 0
  have hD (T : ℝ) (ht : ∀ j, 0 ≤ X T j) :
      Integrable (D T) (volume.restrict (Ioi 0)) := by
    have hb := (h.1.aestronglyMeasurable.sub (tail_integral T _ ht).1.aestronglyMeasurable)
    apply h.1.mono' ((continuous_id.max continuous_const).comp_aestronglyMeasurable hb)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    change ‖D T s‖ ≤ H s
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _ : 0 ≤ D T s)]
    exact max_le (sub_le_self _ (tail_nn _ _ _)) (h.2.2 s hs).1
  have hd : Tendsto (fun T => ∫ s in Ioi (0 : ℝ), D T s) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := volume.restrict (Ioi (0 : ℝ))) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence H
    · exact hn.mono fun T ht => (hD T ht).aestronglyMeasurable
    · apply Eventually.of_forall
      intro T
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _ : 0 ≤ D T s)]
      exact max_le (sub_le_self _ (tail_nn _ _ _)) (h.2.2 s hs).1
    · exact h.1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    change 0 < s at hs
    apply tendsto_order.mpr
    constructor
    · exact fun a ha => Eventually.of_forall fun T => ha.trans_le (le_max_right _ _)
    intro a ha
    obtain ⟨q,hq,hb⟩ := h.above hs (sub_lt_self (H s) (half_pos ha))
    filter_upwards [hl q (by exact_mod_cast hs.trans hq) _ hb] with T ht
    apply max_lt _ ha
    linarith [(tail_mono T (X T)) hq.le]
  have hv := (hm.sub (tendsto_const_nhds (x := m))).add (hd.const_mul 2)
  rw [sub_self,mul_zero,add_zero] at hv
  apply hv.congr'
  filter_upwards [hn] with T ht
  obtain ⟨hi,he⟩ := tail_integral T _ ht
  have hi' := hD T ht
  have hdiff : Integrable (fun s => tail T (X T) s - H s) (volume.restrict (Ioi 0)) :=
    hi.sub h.1
  rw [← he, ← h.2.1, ← integral_sub hi h.1, ← integral_const_mul,
    ← integral_add hdiff (hi'.const_mul 2)]
  apply integral_congr_ae
  filter_upwards with s
  dsimp [D]
  rcases le_total (H s) (tail T (X T) s) with hu | hu
  · rw [max_eq_right (sub_nonpos.mpr hu), abs_of_nonneg (sub_nonneg.mpr hu)]; ring
  · rw [max_eq_left (sub_nonneg.mpr hu), abs_of_nonpos (sub_nonpos.mpr hu)]; ring

theorem integrated_projection_of_lower {E : Sites} (hE : HasTwo E) {d : ℕ}
    (r : Fin d → ℤ) {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    {H : ℝ → ℝ} (hh : TailTarget H (∑ i, a i))
    (hl : Lower (fun T => tail T (fun j => projection r a (rowGap E T j))) H) :
    Tendsto (fun T => ∫ s in Ioi (0 : ℝ),
      |tail T (fun j => projection r a (realGap T j)) s - H s|) atTop (𝓝 0) := by
  apply integrated_tail hh _ (mean_projection r a) ((projected_lower_iff hE r ha hh.right).mp hl)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T ht j
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i)
    (mul_nonneg (positive_scale ht).le (ActualOrdinatePath.edgeGap_nonneg _ _ _))

end RiemannResearch.Analysis.ParetoGap
