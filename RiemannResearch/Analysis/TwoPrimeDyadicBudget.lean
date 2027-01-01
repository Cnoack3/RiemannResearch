import RiemannResearch.Analysis.TwoPrimeMellinLaw
import RiemannResearch.Analysis.MellinSampleMass
import RiemannResearch.Analysis.MellinSampleTransfer
import RiemannResearch.Analysis.MellinSampleBoxes
import RiemannResearch.Analysis.MellinSampleEndpoints
import RiemannResearch.Analysis.MellinSampleSmall
import RiemannResearch.Analysis.MellinSampleRigidity
import RiemannResearch.Analysis.AriasRodgersHeightCondition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp

/-! A lower bound for the volume of a sublevel set on a dyadic shell
from small values at the actual ordinates in its middle half.
For (22) of *Page12_Positive_Samples*, p. 5, sum the resulting costs over
disjoint half-open shells. The threshold may vary between shells. -/

noncomputable section

open Filter Set MeasureTheory Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.UnitProbe.TwoPrime

open MellinSampling MellinSampleTransfer MellinSamplePositive
open AriasRodgersHeight ActualZeroOrdinate ThreePrimeFirstGap
open MontgomeryPositiveGap MicroscopicRankCover

/-- The two levels at the moving threshold and a single extra cut
at the left endpoint still have a linear boundary budget. -/
private theorem clipped_boundary {P Q : Law} (hn : P ≠ Q)
    {e : ℝ → ℝ} (he : ∀ T, 0 ≤ e T) (ht : Tendsto e atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      Boundary (fun t => 4 / 7 * T ≤ t ∧ |vGap P Q t| ≤ e T) T C := by
  classical
  obtain ⟨B, δ, hB, hδ, h⟩ := vGap_levels hn
  refine ⟨2 * B + 2, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), ht.eventually (gt_mem_nhds hδ)]
    with T hT h1 hsmall
  let c := e T
  have hs : |c| ≤ δ := (abs_of_nonneg (he T)).trans_le hsmall.le
  obtain ⟨s, hs', hcs⟩ := hT c hs
  obtain ⟨t, ht', hct⟩ := hT (-c) (by rwa [abs_neg])
  refine ⟨insert (4 / 7 * T) (s ∪ t), ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨by linarith, by linarith⟩
    rcases Finset.mem_union.mp hz with hm | hm
    · exact ((hs' z).mp hm).1
    · exact ((ht' z).mp hm).1
  · intro x y hx hxy hy hne
    by_cases hcut : x ≤ 4 / 7 * T ∧ 4 / 7 * T ≤ y
    · exact ⟨_, Finset.mem_insert_self _ _, hcut⟩
    have hlow : 4 / 7 * T ≤ x ↔ 4 / 7 * T ≤ y :=
      ⟨fun h => h.trans hxy, fun h => le_of_not_gt fun h' => hcut ⟨h'.le, h⟩⟩
    have hdiff : ¬ (|vGap P Q x| ≤ c ↔ |vGap P Q y| ≤ c) :=
      fun h => hne (and_congr hlow h)
    have ha : ∃ z ∈ Icc x y, |vGap P Q z| = c := by
      have hf := (continuous_real_vGap P Q).abs.continuousOn (s := Icc x y)
      by_cases h : |vGap P Q x| ≤ c
      · have hh : c < |vGap P Q y| := lt_of_not_ge fun H => hdiff (iff_of_true h H)
        exact intermediate_value_Icc hxy hf ⟨h, hh.le⟩
      · have hh : |vGap P Q y| ≤ c := by
          by_contra H
          exact hdiff (iff_of_false h H)
        exact intermediate_value_Icc' hxy hf ⟨hh, (lt_of_not_ge h).le⟩
    obtain ⟨z, hz, hzv⟩ := ha
    have hz' : z ∈ Ioo 0 T := ⟨hx.trans_le hz.1, hz.2.trans_lt hy⟩
    refine ⟨z, Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_)), hz⟩
    rcases le_total 0 (vGap P Q z) with h | h
    · exact Or.inl ((hs' z).mpr ⟨hz', (abs_of_nonneg h).symm.trans hzv⟩)
    · rw [abs_of_nonpos h] at hzv
      exact Or.inr ((ht' z).mpr ⟨hz', by linarith⟩)
  · have hcard : ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + (t.card : ℝ) := by
      exact_mod_cast Finset.card_union_le s t
    have hins : ((insert (4 / 7 * T) (s ∪ t)).card : ℝ) ≤ ((s ∪ t).card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le (4 / 7 * T) (s ∪ t)
    linarith

/-- For every sufficiently large good radius, a small gap at all ordinates
in the middle half of the shell forces a small gap on a set of length ≥ R / 4.
The frequency of good radii is unrestricted. -/
theorem sublevel_volume (rh : RiemannHypothesis) {P Q : Law} (hn : P ≠ Q)
    {ε : ℝ → ℝ} (he : ∀ R, 0 ≤ ε R) (ht : Tendsto ε atTop (𝓝 0))
    {Good : ℝ → Prop}
    (hs : ∀ᶠ R : ℝ in atTop, Good R → ∀ j : ℕ,
      5 / 4 * R ≤ ordinate j → ordinate j ≤ 7 / 4 * R → |vGap P Q (ordinate j)| ≤ ε R) :
    ∀ᶠ R : ℝ in atTop, Good R →
      R / 4 ≤ volume.real (Ico R (2 * R) ∩ {x | |vGap P Q x| ≤ ε R}) := by
  classical
  let p : ℝ → ℝ → Prop := fun T t => 4 / 7 * T ≤ t ∧ |vGap P Q t| ≤ ε (4 / 7 * T)
  have hscale : Tendsto (fun T : ℝ => 4 / 7 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4 / 7)
  obtain ⟨C, hC, hB⟩ := clipped_boundary hn (e := fun T => ε (4 / 7 * T))
    (fun _ => he _) (ht.comp hscale)
  have hp : ∀ᶠ T : ℝ in atTop, MeasurableSet {t | p T t} ∧ Boundary (p T) T C := by
    filter_upwards [hB] with T hT
    refine ⟨?_, hT⟩
    change MeasurableSet (Ici (4 / 7 * T) ∩ {t | |vGap P Q t| ≤ ε (4 / 7 * T)})
    exact measurableSet_Ici.inter
      (measurableSet_le (continuous_real_vGap P Q).abs.measurable measurable_const)
  have hlim := MellinSampleSmall.transfer_of_endpoints
    (variable_boundary_endpoint_of_boxes (actual_small_boxes rh) p hC hp)
  have hnt := (count_ratio (x := 5 / 7) (by norm_num)).eventually
    (gt_mem_nhds (show (5 : ℝ) / 7 < 3 / 4 by norm_num))
  have hN := count_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  have htr := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))
  have htT : Tendsto (fun R : ℝ => 7 / 4 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 7 / 4)
  filter_upwards [hs, eventually_gt_atTop (0 : ℝ), htT.eventually hnt,
    htT.eventually hN, htT.eventually htr] with R hRs hR hn' hp' hv hgood
  let T := 7 / 4 * R
  have hback : 4 / 7 * T = R := by unfold T; ring
  have htratio : (Ncount 0 (5 / 7 * T) : ℝ) / Ncount 0 T < 3 / 4 := hn'
  have hpos : 0 < (Ncount 0 T : ℝ) := hp'
  have hvol : fraction (p T) T - volume.real (part (p T) 0 T) / T < 1 / 16 := hv
  have hcover : Finset.range (Ncount 0 T) ⊆
      Finset.range (Ncount 0 (5 / 7 * T)) ∪ hits (p T) T := by
    intro j hj
    have hhi := (ordinate_le_iff_count j T).mpr (Finset.mem_range.mp hj)
    by_cases h : ordinate j ≤ 5 / 7 * T
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr ((ordinate_le_iff_count _ _).mp h))
    · apply Finset.mem_union_right _
      refine (mem_hits _ _ _).mpr ⟨hhi, ?_⟩
      change 4 / 7 * T ≤ ordinate j ∧ |vGap P Q (ordinate j)| ≤ ε (4 / 7 * T)
      rw [hback]
      have hlo : 5 / 4 * R ≤ ordinate j := by unfold T at h; linarith
      exact ⟨by linarith, hRs hgood j hlo hhi⟩
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  simp only [Finset.card_range] at hcard
  have hc : (Ncount 0 T : ℝ) ≤
      (Ncount 0 (5 / 7 * T) : ℝ) + ((hits (p T) T).card : ℝ) := by exact_mod_cast hcard
  have hf : 1 / 4 ≤ fraction (p T) T := by
    unfold fraction
    rw [le_div_iff₀ hpos]
    rw [div_lt_iff₀ hpos] at htratio
    linarith
  have hg : 3 / 16 ≤ volume.real (part (p T) 0 T) / T := by linarith
  rw [le_div_iff₀ (by unfold T; positivity : 0 < T)] at hg
  refine le_trans (b := volume.real (part (p T) 0 T)) ?_ ?_
  · have ht' : R / 4 ≤ 3 / 16 * T := by unfold T; linarith
    exact ht'.trans hg
  · apply measureReal_mono
    · intro x hx
      have hxt : x ≤ T := hx.1.2
      have hlo : 4 / 7 * T ≤ x := hx.2.1
      have hh : |vGap P Q x| ≤ ε (4 / 7 * T) := hx.2.2
      rw [hback] at hlo hh
      exact ⟨⟨hlo, by unfold T at hxt; linarith⟩, hh⟩
    · exact ne_of_lt ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ico]))




private theorem dyadic_budget_one {F : ℝ → ℝ} {M v : ℝ}
    (hM : 0 < M) (hv : 0 < v) (hf : Measurable F) (hn : ∀ᵐ x, F x ≠ 0)
    (hi : Integrable (MellinSampleSmall.logWeight F M v)) {a R : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (ha2 : a ≤ M ^ 2) (hR : v ≤ R)
    (hs : R / 4 ≤ volume.real (Ico R (2 * R) ∩ {x | |F x| ≤ a})) :
    ‖-Real.log a / R‖ ≤
      40 * (∫ x in Ico R (2 * R) ∩ {x | |F x| ≤ a},
        |MellinSampleSmall.logWeight F M v x|) := by
  let S := Ico R (2 * R) ∩ {x | |F x| ≤ a}
  have hR0 := hv.trans_le hR
  have hL : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.le ha1)
  have hL2 : Real.log a ≤ 2 * Real.log M := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log ha ha2
  have hm : MeasurableSet S :=
    measurableSet_Ico.inter (measurableSet_le hf.abs measurable_const)
  have hfin : volume S ≠ ⊤ := by
    have hsub : S ⊆ Icc R (2 * R) := fun _ hx => ⟨hx.1.1, hx.1.2.le⟩
    exact (lt_of_le_of_lt (measure_mono hsub) isCompact_Icc.measure_lt_top).ne
  let c := -Real.log a / (10 * R ^ 2)
  have hc : 0 ≤ c := div_nonneg hL (by positivity)
  have hI : (∫ _x in S, c) ≤ ∫ x in S, |MellinSampleSmall.logWeight F M v x| := by
    refine setIntegral_mono_on_ae (integrableOn_const hfin) hi.abs.integrableOn hm ?_
    filter_upwards [hn] with x hx
    intro hxS
    have hlow := hR0.trans_le hxS.1.1
    have hhigh := hxS.1.2.le
    have hlg := Real.log_le_log (abs_pos.mpr hx) (show |F x| ≤ a from hxS.2)
    have hb : -Real.log a ≤ 2 * Real.log (M / |F x|) := by
      rw [Real.log_div hM.ne' (abs_pos.mpr hx).ne']
      linarith only [hL2, hlg]
    have hd : x ^ 2 + v ^ 2 ≤ 5 * R ^ 2 := by
      linarith only [pow_le_pow_left₀ hlow.le hhigh 2, pow_le_pow_left₀ hv.le hR 2]
    apply le_trans _ (le_abs_self _)
    unfold c MellinSampleSmall.logWeight
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hd hL,
      mul_le_mul_of_nonneg_right hb (sq_nonneg R)]
  rw [setIntegral_const, smul_eq_mul] at hI
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hL hR0.le)]
  calc
    -Real.log a / R = 40 * (R / 4 * c) := by
      unfold c
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hs hc).trans hI) (by norm_num)

/-- If the small-value sets fill at least a quarter of each selected dyadic
block, integrability of the logarithmic weight bounds the sum over those blocks. -/
theorem budget_sum {F : ℝ → ℝ} {M v : ℝ}
    (hM : 0 < M) (hv : 0 < v) (hf : Measurable F) (hn : ∀ᵐ x, F x ≠ 0)
    (hi : Integrable (MellinSampleSmall.logWeight F M v))
    {ε : ℝ → ℝ} (he : ∀ R, 0 < ε R) (ht : Tendsto ε atTop (𝓝 0))
    {Good : ℝ → Prop} [DecidablePred Good]
    (hs : ∀ᶠ R : ℝ in atTop, Good R →
      R / 4 ≤ volume.real (Ico R (2 * R) ∩ {x | |F x| ≤ ε R})) :
    Summable (fun j : ℕ =>
      if Good ((2 : ℝ) ^ j) then -Real.log (ε ((2 : ℝ) ^ j)) / (2 : ℝ) ^ j else 0) := by
  let S (j : ℕ) :=
    Ico ((2 : ℝ) ^ j) (2 * (2 : ℝ) ^ j) ∩ {x | |F x| ≤ ε ((2 : ℝ) ^ j)}
  have hm (j : ℕ) : MeasurableSet (S j) :=
    measurableSet_Ico.inter (measurableSet_le hf.abs measurable_const)
  have sep (i j : ℕ) (h : i < j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hub : 2 * (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
      rw [mul_comm, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
    exact (not_lt_of_ge hy.1.1) (hx.1.2.trans_le hub)
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact sep i j hlt
    · exact (sep j i hgt).symm
  have hsum := (hasSum_integral_iUnion hm hd hi.abs.integrableOn).summable
  apply (hsum.mul_left (40 : ℝ)).of_norm_bounded_eventually_nat
  have hp : Tendsto (fun j : ℕ => (2 : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hp.eventually hs, hp.eventually (eventually_ge_atTop v),
    (ht.comp hp).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    (ht.comp hp).eventually (gt_mem_nhds (show 0 < M ^ 2 by positivity))] with j hj hR h1 h2
  by_cases hg : Good ((2 : ℝ) ^ j)
  · rw [if_pos hg]
    exact dyadic_budget_one hM hv hf hn hi (he _) h1.le h2.le hR (hj hg)
  · rw [if_neg hg, norm_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)

end RiemannResearch.Analysis.UnitProbe.TwoPrime
