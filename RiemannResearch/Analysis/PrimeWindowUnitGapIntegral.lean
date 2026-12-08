import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.ActualVoidGapShortfall
import RiemannResearch.Analysis.ActualVoidGapTransfer
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.FiniteStrictTail
import RiemannResearch.Analysis.PrimeWindowFredholmCriterion
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The unit signed contour moment from consecutive gaps of width at most one

Integrating the strict survival function of adjacent occurrence labels up to one
truncates every genuine gap at one. Combining this finite identity with the
signed contour and the zero-count asymptotic leaves a single bounded integral.
The arithmetic input for the sine value is the comparison of this integral
with the stationary sine void. For the distinction between uniformly translated
windows and spacings sampled at occurrence labels, see Arias de Reyna and
Rodgers, Theorem 2 and §5.2, https://arxiv.org/abs/2311.13441.
-/

noncomputable section

open Filter MeasureTheory Set Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.PrimeCountingWindow

open ActualZeroOrdinate MontgomeryPositiveGap

/-- The clipped starts omitted from the fitted void occupy exactly the lesser
of the window width and the final segment after the last genuine ordinate. -/
theorem clippedVoid_eq_fitted_add_last {A T h : ℝ} (hA : 0 < A) (hb : cutoff A = ∅)
    (hh : 0 ≤ h) {n : ℕ} (hn : Ncount 0 T = n + 1) :
    clippedVoid T h = primeVoidFraction A T h + min h (T - cutoffOrdinate T n) / T := by
  let y := cutoffOrdinate T n
  let E := {t : ℝ | t ∈ Ioo 0 (T - h) ∧ primePrefix A (t + h) = primePrefix A t}
  let B := Ioc (max (T - h) y) T
  let Z := {t : ℝ | clippedLabelCount T h t = 0} ∩ Ioc 0 T
  have hin : n < Ncount 0 T := by omega
  have hy : 0 < y ∧ y ≤ T := cutoffOrdinate_bounds hin
  have fit {t : ℝ} (ht : t ∈ Ioo 0 (T - h)) :
      clippedLabelCount T h t = 0 ↔ primePrefix A (t + h) = primePrefix A t := by
    have hu : t + h ≤ T := (lt_sub_iff_add_lt.mp ht.2).le
    have htT := (le_add_of_nonneg_right hh : t ≤ t + h).trans hu
    have hc : Ncount 0 t ≤ Ncount 0 (t + h) := Ncount_mono le_rfl (le_add_of_nonneg_right hh)
    rw [clippedLabelCount, min_eq_right hu, min_eq_right htT, Nat.sub_eq_zero_iff_le,
      primePrefix_eq_count hA hb, primePrefix_eq_count hA hb, Nat.cast_inj]
    omega
  have terminal {t : ℝ} (ht : t ∈ Ioc 0 T) (hu : T - h < t) :
      clippedLabelCount T h t = 0 ↔ y ≤ t := by
    have hfull : T ≤ t + h := by linarith
    have hc := cutoffOrdinate_le_iff_lt_Ncount (b := t) hin
    rw [min_eq_right ht.2] at hc
    have hN : Ncount 0 t ≤ Ncount 0 T := Ncount_mono le_rfl ht.2
    change clippedLabelCount T h t = 0 ↔ cutoffOrdinate T n ≤ t
    rw [clippedLabelCount, min_eq_left hfull, min_eq_right ht.2, Nat.sub_eq_zero_iff_le, hc]
    omega
  have he : Z =ᵐ[volume] (E ∪ B : Set ℝ) := by
    filter_upwards [volume.ae_ne (T - h), volume.ae_ne y] with t htne hty
    apply propext
    change (clippedLabelCount T h t = 0 ∧ t ∈ Ioc 0 T) ↔
      (t ∈ Ioo 0 (T - h) ∧ primePrefix A (t + h) = primePrefix A t) ∨
      t ∈ Ioc (max (T - h) y) T
    constructor
    · rintro ⟨hz, ht⟩
      rcases lt_or_gt_of_ne htne with hu | hu
      · exact Or.inl ⟨⟨ht.1, hu⟩, (fit ⟨ht.1, hu⟩).mp hz⟩
      · exact Or.inr ⟨max_lt hu (lt_of_le_of_ne ((terminal ht hu).mp hz) hty.symm), ht.2⟩
    · rintro (⟨ht, hz⟩ | ⟨ht, htT⟩)
      · exact ⟨(fit ht).mpr hz, ht.1, by linarith [ht.2]⟩
      · obtain ⟨hu, hyt⟩ := max_lt_iff.mp ht
        have hpos := hy.1.trans hyt
        exact ⟨(terminal ⟨hpos, htT⟩ hu).mpr hyt.le, hpos, htT⟩
  have hdis : Disjoint E B := Set.disjoint_left.mpr fun t ht hB =>
    (not_lt.mpr (le_max_left (T-h) y)) (hB.1.trans ht.1.2)
  have hfin : volume E ≠ ⊤ := ne_top_of_le_ne_top (by simp : volume (Ioo 0 (T-h)) ≠ ⊤)
    (measure_mono (fun _ hx => hx.1))
  have hlen : volume.real B = min h (T - y) := by
    rw [show B = Ioc (max (T-h) y) T from rfl,
      Real.volume_real_Ioc_of_le (max_le (sub_le_self _ hh) hy.2)]
    by_cases h : T - h ≤ y
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left (le_of_not_ge h), min_eq_left (by linarith)]
      ring
  change volume.real Z / T = volume.real E / T + min h (T - y) / T
  rw [measureReal_congr he, measureReal_union hdis (show MeasurableSet B from measurableSet_Ioc)
    hfin (by simp [B]), hlen, add_div]

/-- Finite-height formula for the absolute deviation of the actual clipped
signed contour. Only shortfalls of genuinely consecutive labels occur. -/
theorem primeWindowAbsoluteDeviation_eq_adjacentShortfall {A T q : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hq : 0 ≤ q) (hwidth : q / unfoldingScale T ≤ A) :
    primeWindowAbsoluteDeviation A T (q / unfoldingScale T) =
      1 - (Ncount 0 T : ℝ) * q / (T * unfoldingScale T) +
        2 * genuineGapShortfall T q / (T * unfoldingScale T) := by
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have hh := div_nonneg hq hs.le
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hbase : Ncount 0 A = 0 := by simp only [count_eq_sum A, hb, Finset.sum_empty]
  have hfirst : A < cutoffOrdinate T 0 := by
    apply lt_of_not_ge
    intro h
    have hn0 := (cutoffOrdinate_le_iff_lt_Ncount (b := A) hN).mp h
    have hle : Ncount 0 (min T A) ≤ Ncount 0 A := Ncount_mono le_rfl (min_le_right _ _)
    omega
  have hhead : q ≤ unfoldingScale T * cutoffOrdinate T 0 := by
    simpa only [mul_comm] using (div_le_iff₀ hs).mp (hwidth.trans hfirst.le)
  let b := T - cutoffOrdinate T n
  have hbd : boundaryGapShortfall T q = max (q - unfoldingScale T * b) 0 := by
    unfold boundaryGapShortfall unfoldedAugmentedGap augmentedCutoffGap
    rw [cutoffOrdinate_at_count, hn]
    simp only [augmentedGapStart, sub_zero, max_eq_right (sub_nonpos.mpr hhead), zero_add, b]
  have ht : unfoldingScale T * min (q / unfoldingScale T) b +
      max (q - unfoldingScale T * b) 0 = q := by
    by_cases h : q / unfoldingScale T ≤ b
    · have hc : q ≤ unfoldingScale T * b := by
        simpa only [mul_comm] using (div_le_iff₀ hs).mp h
      rw [min_eq_left h, max_eq_right (sub_nonpos.mpr hc), add_zero]
      field_simp
    · have hc : unfoldingScale T * b ≤ q := by
        simpa only [mul_comm] using (le_div_iff₀ hs).mp (le_of_not_ge h)
      rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.mpr hc)]
      ring
  have hg := genuineGapShortfall_eq_void hA hb hT hN hq
  rw [hbd] at hg
  rw [primeWindowAbsoluteDeviation_eq_clipped hA hb (zero_lt_one.trans hT) hh,
    windowBinomialMoment_one_eq_height hA hb hh hwidth, clippedVoid_eq_fitted_add_last hA hb hh hn]
  change (Ncount 0 T : ℝ) * (q / unfoldingScale T) / T - 1 +
    2 * (unfoldedVoid A T q + min (q / unfoldingScale T) b / T) = _
  field_simp [hs.ne', (zero_lt_one.trans hT).ne']
  nlinarith only [hg, ht]

/-- Exact truncated length of all genuine adjacent gaps, including length-zero
gaps. The two observation-boundary segments are excluded. -/
theorem consecutiveSurvival_integral_add_shortfall {T q : ℝ} (hT : 1 < T)
    (hN : 0 < Ncount 0 T) (hq : 0 ≤ q) :
    (Ncount 0 T : ℝ) * (∫ u in (0 : ℝ)..q, consecutiveSurvival T u) +
      genuineGapShortfall T q = ((Ncount 0 T : ℝ) - 1) * q := by
  let I := Finset.range (Ncount 0 T - 1)
  let g := fun i => unfoldedAugmentedGap T (i + 1)
  have hs : 0 ≤ unfoldingScale T :=
    div_nonneg (Real.log_pos hT).le (by positivity)
  have hg (i : ℕ) : 0 ≤ g i :=
    mul_nonneg hs (sub_nonneg.mpr (cutoffOrdinate_monotone T (Nat.le_succ i)))
  have hf := FiniteStrictTail.integral_tail_add_shortfall I g hq (fun i _ => hg i)
  have hc (x : ℝ) : (Ncount 0 T : ℝ) * (x / (Ncount 0 T : ℝ)) = x := by
    field_simp [(Nat.cast_pos.mpr hN : 0 < (Ncount 0 T : ℝ)).ne']
  unfold consecutiveSurvival
  rw [intervalIntegral.integral_div, hc]
  simpa only [I, g, Finset.card_range, Nat.cast_sub (Nat.succ_le_of_lt hN),
    Nat.cast_one, strictCount, FiniteStrictTail.tail, genuineGapShortfall] using hf

private theorem survival_bounds (T u : ℝ) :
    0 ≤ consecutiveSurvival T u ∧ consecutiveSurvival T u ≤ 1 := by
  let I := Finset.range (Ncount 0 T - 1)
  let g := fun i => unfoldedAugmentedGap T (i + 1)
  change 0 ≤ FiniteStrictTail.tail I g u / (Ncount 0 T : ℝ) ∧
    FiniteStrictTail.tail I g u / (Ncount 0 T : ℝ) ≤ 1
  by_cases hz : Ncount 0 T = 0
  · simp [hz]
  have hn : 0 < (Ncount 0 T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  refine ⟨div_nonneg (FiniteStrictTail.tail_nonneg I g u) hn.le, (div_le_one hn).mpr ?_⟩
  apply (FiniteStrictTail.tail_le_card I g u).trans
  exact Nat.cast_le.mpr ((Finset.card_range _).le.trans (Nat.sub_le (Ncount 0 T) 1))

private theorem survival_intervalIntegrable (T : ℝ) :
    IntervalIntegrable (consecutiveSurvival T) volume 0 1 := by
  have hi := FiniteStrictTail.intervalIntegrable_tail_mul
    (Finset.range (Ncount 0 T - 1)) (fun i => unfoldedAugmentedGap T (i + 1))
    (fun _ => (1 : ℝ)) continuous_const 0 1
  change IntervalIntegrable (fun u => strictCount (Finset.range (Ncount 0 T - 1))
    (fun i => unfoldedAugmentedGap T (i + 1)) u / (Ncount 0 T : ℝ)) volume 0 1
  simpa only [strictCount, FiniteStrictTail.tail, mul_one,
    div_eq_mul_inv] using hi.mul_const ((Ncount 0 T : ℝ)⁻¹)

/-- At finite height, rational mesh values bound the whole unit survival
integral. The unnormalized width of the bracket telescopes to S(0)-S(1). -/
theorem consecutiveSurvival_unitMesh {m : ℕ} (hm : 0 < m) (T : ℝ) :
    let s := fun k : ℕ => consecutiveSurvival T ((k : ℝ) / m)
    let lower := ∑ k ∈ Finset.range m, s (k + 1)
    let upper := ∑ k ∈ Finset.range m, s k
    lower ≤ (m : ℝ) * (∫ u in (0 : ℝ)..1, consecutiveSurvival T u) ∧
      (m : ℝ) * (∫ u in (0 : ℝ)..1, consecutiveSurvival T u) ≤ upper ∧
      upper - lower = consecutiveSurvival T 0 - consecutiveSurvival T 1 ∧
      upper - lower ≤ 1 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : Antitone (consecutiveSurvival T) := by
    intro a b hab
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro i _
    by_cases h : b < unfoldedAugmentedGap T (i + 1)
    · simp [h, hab.trans_lt h]
    · simp only [if_neg h]
      split_ifs <;> norm_num
  let F := fun x : ℝ => consecutiveSurvival T (x / m)
  have hF : AntitoneOn F (Icc (0 : ℝ) (0 + (m : ℝ))) :=
    fun _ _ _ _ hab => ha (div_le_div_of_nonneg_right hab hm'.le)
  let s := fun k : ℕ => consecutiveSurvival T ((k : ℝ) / m)
  have ht : (∑ k ∈ Finset.range m, s k) - (∑ k ∈ Finset.range m, s (k + 1)) =
      consecutiveSurvival T 0 - consecutiveSurvival T 1 := by
    have hsum := (Finset.sum_range_succ s m).symm.trans (Finset.sum_range_succ' s m)
    simp only [s, Nat.cast_zero, zero_div, div_self hm'.ne'] at hsum ⊢
    linarith only [hsum]
  refine ⟨?_, ?_, ht, ht.trans_le ?_⟩
  · simpa only [F, zero_add, intervalIntegral.integral_comp_div _ hm'.ne', zero_div,
      div_self hm'.ne', smul_eq_mul] using hF.sum_le_integral
  · simpa only [F, zero_add, intervalIntegral.integral_comp_div _ hm'.ne', zero_div,
      div_self hm'.ne', smul_eq_mul] using hF.integral_le_sum
  · linarith only [(survival_bounds T 0).2, (survival_bounds T 1).1]

/-- The signed finite-height normalization error for the unit-width formula. -/
theorem unitAbsoluteDeviation_survival_error {A T : ℝ} (hA : 0 < A)
    (hb : cutoff A = ∅) (hT : 1 < T) (hN : 0 < Ncount 0 T)
    (hwidth : 1 / unfoldingScale T ≤ A) :
    let L := T * unfoldingScale T
    let S := ∫ u in (0 : ℝ)..1, consecutiveSurvival T u
    primeWindowAbsoluteDeviation A T (1 / unfoldingScale T) + 2 * S - 2 =
      ((Ncount 0 T : ℝ) / L - 1) * (1 - 2 * S) - 2 / L := by
  dsimp only
  have hs : 0 < unfoldingScale T := div_pos (Real.log_pos hT) (by positivity)
  have he := consecutiveSurvival_integral_add_shortfall hT hN (q := 1) zero_le_one
  rw [primeWindowAbsoluteDeviation_eq_adjacentShortfall hA hb hT hN zero_le_one hwidth]
  field_simp [hs.ne', (zero_lt_one.trans hT).ne']
  nlinarith only [he]

/-- The finite-height error in recovering the signed absolute moment from the
area under genuine gap survival tends to zero without a spacing hypothesis. -/
theorem primeWindowAbsoluteDeviation_add_twice_unitSurvival {A : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) :
    Tendsto (fun T : ℝ => primeWindowAbsoluteDeviation A T (1 / unfoldingScale T) +
      2 * (∫ u in (0 : ℝ)..1, consecutiveSurvival T u)) atTop (𝓝 2) := by
  let L := fun T : ℝ => T * unfoldingScale T
  let S := fun T : ℝ => ∫ u in (0 : ℝ)..1, consecutiveSurvival T u
  have hS (T : ℝ) : 0 ≤ S T ∧ S T ≤ 1 := by
    refine ⟨intervalIntegral.integral_nonneg_of_forall zero_le_one (fun u =>
      (survival_bounds T u).1), ?_⟩
    have hh := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (survival_intervalIntegrable T) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun u _ => (survival_bounds T u).2)
    simpa only [S, intervalIntegral.integral_const, sub_zero, one_smul] using hh
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / L T) atTop (𝓝 1) := by
    simpa only [L, unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have hs : Tendsto unfoldingScale atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const (by positivity : 0 < 2 * Real.pi)
  have hwidth : Tendsto (fun T : ℝ => 1 / unfoldingScale T) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  have hinv : Tendsto (fun T : ℝ => (L T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_atTop₀ hs)
  have habs : Tendsto (fun T : ℝ => |(Ncount 0 T : ℝ) / L T - 1|) atTop (𝓝 0) := by
    simpa using (hn.sub_const 1).abs
  have hprod : Tendsto (fun T : ℝ => ((Ncount 0 T : ℝ) / L T - 1) * (1 - 2 * S T))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ habs
    apply Eventually.of_forall
    intro T
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
    constructor <;> linarith only [(hS T).1, (hS T).2]
  have hl := (hprod.sub (hinv.const_mul 2)).add_const 2
  simp only [mul_zero, sub_zero, zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_count_pos,
    hwidth.eventually_lt_const hA] with T hT hN hw
  have he := unitAbsoluteDeviation_survival_error hA hb hT hN hw.le
  dsimp only [L, S]
  dsimp only at he
  rw [← div_eq_mul_inv (2 : ℝ) (T * unfoldingScale T)]
  linarith only [he]

/-- A scalar criterion for the sine value involving only survival at widths
between zero and one. No evaluation of the slope at the endpoints is needed. -/
theorem unitAbsoluteDeviation_iff_integratedConsecutiveSurvival {A z : ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅) :
    Tendsto (fun T : ℝ => primeWindowAbsoluteDeviation A T (1 / unfoldingScale T))
        atTop (𝓝 (2 * z)) ↔
      Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..1, consecutiveSurvival T u)
        atTop (𝓝 (1 - z)) := by
  have ht := primeWindowAbsoluteDeviation_add_twice_unitSurvival hA hb
  constructor
  · intro hm
    have hl := (ht.sub hm).div_const 2
    rw [show (2 - 2 * z) / 2 = 1 - z by ring] at hl
    apply hl.congr'
    exact Eventually.of_forall (fun T => by dsimp only; ring)
  · intro hs
    have hl := ht.sub (hs.const_mul 2)
    simpa only [add_sub_cancel_right, show 2 - 2 * (1 - z) = 2 * z by ring] using hl

/-- Pointwise convergence for almost every interior width suffices because the
actual survival is everywhere between zero and one. -/
theorem unitAbsoluteDeviation_of_interiorSurvival {A : ℝ} {S : ℝ → ℝ}
    (hA : 0 < A) (hb : cutoff A = ∅)
    (hs : ∀ᵐ u : ℝ, u ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun T : ℝ => consecutiveSurvival T u) atTop (𝓝 (S u)))
    (hmodel : (∫ u in (0 : ℝ)..1, S u) = 1 - sineFredholmVoid 1) :
    Tendsto (fun T : ℝ => primeWindowAbsoluteDeviation A T (1 / unfoldingScale T))
      atTop (𝓝 (2 * sineFredholmVoid 1)) := by
  apply (unitAbsoluteDeviation_iff_integratedConsecutiveSurvival hA hb).2
  rw [← hmodel]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall (fun T => (survival_intervalIntegrable T).def'.aestronglyMeasurable)
  · exact Eventually.of_forall (fun T => ae_of_all _ fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (survival_bounds T u).1]
      exact (survival_bounds T u).2)
  · exact intervalIntegrable_const
  · filter_upwards [hs, volume.ae_ne (1 : ℝ)] with u hu hne hmem
    rw [uIoc_of_le zero_le_one] at hmem
    exact hu ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩

/-- At unit unfolded width the additional void from deleting both outer
horizontal bands vanishes if their right-hand occurrence count is o(N(T)). -/
theorem endpointCreatedVoidFraction_unit_of_occurrenceDensity
    (hf : Tendsto (fun T : ℝ => bgstbEndpointCount T / (Ncount 0 T : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => endpointCreatedVoidFraction T (1 / unfoldingScale T))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun T : ℝ => (Ncount 0 T : ℝ) / (T * unfoldingScale T))
      atTop (𝓝 1) := by
    simpa only [unfoldingScale, mul_div_assoc] using tendsto_count_div_mainTerm
  have hu : Tendsto (fun T : ℝ => (1 / unfoldingScale T) * bgstbEndpointCount T / T)
      atTop (𝓝 0) := by
    apply (show Tendsto _ _ (𝓝 (0 : ℝ)) from by simpa using hf.mul hn).congr'
    filter_upwards [eventually_count_pos, eventually_gt_atTop (1 : ℝ)] with T hN hT
    have hc : (Ncount 0 T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN : 0 < (Ncount 0 T : ℝ)).ne'
    have hscale : unfoldingScale T ≠ 0 :=
      (div_pos (Real.log_pos hT) (by positivity : 0 < 2 * Real.pi)).ne'
    change bgstbEndpointCount T / (Ncount 0 T : ℝ) *
      ((Ncount 0 T : ℝ) / (T * unfoldingScale T)) =
      1 / unfoldingScale T * bgstbEndpointCount T / T
    field_simp [hc, hscale, (zero_lt_one.trans hT).ne']
  have hbounds := (eventually_gt_atTop (1 : ℝ)).mono fun T hT =>
    endpointCreatedVoidFraction_bounds (zero_lt_one.trans hT)
      (show 0 ≤ 1 / unfoldingScale T from div_nonneg zero_le_one
        (div_nonneg (Real.log_pos hT).le (by positivity)))
  exact squeeze_zero' (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2) hu

#print axioms primeWindowAbsoluteDeviation_eq_adjacentShortfall
#print axioms unitAbsoluteDeviation_iff_integratedConsecutiveSurvival

end RiemannResearch.Analysis.PrimeCountingWindow
