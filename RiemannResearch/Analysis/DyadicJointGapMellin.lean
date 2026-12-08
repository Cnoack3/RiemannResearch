import RiemannResearch.Analysis.DyadicReciprocalBoundary
import RiemannResearch.Analysis.DyadicSinePalmJointGapLaw

/-!
# Horizontal Mellin energy compared with consecutive dyadic gap events

The measured gap probability uses the actual neighbors of a uniformly sampled
zero occurrence in (Y,2Y]. The Mellin window averages full prefixes with
upper heights in [Y,2Y]. A cofinal upper comparison between these two
observables is an additional arithmetic hypothesis. At the critical eighth
power it bounds every horizontal-energy prefix with its exact coefficient.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.DyadicJointGapMellin
open ActualZeroOrdinate AriasRodgersSpacing ThreePrimeFirstGap SinePalmJointGap
open DyadicReciprocalMellin LowFrequencyMellinPrimeDetector

/-- Every strict lower bound for half the horizontal energy of a fixed
prefix eventually holds for every normalized positive dyadic average. -/
theorem eventually_prefix_lt_average {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s) (hu : (∫ s in (1 : ℝ)..2, w s) = 1)
    {H b : ℝ} (hb : b < horizontalEnergy H / 2) :
    ∀ᶠ Y : ℝ in atTop, b < average w score Y := by
  obtain ⟨c, hbc, hc⟩ := exists_between hb
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (eventually_prefixWitness_lt_scaled_contourResidual (A := 1) (by norm_num)
      ActualZeroReciprocalConstant.cutoff_one_empty hc)
  filter_upwards [eventually_ge_atTop (max 1 B)] with Y hY
  have hY1 := (le_max_left _ _).trans hY
  have hYp : 0 < Y := zero_lt_one.trans_le hY1
  have hm : (fun s => w s * c) ≤ᵐ[volume.restrict (Icc (1 : ℝ) 2)]
      (fun s => w s * score (Y * s)) := by
    change ∀ᵐ s ∂volume.restrict (Icc (1 : ℝ) 2), w s * c ≤ w s * score (Y * s)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [regular_ae hYp] with s hreg hs
    have hstep : Y ≤ Y * s := by nlinarith [mul_nonneg hYp.le (sub_nonneg.mpr hs.1)]
    exact mul_le_mul_of_nonneg_left
      (hB _ ((le_max_right _ _).trans (hY.trans hstep)) (hreg hs)).le (hn s hs)
  have hi := intervalIntegral.integral_mono_ae_restrict (by norm_num : (1 : ℝ) ≤ 2)
    ((hw.mul continuous_const).intervalIntegrable _ _) (score_integrable hw hY1) hm
  change (∫ s in (1 : ℝ)..2, w s * c) ≤ average w score Y at hi
  rw [intervalIntegral.integral_mul_const, hu, one_mul] at hi
  exact hbc.trans_le hi

/-- The slack is chosen first. There are arbitrarily small positive
thresholds and, for each selected threshold, arbitrarily large heights
where the actual Mellin detector is bounded by the measured gap statistic. -/
def CofinalGapUpper (w multiplier remainder : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ t : ℝ in 𝓝[>] 0, ∃ᶠ Y : ℝ in atTop,
    average w score Y < multiplier t *
      dyadicGapPairFraction Y (Iic (t * a) ×ˢ Iic (t * b)) + remainder t + δ

/-- A cofinal majorant is equivalent to its sharp horizontal-energy budget.
The multiplier and remainder may have either sign. The arithmetic upper
comparison and the GUE spacing input are separate hypotheses. -/
theorem cofinal_gap_upper_iff_prefix_energy {Q : ProbabilityMeasure (ℤ → ℝ)}
    (model : TwoSidedSinePalm Q)
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure (ℤ → ℝ)) Q)
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable))
    {w multiplier remainder : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s) (hu : (∫ s in (1 : ℝ)..2, w s) = 1)
    {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : Tendsto (fun t => multiplier t * t ^ 8) (𝓝[>] 0) (𝓝 c))
    (hr : Tendsto remainder (𝓝[>] 0) (𝓝 r)) :
    CofinalGapUpper w multiplier remainder a b ↔
      ∀ H : ℝ, horizontalEnergy H / 2 ≤ c * jointRepulsionCoefficient a b + r := by
  let L := c * jointRepulsionCoefficient a b + r
  let target (t : ℝ) := multiplier t * jointGapCDF (t * a) (t * b) + remainder t
  let observed (t Y : ℝ) := multiplier t *
    dyadicGapPairFraction Y (Iic (t * a) ×ˢ Iic (t * b)) + remainder t
  have houter : Tendsto target (𝓝[>] 0) (𝓝 L) := by
    apply ((hm.mul (jointGapCDF_div_eighth_tendsto ha hb)).add hr).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htp : 0 < t := ht
    change (multiplier t * t ^ 8) * (jointGapCDF (t * a) (t * b) / t ^ 8) + remainder t =
      multiplier t * jointGapCDF (t * a) (t * b) + remainder t
    field_simp [htp.ne']
  have hfixed (t : ℝ) (ht : 0 < t) : Tendsto (observed t) atTop (𝓝 (target t)) := by
    exact (((dyadic_joint_gap_law_of_conditionIV model hshift hIV
      (mul_nonneg ht.le ha) (mul_nonneg ht.le hb)).2.const_mul (multiplier t)).add_const (remainder t))
  change (∀ δ : ℝ, 0 < δ → ∃ᶠ t in 𝓝[>] (0 : ℝ), ∃ᶠ Y : ℝ in atTop,
    average w score Y < observed t Y + δ) ↔ ∀ H, horizontalEnergy H / 2 ≤ L
  constructor
  · intro hcomp H
    by_contra! hbad
    obtain ⟨d, hLd, hdH⟩ := exists_between hbad
    let δ := (d - L) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hLd)
    have htlow : ∀ᶠ t : ℝ in 𝓝[>] 0, target t + δ < d :=
      (houter.add_const δ).eventually (gt_mem_nhds (by dsimp [δ]; linarith : L + δ < d))
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, hY, ht, hsmall⟩ := ((hcomp δ hδ).and_eventually (hpos.and htlow)).exists
    have hupp : ∀ᶠ Y : ℝ in atTop, observed t Y + δ < d :=
      ((hfixed t ht).add_const δ).eventually (gt_mem_nhds hsmall)
    obtain ⟨Y, hbound, hdet, hgap⟩ :=
      (hY.and_eventually ((eventually_prefix_lt_average hw hn hu hdH).and hupp)).exists
    exact (not_lt_of_ge (hbound.trans hgap).le) hdet
  · intro hH δ hδ
    have hsup : 2 * L ∈ upperBounds (Set.range horizontalEnergy) := by
      rintro _ ⟨H, rfl⟩
      linarith only [hH H]
    apply Filter.Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,
      (houter.add_const δ).eventually (lt_mem_nhds (show L < L + δ by linarith))]
      with t ht hmodel
    have hhigh : ∀ᶠ Y : ℝ in atTop, L < observed t Y + δ :=
      ((hfixed t ht).add_const δ).eventually (lt_mem_nhds hmodel)
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop (1 : ℝ), hhigh] with Y hY hy
    have h := average_score_le_energyBound hw hn hu hY hsup
    linarith only [h, hy]

/-- A multiplier o(t⁻⁸) and a vanishing remainder give an exact RH criterion. -/
theorem subeighth_gap_upper_iff_RH {Q : ProbabilityMeasure (ℤ → ℝ)}
    (model : TwoSidedSinePalm Q)
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure (ℤ → ℝ)) Q)
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable))
    {w multiplier remainder : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s) (hu : (∫ s in (1 : ℝ)..2, w s) = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : Tendsto (fun t => multiplier t * t ^ 8) (𝓝[>] 0) (𝓝 0))
    (hr : Tendsto remainder (𝓝[>] 0) (𝓝 0)) :
    CofinalGapUpper w multiplier remainder a b ↔ RiemannHypothesis := by
  rw [cofinal_gap_upper_iff_prefix_energy model hshift hIV hw hn hu ha hb hm hr]
  simp only [zero_mul, add_zero]
  have hall : (∀ H : ℝ, ∀ ρ ∈ cutoff H, ρ.re = 1 / 2) ↔ RiemannHypothesis :=
    MontgomeryFormFactor.cofinal_fejer_critical_line_iff.symm.trans
      MontgomeryFormFactor.cofinal_fejer_critical_line_iff_RH
  rw [← hall]
  constructor
  · intro h H
    apply (horizontalEnergy_eq_zero_iff H).mp
    linarith only [horizontalEnergy_nonneg H, h H]
  · intro h H
    rw [(horizontalEnergy_eq_zero_iff H).mpr (h H)]
    norm_num

/-- On the critical eighth-power scale the equal-threshold constant gives
a finite energy budget, including the exact dependence on the multiplier. -/
theorem equal_eighth_gap_upper_iff {Q : ProbabilityMeasure (ℤ → ℝ)}
    (model : TwoSidedSinePalm Q)
    (hshift : MeasurePreserving (rerootPositions 1) (Q : Measure (ℤ → ℝ)) Q)
    (hIV : ConditionIV (Q.map continuous_forwardPositions.measurable.aemeasurable))
    {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ s ∈ Icc (1 : ℝ) 2, 0 ≤ w s) (hu : (∫ s in (1 : ℝ)..2, w s) = 1)
    (C : ℝ) :
    CofinalGapUpper w (fun t => C / t ^ 8) (fun _ => 0) 1 1 ↔
      ∀ H : ℝ, horizontalEnergy H ≤ C * (31 * Real.pi ^ 6 / 8100) := by
  have hm : Tendsto (fun t : ℝ => C / t ^ 8 * t ^ 8) (𝓝[>] 0) (𝓝 C) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [div_mul_cancel₀ _ (pow_ne_zero 8 ht'.ne')]
  rw [cofinal_gap_upper_iff_prefix_energy model hshift hIV hw hn hu
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) hm tendsto_const_nhds]
  have he : jointRepulsionCoefficient 1 1 = 31 * Real.pi ^ 6 / 16200 := by
    unfold jointRepulsionCoefficient
    ring
  rw [he]
  constructor <;> intro h H <;> linarith only [h H]

#print axioms cofinal_gap_upper_iff_prefix_energy
#print axioms subeighth_gap_upper_iff_RH
#print axioms equal_eighth_gap_upper_iff

end RiemannResearch.Analysis.DyadicJointGapMellin
