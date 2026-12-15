import RiemannResearch.Analysis.SineFredholmSurvival
import RiemannResearch.Analysis.GUEHermitePalmPositivity
import RiemannResearch.Analysis.GUEHermiteOrdinaryVoid
import RiemannResearch.Analysis.SinePalmJointGapFredholm
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.SineOccupationPalm
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Probability.CDF

/-!
# The first sine-Palm spacing as a probability measure

Only one-dimensional Fredholm determinants enter this construction. In
particular we do not assume an ordered infinite configuration. The layer
cake identity gives the mean and the full stop-loss transform.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.SinePalmGapBlockSieve
open PrimeCountingWindow ThreePrimeFirstGap AriasRodgersSpacing SinePalmFirstGapContour

theorem palm_survival_tendsto : Tendsto (palmTwoGapVoid 0) atTop (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => 1 - x) atTop atBot := by
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_ge_atTop (1-b)] with t ht
    linarith
  have hu : Tendsto (fun x : ℝ => Real.exp (1 - x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact (eventually_ge_atTop 0).mono fun _ hs => palmTwoGapVoid_nonneg hs
  · exact (eventually_ge_atTop 1).mono fun _ hs => palm_survival_exp_bound hs

/-- Extend the first-spacing CDF by zero on the negative half-line. -/
def firstGapStieltjes : StieltjesFunction ℝ where
  toFun x := 1 - palmTwoGapVoid 0 (max x 0)
  mono' := fun _ _ h => sub_le_sub_left
    (palm_survival_antitone (mem_Ici.mpr (le_max_right _ _))
      (mem_Ici.mpr (le_max_right _ _)) (max_le_max h le_rfl)) _
  right_continuous' _ := (continuous_const.sub continuous_palm_survival).continuousWithinAt

theorem firstGapStieltjes_atBot : Tendsto firstGapStieltjes atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  change 0 = 1 - palmTwoGapVoid 0 (max x 0)
  rw [max_eq_right hx, SinePalmJointGap.palmTwoGapVoid_zero_zero, sub_self]

theorem firstGapStieltjes_atTop : Tendsto firstGapStieltjes atTop (𝓝 1) := by
  have h := palm_survival_tendsto.const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  change _ = 1 - palmTwoGapVoid 0 (max x 0)
  rw [max_eq_left hx]

/-- Canonical marginal, with no process existence input. -/
def sineFirstGapLaw : ProbabilityMeasure ℝ :=
  ⟨firstGapStieltjes.measure,
    firstGapStieltjes.isProbabilityMeasure firstGapStieltjes_atBot firstGapStieltjes_atTop⟩

theorem sineFirstGapLaw_cdf (s : ℝ) :
    (sineFirstGapLaw : Measure ℝ).real (Iic s) = palmFirstGapCDF (max s 0) := by
  rw [← ProbabilityTheory.cdf_eq_real]
  change ProbabilityTheory.cdf firstGapStieltjes.measure s = _
  rw [ProbabilityTheory.cdf_measure_stieltjesFunction _ firstGapStieltjes_atBot
    firstGapStieltjes_atTop]
  rfl

theorem sineFirstGapLaw_cdf_nonneg (s : ℝ) (hs : 0 ≤ s) :
    (sineFirstGapLaw : Measure ℝ).real (Iic s) = palmFirstGapCDF s := by
  rw [sineFirstGapLaw_cdf, max_eq_left hs]

theorem sineFirstGapLaw_Iic_zero : (sineFirstGapLaw : Measure ℝ) (Iic 0) = 0 := by
  change firstGapStieltjes.measure _ = _
  rw [firstGapStieltjes.measure_Iic firstGapStieltjes_atBot]
  simp [firstGapStieltjes, SinePalmJointGap.palmTwoGapVoid_zero_zero]

/-- The CDF modulus bounds each possible jump by arbitrarily small increments. -/
theorem sineFirstGapLaw_atomless (s : ℝ) :
    (sineFirstGapLaw : Measure ℝ) {s} = 0 := by
  rcases le_or_gt s 0 with hs | hpos
  · exact measure_mono_null (singleton_subset_iff.mpr hs) (sineFirstGapLaw_Iic_zero)
  let μ := (sineFirstGapLaw : Measure ℝ)
  let a := μ.real {s}
  have hbound (t : ℝ) (ht : 0 ≤ t) (hts : t < s) :
      a ≤ Real.exp s - Real.exp t := by
    have hd : Disjoint (Iic t) ({s} : Set ℝ) :=
      Set.disjoint_singleton_right.mpr (not_le_of_gt hts)
    have hu : Iic t ∪ ({s} : Set ℝ) ⊆ Iic s :=
      union_subset (Iic_subset_Iic.mpr hts.le) (by simp)
    have hle := measureReal_mono (μ := μ) hu (measure_ne_top μ _)
    rw [measureReal_union hd (measurableSet_singleton s), sineFirstGapLaw_cdf_nonneg t ht,
      sineFirstGapLaw_cdf_nonneg s hpos.le] at hle
    change palmFirstGapCDF t + a ≤ palmFirstGapCDF s at hle
    have hm := (le_abs_self (palmFirstGapCDF s - palmFirstGapCDF t)).trans
      (palmFirstGapCDF_abs_sub_le ht hpos.le)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hts.le))] at hm
    linarith only [hle, hm]
  have hlim : Tendsto (fun t => Real.exp s - Real.exp t) (𝓝[<] s) (𝓝 0) := by
    have he : Tendsto Real.exp (𝓝[<] s) (𝓝 (Real.exp s)) :=
      Real.continuous_exp.continuousAt.continuousWithinAt
    simpa using (tendsto_const_nhds (x := Real.exp s)).sub he
  have hm : a ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)] with t ht ht0
    exact hbound t ht0.le ht
  have ha : (μ {s}).toReal = 0 := le_antisymm hm ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp ha).resolve_right (measure_ne_top μ _)

theorem sineFirstGapLaw_survival {s : ℝ} (hs : 0 ≤ s) :
    (sineFirstGapLaw : Measure ℝ).real (Ioi s) = palmTwoGapVoid 0 s := by
  have h := measureReal_add_measureReal_compl
    (μ := (sineFirstGapLaw : Measure ℝ)) (s := Iic s) measurableSet_Iic
  rw [sineFirstGapLaw_cdf, max_eq_left hs, palmFirstGapCDF, compl_Iic, probReal_univ] at h
  linarith

theorem firstPalmLaw_eq_sineFirstGapLaw {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) : firstPalmLaw P = sineFirstGapLaw := by
  apply Subtype.ext
  apply Measure.eq_of_cdf (firstPalmLaw P : Measure ℝ) (sineFirstGapLaw : Measure ℝ)
  ext s
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, sineFirstGapLaw_cdf]
  rcases le_total s 0 with hs | hs
  · have h := measure_mono_null (Iic_subset_Iic.mpr hs) (firstPalmLaw_Iic_zero hP)
    simp [Measure.real, h, max_eq_right hs, palmFirstGapCDF,
      SinePalmJointGap.palmTwoGapVoid_zero_zero]
  have h := measureReal_add_measureReal_compl
    (μ := (firstPalmLaw P : Measure ℝ)) (s := Iic s) measurableSet_Iic
  rw [compl_Iic, firstPalm_survival hP hs, probReal_univ] at h
  rw [max_eq_left hs, palmFirstGapCDF]
  linarith

/-- Exact mean of the positive part, in the form used in the gap comparisons. -/
theorem sineFirstGapLaw_mean_pos :
    (∫ x : ℝ, max x 0 ∂sineFirstGapLaw) = 1 := by
  let μ : Measure ℝ := sineFirstGapLaw
  have hnn : 0 ≤ᵐ[μ] (fun x : ℝ => max x 0) := ae_of_all _ fun _ => le_max_right _ _
  have hmeas : Measurable (fun x : ℝ => max x 0) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt μ hnn hmeas.aemeasurable, ← integral_palm_survival_one,
    integral_eq_lintegral_of_nonneg_ae
      (show 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (palmTwoGapVoid 0) from
        (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => palmTwoGapVoid_nonneg ht.le)
      integrableOn_palm_survival.aestronglyMeasurable]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  change μ {x : ℝ | t < max x 0} = ENNReal.ofReal (palmTwoGapVoid 0 t)
  have he : {x : ℝ | t < max x 0} = Ioi t := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_Ioi, lt_max_iff, not_lt.mpr ht.le, or_false]
  rw [he, ← sineFirstGapLaw_survival ht.le, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem sineFirstGapLaw_mean : (∫ x : ℝ, x ∂sineFirstGapLaw) = 1 := by
  refine Eq.trans (integral_congr_ae ?_) sineFirstGapLaw_mean_pos
  have h : ∀ᵐ x ∂(sineFirstGapLaw : Measure ℝ), x ∉ Iic (0:ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using sineFirstGapLaw_Iic_zero
  exact h.mono fun _ hx => (max_eq_left (lt_of_not_ge hx).le).symm

theorem firstPalmLaw_mean {P : ProbabilityMeasure (ℕ → ℝ)}
    (hP : SinePalmForwardLaw P) : (∫ x : ℝ, x ∂firstPalmLaw P) = 1 := by
  rw [firstPalmLaw_eq_sineFirstGapLaw hP, sineFirstGapLaw_mean]

/-- info: 'RiemannResearch.Analysis.SinePalmGapBlockSieve.sineFirstGapLaw_mean' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sineFirstGapLaw_mean

end RiemannResearch.Analysis.SinePalmGapBlockSieve
