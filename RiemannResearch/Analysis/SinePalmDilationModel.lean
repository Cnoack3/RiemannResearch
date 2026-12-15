import RiemannResearch.Analysis.FixedBandGapLaw
import RiemannResearch.Analysis.PalmIntensityIntegral
import RiemannResearch.Analysis.DyadicVoidComparison
import RiemannResearch.Analysis.SinePalmFirstGapContourComparison
import RiemannResearch.Analysis.SinePalmFirstGapFredholm
import RiemannResearch.Analysis.SinePalmCoverageLoss
import RiemannResearch.Analysis.ParetoGapJoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The model side of the fixed-band and two-width comparisons

Source: user-provided argument, *Inverse Mellin coordinates after Palm
conditioning*, §§1, 3, 5. We use only the model marginal in the Fredholm
calculation. No empirical convergence assumption is used to get atomlessness.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.DyadicVoid
open ThreePrimeFirstGap AriasRodgersSpacing SinePalmGapBlockSieve
open SinePalmFirstGapContour PrimeCountingWindow ParetoGap ActualOrdinatePath

variable {P : ProbabilityMeasure (ℕ → ℝ)}

theorem forward_cdf (h : SinePalmForwardLaw P) {s : ℝ} (hs : 0 ≤ s) :
    (firstPalmLaw P : Measure ℝ).real (Iic s) = palmFirstGapCDF s := by
  have hh := measureReal_add_measureReal_compl (μ := (firstPalmLaw P : Measure ℝ))
    (s := Iic s) measurableSet_Iic
  rw [compl_Iic,firstPalm_survival h hs,probReal_univ] at hh
  unfold palmFirstGapCDF
  linarith

/-- The modulus argument from SinePalmFirstGapFredholm needs the forward
law alone. -/
theorem forward_atomless (h : SinePalmForwardLaw P) (s : ℝ) :
    (firstPalmLaw P : Measure ℝ) {s} = 0 := by
  rcases le_or_gt s 0 with hs | hpos
  · exact measure_mono_null (singleton_subset_iff.mpr hs) (firstPalmLaw_Iic_zero h)
  let μ := (firstPalmLaw P : Measure ℝ)
  let a := μ.real {s}
  have hbound (t : ℝ) (ht : 0 ≤ t) (hts : t < s) :
      a ≤ Real.exp s - Real.exp t := by
    have hd : Disjoint (Iic t) ({s} : Set ℝ) :=
      Set.disjoint_singleton_right.mpr (not_le_of_gt hts)
    have hu : Iic t ∪ ({s} : Set ℝ) ⊆ Iic s :=
      union_subset (Iic_subset_Iic.mpr hts.le) (by simp)
    have hle := measureReal_mono (μ := μ) hu (measure_ne_top μ _)
    rw [measureReal_union hd (measurableSet_singleton s), forward_cdf h ht,
      forward_cdf h hpos.le] at hle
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

theorem fixed_band_iff_palm {b : ℝ} (hb : 0 < b) (hP : SinePalmForwardLaw P)
    {Q : ProbabilityMeasure Path}
    (hQ : ∀ j : ℤ, Measure.map (fun x : Path => x j) (Q : Measure Path) =
      (firstPalmLaw P : Measure ℝ)) :
    FixedLower b Q ↔ Tendsto actualLaw atTop (𝓝 Q) := by
  apply fixed_band_iff_law hb
  · unfold GapCube.nonneg
    rw [ae_all_iff]
    intro j
    have hh := firstPalmLaw_Iic_zero hP
    rw [← hQ j,Measure.map_apply (continuous_apply j).measurable measurableSet_Iic] at hh
    apply ae_iff.mpr
    exact measure_mono_null (fun x hx => (lt_of_not_ge hx).le) hh
  · apply avoidsLattice_of_atomless hb
    intro j t
    have ht := forward_atomless hP t
    rw [← hQ j,Measure.map_apply (continuous_apply j).measurable (measurableSet_singleton t)] at ht
    exact ht
open PalmDilation

/-- The first moment formula for all ordered positive points. This is a
hypothesis only on the model, with reduced intensity on the right. -/
def ReducedFirstMoment (P : ProbabilityMeasure (ℕ → ℝ)) :=
  ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) → IntegrableOn f (Ioi 0) →
    HasSum (fun n : ℕ => ∫ x : ℕ → ℝ, f (x n) ∂P)
      (∫ x in Ioi (0:ℝ), f x * (1 - sample 1 x))

theorem nearest_profile_bound (h : ReducedFirstMoment P) {q : ℝ} (hq : 1 ≤ q) :
    profile (firstPalmLaw P) q ≤ 1/(6*q^2) := by
  have hc : Continuous (sample q) := by unfold sample; fun_prop
  have hi : IntegrableOn (sample q) (Ioi 0) := by
    have hq' : 0 < q := by linarith
    by_contra hn
    have he := integral_undef hn
    rw [sample_mass hq'] at he
    exact (by positivity : 0 < q⁻¹ * (1/2)).ne' he
  have hs := h _ hc (fun x => (sample_bounds q x).1) hi
  rw [palm_intensity_integral hq] at hs
  have hw := hs.summable.le_tsum 0 (fun _ _ =>
    integral_nonneg fun _ => (sample_bounds _ _).1)
  rw [hs.tsum_eq] at hw
  rw [profile,firstPalmLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (show Continuous (fun x : ℕ → ℝ => x 0) from continuous_apply 0).measurable.aemeasurable
    (show Continuous (fun y => sample y q) by unfold sample; fun_prop).aestronglyMeasurable]
  apply le_trans _ hw
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  simp only [sample,mul_comm (x 0) q]
open Zeta23 ActualZeroOrdinate MontgomeryPositiveGap

/-- The probability on the left of (13), with the untruncated count. -/
theorem spread_event {T s : ℝ} (ht : 1 < T) (hs : 0 < s) :
    voidAt T s - voidAt T (2*s) =
      volume.real ({t : ℝ | Ncount 0 (t+s/unfoldingScale T) = Ncount 0 t ∧
        Ncount 0 t < Ncount 0 (t+2*s/unfoldingScale T)} ∩ Ico T (2*T)) / T := by
  let A := flat (s/unfoldingScale T) ∩ Ico T (2*T)
  let B := flat (2*s/unfoldingScale T) ∩ Ico T (2*T)
  have hL := DyadicAnchoredSinePairs.scale_pos ht
  have hn : Monotone (Ncount 0) := fun _ _ h => Ncount_mono le_rfl h
  have hm : MeasurableSet B := (measurableSet_eq_fun
    (hn.measurable.comp (measurable_id.add_const _)) hn.measurable).inter measurableSet_Ico
  have h₁ (t : ℝ) : t ≤ t+s/unfoldingScale T := le_add_of_nonneg_right (by positivity)
  have h₂ (t : ℝ) : t+s/unfoldingScale T ≤ t+2*s/unfoldingScale T :=
    add_le_add_right (div_le_div_of_nonneg_right (by linarith) hL.le) _
  have hb : B ⊆ A := by
    rintro t ⟨ht',hx⟩
    exact ⟨le_antisymm ((hn (h₂ t)).trans_eq ht') (hn (h₁ t)),hx⟩
  have ha : volume A ≠ ⊤ :=
    ne_of_lt ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Ico]))
  unfold voidAt
  rw [← sub_div,← measureReal_sdiff hb hm ha]
  congr 2
  ext t
  simp only [A,B,flat,Set.mem_sdiff,mem_inter_iff,Set.mem_ofPred_eq]
  have hv := hn ((h₁ t).trans (h₂ t))
  constructor
  · rintro ⟨⟨ht',hx⟩,hh⟩
    exact ⟨⟨ht',lt_of_le_of_ne hv fun he => hh ⟨he.symm,hx⟩⟩,hx⟩
  rintro ⟨⟨ht',hh⟩,hx⟩
  exact ⟨⟨ht',hx⟩,fun h => hh.ne' h.1⟩
/-- Integrated Fredholm survival, on the model side of (3). -/
theorem model_integral (hP : SinePalmForwardLaw P)
    (hm : (∫ x : ℝ, max x 0 ∂(firstPalmLaw P)) = 1) {s : ℝ} (hs : 0 < s) :
    model s = ∫ u in Ioi (0:ℝ), palmTwoGapVoid 0 (s+u) := by
  let μ := (firstPalmLaw P : Measure ℝ)
  let X := fun x : ℝ => max (max x 0 - s) 0
  have hi : Integrable (fun x : ℝ => max x 0) μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hm)
  have hx : Measurable X := by unfold X; fun_prop
  have hi' : Integrable X μ := by
    apply hi.mono' hx.aestronglyMeasurable
    filter_upwards with x
    unfold X
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hs.le) (le_max_right _ _)
  have he := (layer μ X hx (ae_of_all _ fun _ => le_max_right _ _) hi' (fun _ => 1)
    continuous_const (fun _ _ => ⟨zero_le_one,le_rfl⟩)).2
  simp only [one_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at he
  rw [model_eq hP hm hs]
  apply he.symm.trans
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hu' : 0 < u := hu
  change survival μ X u = palmTwoGapVoid 0 (s+u)
  rw [← firstPalm_survival hP (add_pos hs hu').le,← integral_indicator_one measurableSet_Ioi]
  unfold survival
  apply integral_congr_ae
  filter_upwards with x
  have iff' : u < X x ↔ x ∈ Ioi (s+u) := by
    simp only [X,lt_max_iff,not_lt.mpr hu'.le,or_false,mem_Ioi,lt_sub_iff_add_lt,
      not_lt.mpr (add_pos hs hu').le,add_comm u s]
  simp only [Set.indicator,Pi.one_apply,iff']

def spreadConstant : ℝ :=
  ((Real.pi^2/3)^2 * Real.exp (Real.pi^2/3) + Real.pi^6/7) / 7

theorem spread_expansion {s : ℝ} (hs : 0 < s) (hs₁ : 2 * s ≤ 1)
    (hπ : Real.pi * (2 * s) ≤ 1) :
    |model s - model (2*s) -
      (s - (5*Real.pi^2/12)*s^4 + (7*Real.pi^4/75)*s^6)| ≤
      129*spreadConstant*s^7 := by
  have h₁ := abs_le.mp (palmCoverageLoss_quintic_error hs (by linarith)
    (by linarith [mul_pos Real.pi_pos hs]))
  have h₂ := abs_le.mp (palmCoverageLoss_quintic_error (by positivity : 0 < 2*s) hs₁ hπ)
  rw [abs_le]
  unfold model spreadConstant
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁.1 hs.le,
    mul_le_mul_of_nonneg_left h₁.2 hs.le,mul_le_mul_of_nonneg_left h₂.1 hs.le,
    mul_le_mul_of_nonneg_left h₂.2 hs.le]

end RiemannResearch.Analysis.DyadicVoid
