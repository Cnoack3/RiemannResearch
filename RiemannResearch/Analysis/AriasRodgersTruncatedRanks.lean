import RiemannResearch.Analysis.AriasRodgersPrimeRanks
import RiemannResearch.Analysis.TruncatedPrimeCountingWindow
import RiemannResearch.RH.PrimePhaseWindows
import Mathlib.Topology.Order.IntermediateValue

/-!
# Integrated rank estimates from a signed contour on modular windows

We invert the exact Riemann–Siegel unfolding above a fixed height and keep
all earlier ranks via half-integer threshold crossings. A window sum of
inclusive readings telescopes. Truncating the right-hand prime-power series
at the ceiling of the unfolded length plus two bounds the integrated error
by `2 / π`. The remaining contour integrals are evaluated exactly.
This verifies the approximation input in the Fourier transfer for an
arbitrary target law. Evaluating the limiting law remains open.
-/

noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AriasRodgersPrimeRanks
open ThreePrimeFirstGap AriasRodgersSpacing ActualZeroOrdinate ActualZeroDiscrepancy
open ActualInfinitePrimeTorus PrimeCountingWindow AriasRodgersHeight
open RiemannResearch.RH.PrimePhaseCRT

/-- The inverse on the increasing theta chart. Outside its image the value is immaterial. -/
def chartHeight (H T s : ℝ) : ℝ := by
  classical
  exact if h : ∃ t ∈ Icc H T, smoothCount t = s then h.choose else H

theorem chartHeight_spec {H T s : ℝ} (ht : H ≤ T) (hs : s ∈ Icc (smoothCount H) (smoothCount T)) :
    chartHeight H T s ∈ Icc H T ∧ smoothCount (chartHeight H T s) = s := by
  have h : ∃ t ∈ Icc H T, smoothCount t = s :=
    intermediate_value_Icc ht smoothCount_continuous.continuousOn hs
  rw [chartHeight, dif_pos h]
  exact h.choose_spec

theorem chartHeight_mono {H T : ℝ} (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H)) :
    MonotoneOn (chartHeight H T) (Icc (smoothCount H) (smoothCount T)) := by
  intro s hs u hu hsu
  obtain ⟨hs', he⟩ := chartHeight_spec ht hs
  obtain ⟨hu', he'⟩ := chartHeight_spec ht hu
  by_contra! h
  have := hm hu'.1 hs'.1 h
  rw [he', he] at this
  exact (not_lt_of_ge hsu) this

/-- Every rank after the entire inclusive initial prefix lies strictly above the base. -/
theorem tail_ordinate_gt (H : ℝ) (j : ℕ) : H < ordinate (Ncount 0 H + j) :=
  lt_of_not_ge (fun h => by have := (ordinate_le_iff_count _ _).mp h; omega)

theorem location_tail_mono {H : ℝ} (hm : StrictMonoOn smoothCount (Ici H)) :
    Monotone (fun j => location (Ncount 0 H + j)) := by
  intro i j hij
  apply hm.monotoneOn (tail_ordinate_gt H i).le (tail_ordinate_gt H j).le
  apply (ordinate_le_iff_count _ _).mpr
  exact (Nat.add_le_add_left hij _).trans_lt ((ordinate_le_iff_count _ _).mp le_rfl)

theorem location_tail_mem {H T : ℝ} (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H))
    {j : ℕ} (hj : j < Ncount 0 T - Ncount 0 H) :
    location (Ncount 0 H + j) ∈ Icc (smoothCount H) (smoothCount T) := by
  have hj₁ := (tail_ordinate_gt H j).le
  have hj₂ : ordinate (Ncount 0 H + j) ≤ T := (ordinate_le_iff_count _ _).mpr (by omega)
  exact ⟨hm.monotoneOn (show H ∈ Ici H by simp) hj₁ hj₁, hm.monotoneOn hj₁ ht hj₂⟩

/-- The upper endpoint includes its entire jump even when the last required rank cuts a tie. -/
theorem tailCount_chart {H T s : ℝ} (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H))
    (hs : s ∈ Icc (smoothCount H) (smoothCount T)) :
    tailCount (Ncount 0 H) (Ncount 0 T - Ncount 0 H) s =
      (Ncount 0 (chartHeight H T s) : ℝ) - Ncount 0 H := by
  let t := chartHeight H T s
  obtain ⟨⟨hHt, htT⟩, he⟩ := chartHeight_spec ht hs
  have h₁ : Ncount 0 H ≤ Ncount 0 t := Ncount_mono le_rfl hHt
  have h₂ : Ncount 0 t ≤ Ncount 0 T := Ncount_mono le_rfl htT
  have hiff (j : ℕ) : location (Ncount 0 H + j) ≤ s ↔ Ncount 0 H + j < Ncount 0 t := by
    rw [← ordinate_le_iff_count]
    have hpos := (tail_ordinate_gt H j).le
    constructor
    · intro h
      by_contra! hn
      have hl := hm hHt hpos hn
      rw [he] at hl
      exact (not_lt_of_ge h) hl
    · intro h
      exact (hm.monotoneOn hpos hHt h).trans_eq he
  have hf : (Finset.range (Ncount 0 T - Ncount 0 H)).filter
      (fun j => location (Ncount 0 H + j) ≤ s) = Finset.range (Ncount 0 t - Ncount 0 H) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, hiff]
    omega
  unfold tailCount ClippedCount.count
  rw [hf, Finset.card_range, Nat.cast_sub h₁]

/-- All complete physical modular windows and the final partial one, evaluated
at the inverse exact theta coordinate. Both endpoints use the same truncation. -/
def modularReading (p X : ℕ) (B H T s : ℝ) : ℝ :=
  windowIncrementSum p H (truncatedPrefix X B) (chartHeight H T s)

/-- The signed error telescopes across every interior modular boundary. -/
theorem modularReading_sub {p X : ℕ} (hX : 1 ≤ X) {B H T s : ℝ} (hB : 0 < B)
    (hbase : cutoff B = ∅) (hBH : B ≤ H) (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H))
    (hs : s ∈ Icc (smoothCount H) (smoothCount T)) :
    modularReading p X B H T s - tailCount (Ncount 0 H) (Ncount 0 T - Ncount 0 H) s =
      (prefixCorrection X B (chartHeight H T s)).re - (prefixCorrection X B H).re := by
  rw [modularReading, windowIncrementSum_eq, tailCount_chart ht hm hs,
    truncatedPrefix_eq hX hB hbase (hBH.trans (chartHeight_spec ht hs).1.1),
    truncatedPrefix_eq hX hB hbase hBH]
  ring

private theorem abs_correction_sub {X : ℕ} (hX : 1 ≤ X) (B H t : ℝ) :
    |(prefixCorrection X B t).re - (prefixCorrection X B H).re| ≤ 2 / (Real.pi * X) := by
  have h (u : ℝ) := (Complex.abs_re_le_norm _).trans (norm_prefixCorrection_le hX B u)
  exact (abs_sub _ _).trans ((add_le_add (h t) (h H)).trans_eq (by ring))

theorem modularReading_integrable {p X : ℕ} (hX : 1 ≤ X) {B H T : ℝ} (hB : 0 < B)
    (hbase : cutoff B = ∅) (hBH : B ≤ H) (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H)) :
    IntegrableOn (modularReading p X B H T) (Icc (smoothCount H) (smoothCount T)) := by
  let S := Icc (smoothCount H) (smoothCount T)
  let f := fun t => (prefixCorrection X B t).re - (prefixCorrection X B H).re
  have hf : Continuous f :=
    (Complex.continuous_re.comp (prefixCorrection_continuous hX B)).sub continuous_const
  have hheight : IntegrableOn (chartHeight H T) S :=
    (chartHeight_mono ht hm).integrableOn_isCompact isCompact_Icc
  have hi : IntegrableOn (fun s => f (chartHeight H T s)) S := by
    have hc : IntegrableOn (fun _ : ℝ => 2 / (Real.pi * X)) S :=
      integrableOn_const (by simp [S, Real.volume_Icc])
    apply hc.mono' (hf.comp_aestronglyMeasurable hheight.aestronglyMeasurable)
    exact .of_forall (fun s => abs_correction_sub hX B H (chartHeight H T s))
  have hc : IntegrableOn (tailCount (Ncount 0 H) (Ncount 0 T - Ncount 0 H)) S :=
    ClippedCount.count_integrable _ _
  refine (hc.add hi).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have he := modularReading_sub (p := p) hX hB hbase hBH ht hm hs
  change tailCount _ _ s + f (chartHeight H T s) = modularReading p X B H T s
  dsimp only [f]
  linarith

/-- Integrated in unfolded length. The bound is independent of the window count. -/
theorem modularReading_error {p X : ℕ} (hX : 1 ≤ X) {B H T : ℝ} (hB : 0 < B)
    (hbase : cutoff B = ∅) (hBH : B ≤ H) (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H)) :
    ClippedCount.error (smoothCount H) (smoothCount T) (modularReading p X B H T)
      (tailCount (Ncount 0 H) (Ncount 0 T - Ncount 0 H)) ≤
      (smoothCount T - smoothCount H) * (2 / (Real.pi * X)) := by
  have hle := hm.monotoneOn (show H ∈ Ici H by simp) ht ht
  let S := Icc (smoothCount H) (smoothCount T)
  have hA := modularReading_integrable (p := p) hX hB hbase hBH ht hm
  have hC : IntegrableOn (tailCount (Ncount 0 H) (Ncount 0 T - Ncount 0 H)) S :=
    ClippedCount.count_integrable _ _
  calc
    _ ≤ ∫ _s in S, 2 / (Real.pi * (X : ℝ)) := by
      refine setIntegral_mono_on (hA.sub hC).abs (integrableOn_const (by simp [Real.volume_Icc]))
        measurableSet_Icc ?_
      intro s hs
      change |modularReading p X B H T s - tailCount _ _ s| ≤ _
      rw [modularReading_sub hX hB hbase hBH ht hm hs]
      exact abs_correction_sub hX B H _
    _ = _ := by rw [setIntegral_const, Real.volume_real_Icc_of_le hle, smul_eq_mul]

private theorem prefix_nearest {X : ℕ} (hX : 1 ≤ X) {B : ℝ} (hB : 0 < B)
    (hb : cutoff B = ∅) (t : ℝ) : |truncatedPrefix X B t - (Ncount 0 t : ℝ)| < 1 / 2 := by
  refine (abs_truncatedPrefix_sub_count_le hX hB hb t).trans_lt ?_
  have h : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hp := Real.pi_gt_three
  apply one_div_lt_one_div_of_lt (by norm_num)
  nlinarith

/-- Rounding is used only to select the initial labels and locate a sufficient endpoint.
The integrated reconstruction uses the unrounded signed readings. -/
def initialRanks (B H : ℝ) : ℕ := ⌊truncatedPrefix 2 B H + 1 / 2⌋₊

theorem initialRanks_eq {B : ℝ} (hB : 0 < B) (hb : cutoff B = ∅) (H : ℝ) :
    initialRanks B H = Ncount 0 H := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (prefix_nearest (X := 2) (by omega) hB hb H)
  have hn : 0 ≤ (Ncount 0 H : ℝ) := Nat.cast_nonneg _
  apply (Nat.floor_eq_iff (by linarith : 0 ≤ truncatedPrefix 2 B H + 1 / 2)).mpr
  constructor <;> linarith

/-- Infimum of the half-integer crossings in a contour truncated at 2 on the right. -/
def thresholdHeight (B : ℝ) (j : ℕ) : ℝ :=
  sInf {t | (j : ℝ) + 1 / 2 < truncatedPrefix 2 B t}

theorem thresholdHeight_eq {B : ℝ} (hB : 0 < B) (hb : cutoff B = ∅) (j : ℕ) :
    thresholdHeight B j = ordinate j := by
  have hs : {t | (j : ℝ) + 1 / 2 < truncatedPrefix 2 B t} = Ici (ordinate j) := by
    ext t
    apply (rank_le_iff_approximate_prefix hB hb j ?_).symm
    rw [primePrefix_eq_count hB hb]
    exact prefix_nearest (by omega) hB hb t
  rw [thresholdHeight, hs, csInf_Ici]

/-- The sample uses `N+1` roots and all `d+1` forward coordinates at the last root. -/
def successorTop (B H : ℝ) (d N : ℕ) : ℝ := max H (thresholdHeight B (N + d + 1))

theorem successorTop_count {B : ℝ} (hB : 0 < B) (hb : cutoff B = ∅) (H : ℝ) (d N : ℕ) :
    N + d + 2 ≤ Ncount 0 (successorTop B H d N) := by
  have h := (ordinate_le_iff_count (N + d + 1) (successorTop B H d N)).mp
    (by rw [successorTop, thresholdHeight_eq hB hb]; exact le_max_right _ _)
  omega

/-- The ceiling of the exact unfolded interval length suffices for bounded absolute error. -/
def lengthCutoff (H T : ℝ) : ℕ := ⌈smoothCount T - smoothCount H⌉₊ + 2

theorem modularReading_lengthCutoff {p : ℕ} {B H T : ℝ} (hB : 0 < B)
    (hbase : cutoff B = ∅) (hBH : B ≤ H) (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H)) :
    ClippedCount.error (smoothCount H) (smoothCount T) (modularReading p (lengthCutoff H T) B H T)
      (tailCount (Ncount 0 H) (Ncount 0 T - Ncount 0 H)) ≤ 2 / Real.pi := by
  let X := lengthCutoff H T
  have hX : 1 ≤ X := by dsimp [X, lengthCutoff]; omega
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hw : smoothCount T - smoothCount H ≤ (X : ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (by dsimp [X, lengthCutoff]; omega))
  calc
    _ ≤ (smoothCount T - smoothCount H) * (2 / (Real.pi * X)) :=
      modularReading_error hX hB hbase hBH ht hm
    _ ≤ (X : ℝ) * (2 / (Real.pi * X)) := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by field_simp

/-- The same construction works with arbitrary signed readings on the theta chart.
The first labels and endpoint are determined by thresholding the signed contour. -/
def chartRanks (B H : ℝ) (F : ℝ → ℝ → ℝ) (d N : ℕ) : ℕ → ℝ :=
  let T := successorTop B H d N
  ClippedCount.splice (fun j => smoothCount (thresholdHeight B j)) (initialRanks B H)
    (smoothCount H) (smoothCount T) (F T)

theorem chartRanks_eq {B : ℝ} (hB : 0 < B) (hb : cutoff B = ∅) (H : ℝ)
    (F : ℝ → ℝ → ℝ) (d N : ℕ) :
    chartRanks B H F d N = ClippedCount.splice location (Ncount 0 H) (smoothCount H)
      (smoothCount (successorTop B H d N)) (F (successorTop B H d N)) := by
  simp only [chartRanks, initialRanks_eq hB hb, thresholdHeight_eq hB hb]
  rfl

def chartError (H T : ℝ) (F : ℝ → ℝ) : ℝ :=
  ClippedCount.error (smoothCount H) (smoothCount T) F
    (tailCount (Ncount 0 H) (Ncount 0 T - Ncount 0 H))

theorem conditionIV_iff_chartRanks {B H : ℝ} (hB : 0 < B) (hb : cutoff B = ∅)
    (hm : StrictMonoOn smoothCount (Ici H)) (P : ProbabilityMeasure (ℕ → ℝ))
    (F : ℝ → ℝ → ℝ) (hi : ∀ T, H ≤ T → IntegrableOn (F T) (Icc (smoothCount H) (smoothCount T)))
    (he : ∀ d, Tendsto (fun N => let T := successorTop B H d N
      chartError H T (F T) / (↑(N + 1) : ℝ)) atTop (𝓝 0)) :
    ConditionIV P ↔ BlockComparison P (chartRanks B H F) := by
  let T := successorTop B H
  have hT (d N : ℕ) : H ≤ T d N := le_max_left _ _
  have hy : chartRanks B H F = fun d N => ClippedCount.splice location (Ncount 0 H) (smoothCount H)
      (smoothCount (T d N)) (F (T d N)) := funext fun d => funext (chartRanks_eq hB hb H F d)
  rw [hy]
  refine conditionIV_iff_integrated_count P (Ncount 0 H) (fun d N => Ncount 0 (T d N) - Ncount 0 H)
    (fun _ _ => smoothCount H) (fun d N => smoothCount (T d N)) (fun d N => F (T d N)) ?_ he
  intro d
  filter_upwards with N
  have hc : N + d + 2 ≤ Ncount 0 (T d N) := successorTop_count hB hb H d N
  exact ⟨by omega, fun _ _ h _ => location_tail_mono hm h,
    fun _ h => location_tail_mem (hT d N) hm h, hi _ (hT d N)⟩

/-- Signed readings on successive prime-period windows at the length cutoff. -/
def contourReading (p : ℕ) (B H T : ℝ) : ℝ → ℝ := modularReading p (lengthCutoff H T) B H T

theorem contourReading_integrable (p : ℕ) {B H T : ℝ} (hB : 0 < B) (hb : cutoff B = ∅)
    (hBH : B ≤ H) (ht : H ≤ T) (hm : StrictMonoOn smoothCount (Ici H)) :
    IntegrableOn (contourReading p B H T) (Icc (smoothCount H) (smoothCount T)) :=
  modularReading_integrable (by unfold lengthCutoff; omega) hB hb hBH ht hm

theorem contourReading_normalized_error (p : ℕ) {B H : ℝ} (hB : 0 < B) (hb : cutoff B = ∅)
    (hBH : B ≤ H) (hm : StrictMonoOn smoothCount (Ici H)) (d : ℕ) :
    Tendsto (fun N => let T := successorTop B H d N
      chartError H T (contourReading p B H T) / (↑(N + 1) : ℝ)) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero' _ _ (tendsto_const_nhds.div_atTop ht :
    Tendsto (fun N : ℕ => (2 / Real.pi) / (↑(N + 1) : ℝ)) atTop (𝓝 0))
  · filter_upwards with N
    exact div_nonneg (integral_nonneg (fun s => abs_nonneg _)) (Nat.cast_nonneg _)
  · filter_upwards with N
    exact div_le_div_of_nonneg_right (modularReading_lengthCutoff hB hb hBH (le_max_left _ _) hm)
      (Nat.cast_nonneg _)

/-- The approximation input is discharged for the truncated signed rectangle, with all
remaining contour integrals retained. The Fourier comparison is a separate proposition. -/
theorem conditionIV_iff_modular_contour (p : ℕ) {B H : ℝ} (hB : 0 < B) (hb : cutoff B = ∅)
    (hBH : B ≤ H) (hm : StrictMonoOn smoothCount (Ici H)) (P : ProbabilityMeasure (ℕ → ℝ)) :
    ConditionIV P ↔ BlockComparison P (chartRanks B H (contourReading p B H)) :=
  conditionIV_iff_chartRanks hB hb hm P _ (fun _ ht => contourReading_integrable p hB hb hBH ht hm)
    (contourReading_normalized_error p hB hb hBH hm)

theorem exists_contour_bases :
    ∃ B H : ℝ, 0 < B ∧ cutoff B = ∅ ∧ B ≤ H ∧ 1 ≤ H ∧ StrictMonoOn smoothCount (Ici H) := by
  obtain ⟨B, hB, hB1, hb⟩ := exists_empty_lower_landau_cutoff
  obtain ⟨H, hH, hm⟩ := RiemannSiegelUnfolding.exists_increasing_tail
  exact ⟨B, H, hB, hb, hB1.le.trans hH, hH, hm⟩

/-- Finite error at the prescribed right-edge cutoff, with the original
denominator and successors. The target frequency has no size restriction. -/
theorem contourReading_charFun_error (p : ℕ) {B H : ℝ} (hB : 0 < B) (hb : cutoff B = ∅)
    (hBH : B ≤ H) (hm : StrictMonoOn smoothCount (Ici H)) (d N : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖rankCharFun d N (chartRanks B H (contourReading p B H) d N) ξ -
      rankCharFun d N location ξ‖ ≤ 4 * (∑ i, |ξ i|) / (Real.pi * (↑(N + 1) : ℝ)) := by
  let T := successorTop B H d N
  let r := Ncount 0 H
  let M := Ncount 0 T - r
  have ht : H ≤ T := le_max_left _ _
  have hc : N + d + 2 ≤ Ncount 0 T := successorTop_count hB hb H d N
  have hcm : N + d + 2 ≤ r + M := by dsimp only [M]; omega
  let F := contourReading p B H T
  rw [chartRanks_eq hB hb]
  calc
    _ ≤ 2 * (∑ i, |ξ i|) * chartError H T F / (↑(N + 1) : ℝ) :=
      clipped_charFun_error hcm (fun _ _ h _ => location_tail_mono hm h)
        (fun _ h => location_tail_mem ht hm h) (contourReading_integrable p hB hb hBH ht hm) ξ
    _ ≤ 2 * (∑ i, |ξ i|) * (2 / Real.pi) / (↑(N + 1) : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (modularReading_lengthCutoff hB hb hBH ht hm) (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The Palm determinant series and the arithmetic Fourier limit remain separate. -/
theorem gueSpacings_iff_modular_contour (p : ℕ) {B H : ℝ} (hB : 0 < B) (hb : cutoff B = ∅)
    (hBH : B ≤ H) (hm : StrictMonoOn smoothCount (Ici H)) (P : ProbabilityMeasure (ℕ → ℝ)) :
    GUESpacings P ↔ SinePalmForwardLaw P ∧
      BlockComparison P (chartRanks B H (contourReading p B H)) := by
  rw [← conditionIV_iff_modular_contour p hB hb hBH hm]
  exact ⟨fun h => ⟨h.palm, (conditionIV_iff_blocks P).mpr h.blocks⟩,
    fun h => ⟨h.1, (conditionIV_iff_blocks P).mp h.2⟩⟩

end RiemannResearch.Analysis.AriasRodgersPrimeRanks
