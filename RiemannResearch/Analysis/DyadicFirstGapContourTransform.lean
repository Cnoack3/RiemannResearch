import RiemannResearch.Analysis.AriasRodgersDyadicFirstGap
import RiemannResearch.Analysis.AriasRodgersDyadicJointGaps
import RiemannResearch.Analysis.ActualZeroCountNormalization
import RiemannResearch.Analysis.ActualSinePalmThreePrimeFirstGap
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.FiniteOscillatoryKernel
import RiemannResearch.Analysis.UniformLabelLimits
import Mathlib.MeasureTheory.Measure.LevyConvergence
import RiemannResearch.Analysis.ActualPrimeGapBlockCounts
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import RiemannResearch.Analysis.PrimeTwoDyadicSine
import RiemannResearch.Analysis.FiniteStrictTail
import RiemannResearch.Analysis.OrdinateLagPhase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The critical first-gap Fourier average from signed dyadic contour ranks

One occurrence in (T,2T] is the root. Its successor is the next global label,
including at a tie or beyond the upper cutoff. The arithmetic contour uses
the inclusive count and the three signed non-Euler sides. Arias de Reyna and
Rodgers, Theorem 2(iv) and §5.2, https://arxiv.org/abs/2311.13441, specify
the sine-Palm target for the indexed spacings.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped BigOperators Topology

namespace RiemannResearch.Analysis.DyadicFirstGapContour
open ActualZeroOrdinate AriasRodgersHeight AriasRodgersSpacing MontgomeryPositiveGap
open ThreePrimeFirstGap PrimeCountingWindow OrdinateLagPhase

/-- The actual forward gap at an occurrence, in dyadic units of mean spacing. -/
def gap (T : ℝ) (j : ℕ) : ℝ := unfoldingScale T * (ordinate (j + 1) - ordinate j)

private theorem physical_eq (j : ℕ) :
    PrimeTwoDyadicSine.physical j = ordinate (j + 1) - ordinate j := by
  simp only [PrimeTwoDyadicSine.physical, contourOrdinate_eq zero_lt_one
    ActualZeroReciprocalConstant.cutoff_one_empty]

private theorem gap_nonneg {T : ℝ} (hT : 1 < T) (j : ℕ) : 0 ≤ gap T j := by
  rw [gap, ← physical_eq]
  exact mul_nonneg (DyadicAnchoredSinePairs.scale_pos hT).le
    (PrimeTwoDyadicSine.physical_bounds j).1

private theorem starts_card {T : ℝ} (hT : 0 ≤ T) :
    (dyadicGapStarts T).card = Ncount T (2 * T) := by
  have he := Ncount_add (a := 0) (b := T) hT (show T ≤ 2 * T by linarith)
  simp [dyadicGapStarts, he]

/-- Exact first moment, including the first successor above each dyadic endpoint. -/
theorem sum_gap_eq_span {T : ℝ} (hT : 0 ≤ T) :
    (∑ j ∈ dyadicGapStarts T, gap T j) =
      unfoldingScale T * (ordinate (Ncount 0 (2 * T)) - ordinate (Ncount 0 T)) := by
  have hn : Ncount 0 T ≤ Ncount 0 (2 * T) := Ncount_mono le_rfl (by linarith)
  have hex (n : ℕ) : (∑ j ∈ Finset.range n, (ordinate (j + 1) - ordinate j)) =
      ordinate n - ordinate 0 := by
    simpa using lag_gap_sum_identity ordinate n 1
  simp only [gap, ← Finset.mul_sum, dyadicGapStarts, Finset.sum_Ico_eq_sub _ hn, hex]
  ring

private theorem next_above {t : ℝ} (hn : 0 < Ncount 0 t) :
    t < ordinate (Ncount 0 t) ∧ ordinate (Ncount 0 t) ≤ t + 8 := by
  constructor
  · exact lt_of_not_ge (by rw [ordinate_le_iff_count]; exact lt_irrefl _)
  · obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hlo : ordinate n ≤ t := (ordinate_le_iff_count n t).2 (by omega)
    have hhi := (PrimeTwoDyadicSine.physical_bounds n).2
    rw [physical_eq] at hhi
    rw [he]
    change ordinate (n + 1) ≤ t + 8
    linarith

/-- Uniform dyadic occurrence mean, with repeats counted and no clipping. -/
def meanGap (T : ℝ) : ℝ :=
  (∑ j ∈ dyadicGapStarts T, gap T j) / (Ncount T (2 * T) : ℝ)

theorem meanGap_tendsto_one : Tendsto meanGap atTop (𝓝 1) := by
  let span (T : ℝ) := ordinate (Ncount 0 (2 * T)) - ordinate (Ncount 0 T)
  have he : Tendsto (fun T : ℝ => (span T - T) / T) atTop (𝓝 0) := by
    have hb : Tendsto (fun T : ℝ => 8 / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_count_pos] with T hT hn
    have hn' : 0 < Ncount 0 (2 * T) := hn.trans_le (Ncount_mono le_rfl (by linarith))
    obtain ⟨h₁,h₂⟩ := next_above hn
    obtain ⟨h₃,h₄⟩ := next_above hn'
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
    apply div_le_div_of_nonneg_right _ hT.le
    dsimp only [span]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : Tendsto (fun T : ℝ => span T / T) atTop (𝓝 1) := by
    have h := he.add_const 1
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp [hT.ne']
    ring
  have hc : Tendsto (fun T : ℝ => (Ncount T (2 * T) : ℝ) / (T * unfoldingScale T))
      atTop (𝓝 1) := by
    apply DyadicAnchoredSinePairs.anchor_intensity_one.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [DyadicAnchoredSinePairs.block_mass hT]
  have h := hs.div hc one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), DyadicAnchoredSinePairs.block_mass_pos] with T hT hn
  have ht := zero_lt_one.trans hT
  rw [DyadicAnchoredSinePairs.block_mass ht.le] at hn
  rw [meanGap, sum_gap_eq_span ht.le]
  simp only [Pi.div_apply, span]
  field_simp [ht.ne', (DyadicAnchoredSinePairs.scale_pos hT).ne', hn.ne']

/-- Number of starts for which the inclusive signed prefix has yet to reach label j+1. -/
def signedTail (T u : ℝ) : ℝ :=
  ∑ j ∈ DyadicPrimeGapZeroMode.signedRanks T,
    if primePrefix 1 (contourOrdinate 1 j + u / unfoldingScale T) ≤ ((j + 1 : ℕ) : ℝ)
    then 1 else 0

private theorem le_threshold_iff {T : ℝ} (hT : 1 < T) (j : ℕ) (u : ℝ) :
    gap T j ≤ u ↔ ordinate (j + 1) ≤ ordinate j + u / unfoldingScale T := by
  unfold gap
  rw [mul_comm, ← le_div_iff₀ (DyadicAnchoredSinePairs.scale_pos hT)]
  constructor <;> intro h <;> linarith

/-- Strict survival uses the inclusive rank reading at the upper endpoint. -/
theorem signedTail_eq {T : ℝ} (hT : 1 < T) (u : ℝ) :
    signedTail T u = FiniteStrictTail.tail (dyadicGapStarts T) (gap T) u := by
  unfold signedTail FiniteStrictTail.tail
  rw [DyadicPrimeGapZeroMode.signedRanks_eq]
  apply Finset.sum_congr rfl
  intro j _
  have h : gap T j ≤ u ↔ ((j + 1 : ℕ) : ℝ) <
      primePrefix 1 (contourOrdinate 1 j + u / unfoldingScale T) := by
    rw [le_threshold_iff hT,
      contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
      primePrefix_eq_count zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
      ordinate_le_iff_count]
    norm_cast
  by_cases hg : gap T j ≤ u
  · simp only [not_le.mpr (h.mp hg), not_lt.mpr hg, if_false]
  · simp only [le_of_not_gt (fun hh => hg (h.mpr hh)), lt_of_not_ge hg, if_true]

/-- Truncating the right Euler edge at 2 already decides each survival test,
with the bottom, top and left sides kept exact. -/
theorem gap_le_iff_truncated_right {T u : ℝ} (hT : 1 < T) (hu : 0 ≤ u)
    {j : ℕ} (hj : j ∈ dyadicGapStarts T) :
    gap T j ≤ u ↔ ∀ᶠ s in 𝓝[>] (contourOrdinate 1 j + u / unfoldingScale T),
      ((j + 1 : ℕ) : ℝ) + 1 / 2 < (truncatedPrimeRectangle 2 1 s 0).re := by
  rw [le_threshold_iff hT,
      contourOrdinate_eq zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty,
    ordinate_le_iff_count]
  apply label_lt_count_iff_truncated_right zero_lt_one ActualZeroReciprocalConstant.cutoff_one_empty
    _ (by norm_num)
  exact (hT.trans (mem_dyadicGapStarts_iff.mp hj).1).le.trans
    (le_add_of_nonneg_right (div_nonneg hu (DyadicAnchoredSinePairs.scale_pos hT).le))

/-- Normalized signed survival is exactly the complement of the actual dyadic
first-gap CDF, including its tie atom at width zero. -/
theorem signedTail_div_eq {T : ℝ} (hT : 1 < T) (hn : 0 < Ncount T (2 * T)) (u : ℝ) :
    signedTail T u / (Ncount T (2 * T) : ℝ) = 1 - dyadicConsecutiveGapCDF T u := by
  classical
  let s := dyadicGapStarts T
  have hc : signedTail T u + (∑ j ∈ s, if gap T j ≤ u then (1 : ℝ) else 0) =
      (Ncount T (2 * T) : ℝ) := by
    rw [signedTail_eq hT, FiniteStrictTail.tail]
    change (∑ j ∈ s, _) + (∑ j ∈ s, _) = _
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ s, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : gap T j ≤ u
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      _ = _ := by simp [s, starts_card (zero_lt_one.trans hT).le]
  rw [dyadicConsecutiveGapCDF_eq_card]
  change signedTail T u / _ = 1 - ((s.filter (fun j => gap T j ≤ u)).card : ℝ) / _
  rw [Finset.sum_boole] at hc
  have hn' : (Ncount T (2 * T) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn']
  linarith only [hc]

/-- First-gap characteristic function of the actual dyadic occurrence sample. -/
def spectrum (T ξ : ℝ) : ℂ :=
  (∑ j ∈ dyadicGapStarts T, phase ξ (gap T j)) / (Ncount T (2 * T) : ℂ)

/-- Literal integer power of consecutive inverse-log phases at the same global root. -/
def powerAverage (T : ℝ) (k : ℤ) : ℂ :=
  (∑ j ∈ dyadicGapStarts T,
    (phase (Real.log T)⁻¹ (ordinate (j + 1)) / phase (Real.log T)⁻¹ (ordinate j)) ^ k) /
      (Ncount T (2 * T) : ℂ)

def frequency (T : ℝ) (k : ℤ) : ℝ := (2 * Real.pi) * ((k : ℝ) / (Real.log T) ^ 2)

theorem powerAverage_eq {T : ℝ} (hT : 1 < T) (k : ℤ) :
    powerAverage T k = spectrum T (frequency T k) := by
  unfold powerAverage spectrum
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have h : frequency T k * gap T j =
      ((k : ℝ) * (Real.log T)⁻¹) * (ordinate (j + 1) - ordinate j) := by
    unfold frequency gap unfoldingScale
    field_simp [(Real.log_pos hT).ne', Real.pi_ne_zero]
  simp only [phase, h, ← Complex.exp_sub, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem spectrum_lipschitz {T : ℝ} (hT : 1 < T) (ξ η : ℝ) :
    ‖spectrum T ξ - spectrum T η‖ ≤ |ξ - η| * meanGap T := by
  unfold spectrum meanGap
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, ← mul_div_assoc,
    Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (_root_.norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have he (a b : ℝ) : phase a b = phase b a := by simp only [phase, mul_comm a b]
  rw [he ξ, he η]
  simpa only [abs_of_nonneg (gap_nonneg hT j), mul_comm] using
    phase_norm_sub_le (gap T j) ξ η

theorem criticalPower_sub_spectrum {ξ : ℝ} (k : ℝ → ℤ)
    (hk : Tendsto (fun T : ℝ => (k T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 (ξ / (2 * Real.pi)))) :
    Tendsto (fun T => powerAverage T (k T) - spectrum T ξ) atTop (𝓝 0) := by
  have hξ : Tendsto (fun T => frequency T (k T)) atTop (𝓝 ξ) := by
    have h := hk.const_mul (2 * Real.pi)
    rwa [show (2 * Real.pi)*(ξ/(2 * Real.pi))=ξ by field_simp [Real.pi_ne_zero]] at h
  have hz := (hξ.sub_const ξ).abs.mul meanGap_tendsto_one
  simp only [sub_self, abs_zero, zero_mul] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [powerAverage_eq hT]
  exact spectrum_lipschitz hT _ _

private theorem continuous_phase (ξ : ℝ) : Continuous (phase ξ) := by
  unfold phase
  fun_prop

private theorem cut_integrable (ξ g R : ℝ) :
    IntervalIntegrable (fun u => if u < g then phase ξ u else 0) volume 0 R := by
  have he : (fun u => if u < g then phase ξ u else 0) = (Set.Iio g).indicator (phase ξ) := by
    funext u
    by_cases h : u < g <;> simp [h]
  rw [he]
  exact intervalIntegrable_iff.mpr
    (((continuous_phase ξ).intervalIntegrable (μ := volume) 0 R).def'.indicator measurableSet_Iio)

private theorem integral_phase_cut (ξ : ℝ) {g R : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ R) :
    (∫ u in (0 : ℝ)..R, if u < g then phase ξ u else 0) =
      ∫ u in (0 : ℝ)..min g R, phase ξ u := by
  calc
    _ = ∫ u in (0 : ℝ)..R, Set.indicator {t : ℝ | t ≤ min g R} (phase ξ) u := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne g] with u hne hu
      rw [Set.uIoc_of_le hR] at hu
      have he : u < g ↔ u ≤ min g R :=
        ⟨fun h => le_min h.le hu.2, fun h => lt_of_le_of_ne (h.trans (min_le_left _ _)) hne⟩
      by_cases h : u < g
      · simp only [if_pos h, Set.indicator, Set.mem_ofPred_eq, if_pos (he.mp h)]
      · simp only [if_neg h, Set.indicator, Set.mem_ofPred_eq, if_neg (fun hh => h (he.mpr hh))]
    _ = _ := intervalIntegral.integral_indicator (f := phase ξ) ⟨le_min hg hR, min_le_right _ _⟩

private theorem phase_integral (ξ x : ℝ) :
    (ξ : ℂ) * Complex.I * (∫ u in (0 : ℝ)..x, phase ξ u) = phase ξ x - 1 := by
  have he (u : ℝ) : phase ξ u = Complex.exp (((ξ : ℂ)*Complex.I)*(u:ℂ)) := by
    unfold phase
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [ZeroOrdinate.integral_phase_eq_finitePhaseKernel]
  by_cases h : ξ = 0
  · subst ξ
    simp
  · simp only [ZeroOrdinate.finitePhaseKernel, if_neg h, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero]
    field_simp [Complex.ofReal_ne_zero.mpr h, Complex.I_ne_zero]

/-- A single nonnegative gap contributes its phase at the clipped endpoint. -/
theorem phase_cut_integral (ξ : ℝ) {g R : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ R) :
    (ξ : ℂ) * Complex.I * (∫ u in (0 : ℝ)..R, if u < g then phase ξ u else 0) =
      phase ξ (min g R) - 1 := by
  rw [integral_phase_cut ξ hg hR, phase_integral]

/-- The signed survival integral up to R. The Fourier factor is in radians. -/
def contourIntegral (T ξ R : ℝ) : ℂ :=
  1 + (ξ : ℂ) * Complex.I * (∫ u in (0 : ℝ)..R, (signedTail T u : ℂ) * phase ξ u) /
    (Ncount T (2 * T) : ℂ)

/-- Exact at every finite width. A gap beyond R supplies its endpoint phase at R. -/
theorem contourIntegral_eq_clipped {T R : ℝ} (hT : 1 < T) (hR : 0 ≤ R)
    (hn : 0 < Ncount T (2 * T)) (ξ : ℝ) :
    contourIntegral T ξ R =
      (∑ j ∈ dyadicGapStarts T, phase ξ (min (gap T j) R)) / (Ncount T (2 * T) : ℂ) := by
  have he (u : ℝ) : (signedTail T u : ℂ) * phase ξ u =
      ∑ j ∈ dyadicGapStarts T, if u < gap T j then phase ξ u else 0 := by
    rw [signedTail_eq hT, FiniteStrictTail.tail, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : u < gap T j <;> simp [h]
  have hsum : (ξ : ℂ) * Complex.I * (∫ u in (0 : ℝ)..R, (signedTail T u : ℂ) * phase ξ u) =
      ∑ j ∈ dyadicGapStarts T, (phase ξ (min (gap T j) R) - 1) := by
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum (fun j _ => cut_integrable ξ (gap T j) R),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact phase_cut_integral ξ (gap_nonneg hT j) hR
  have hn' : (Ncount T (2 * T) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [contourIntegral, hsum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, starts_card (zero_lt_one.trans hT).le]
  field_simp [hn']
  ring

/-- The signed oscillatory contribution of all gaps above the cutoff is retained exactly. -/
theorem spectrum_sub_contourIntegral {T R : ℝ} (hT : 1 < T) (hR : 0 ≤ R)
    (hn : 0 < Ncount T (2 * T)) (ξ : ℝ) :
    spectrum T ξ - contourIntegral T ξ R =
      (∑ j ∈ dyadicGapStarts T, if R < gap T j then phase ξ (gap T j) - phase ξ R else 0) /
        (Ncount T (2 * T) : ℂ) := by
  rw [spectrum, contourIntegral_eq_clipped hT hR hn, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : R < gap T j
  · simp [h, min_eq_right h.le]
  · simp [h, min_eq_left (le_of_not_gt h)]

theorem contourIntegral_error {T R : ℝ} (hT : 1 < T) (hR : 0 < R)
    (hn : 0 < Ncount T (2 * T)) (ξ : ℝ) :
    ‖spectrum T ξ - contourIntegral T ξ R‖ ≤ 2 * meanGap T / R := by
  have ht : signedTail T R ≤ (∑ j ∈ dyadicGapStarts T, gap T j) / R := by
    rw [signedTail_eq hT, FiniteStrictTail.tail, le_div_iff₀ hR, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : R < gap T j
    · simpa only [if_pos h, one_mul] using h.le
    · simpa only [if_neg h, zero_mul] using gap_nonneg hT j
  calc
    _ ≤ 2 * signedTail T R / (Ncount T (2 * T) : ℝ) := by
      rw [spectrum_sub_contourIntegral hT hR.le hn, norm_div, Complex.norm_natCast,
        signedTail_eq hT, FiniteStrictTail.tail, Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (_root_.norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      by_cases h : R < gap T j
      · simp only [if_pos h, mul_one]
        simpa only [norm_phase, one_add_one_eq_two] using
          norm_sub_le (phase ξ (gap T j)) (phase ξ R)
      · simp [h]
    _ ≤ 2 * ((∑ j ∈ dyadicGapStarts T, gap T j) / R) / (Ncount T (2 * T) : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (Nat.cast_nonneg _)
    _ = _ := by unfold meanGap; ring

/-- Arbitrarily slowly growing strike cutoffs suffice for every critical integer schedule. -/
theorem criticalPower_sub_contour_tendsto {ξ : ℝ} (k : ℝ → ℤ) (R : ℝ → ℝ)
    (hk : Tendsto (fun T : ℝ => (k T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 (ξ / (2 * Real.pi))))
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun T => powerAverage T (k T) - contourIntegral T ξ (R T)) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun T => spectrum T ξ - contourIntegral T ξ (R T)) atTop (𝓝 0) := by
    have hb := (meanGap_tendsto_one.const_mul 2).div_atTop hR
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (1 : ℝ), hR.eventually_gt_atTop 0,
      DyadicAnchoredSinePairs.block_mass_pos] with T hT ht hn
    rw [DyadicAnchoredSinePairs.block_mass (zero_lt_one.trans hT).le] at hn
    exact contourIntegral_error hT ht (by exact_mod_cast hn) ξ
  simpa only [sub_add_sub_cancel, zero_add] using (criticalPower_sub_spectrum k hk).add hdiff

/-- Eight physical height units cover every true successor. -/
theorem spectrum_eq_full_contour {T : ℝ} (hT : 1 < T) (hn : 0 < Ncount T (2 * T)) (ξ : ℝ) :
    spectrum T ξ = contourIntegral T ξ (8 * unfoldingScale T) := by
  have hscale := DyadicAnchoredSinePairs.scale_pos hT
  rw [contourIntegral_eq_clipped hT (mul_nonneg (by norm_num) hscale.le) hn, spectrum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hg : gap T j ≤ 8 * unfoldingScale T := by
    rw [gap, ← physical_eq, mul_comm 8]
    exact mul_le_mul_of_nonneg_left (PrimeTwoDyadicSine.physical_bounds j).2 hscale.le
  rw [min_eq_left hg]

theorem spectrum_zero {T : ℝ} (hT : 0 ≤ T) (hn : 0 < Ncount T (2 * T)) :
    spectrum T 0 = 1 := by
  have hc : (Ncount T (2 * T) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [spectrum, phase, starts_card hT, hc]

theorem spectrum_hasDerivAt_zero (T : ℝ) :
    HasDerivAt (spectrum T) (Complex.I * (meanGap T : ℂ)) 0 := by
  have hd (j : ℕ) : HasDerivAt (fun ξ : ℝ => phase ξ (gap T j))
      (Complex.I * (gap T j : ℂ)) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (gap T j)).ofReal_comp.const_mul Complex.I).cexp
    simpa [phase] using h
  have h := (HasDerivAt.fun_sum (u := dyadicGapStarts T) (fun j _ => hd j)).div_const
    (Ncount T (2 * T) : ℂ)
  change HasDerivAt (fun ξ : ℝ => (∑ j ∈ dyadicGapStarts T, phase ξ (gap T j)) /
    (Ncount T (2 * T) : ℂ)) _ 0
  rw [meanGap, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, ← mul_div_assoc,
    Finset.mul_sum]
  exact h

theorem spectrum_deriv_zero_tendsto :
    Tendsto (fun T : ℝ => deriv (spectrum T) 0) atTop (𝓝 Complex.I) := by
  simp_rw [fun T => (spectrum_hasDerivAt_zero T).deriv]
  simpa using ((Complex.continuous_ofReal.tendsto _).comp meanGap_tendsto_one).const_mul Complex.I

/-- Testing the first sine-Palm Fourier value reduces to one signed integral
per height. The target may be set to the characteristic function of any
proposed first-gap law. -/
theorem criticalPower_tendsto_iff_contour {ξ : ℝ} (k : ℝ → ℤ) (R : ℝ → ℝ) (z : ℂ)
    (hk : Tendsto (fun T : ℝ => (k T : ℝ) / (Real.log T) ^ 2) atTop (𝓝 (ξ / (2 * Real.pi))))
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun T => powerAverage T (k T)) atTop (𝓝 z) ↔
      Tendsto (fun T => contourIntegral T ξ (R T)) atTop (𝓝 z) := by
  have he := criticalPower_sub_contour_tendsto k R hk hR
  exact ⟨fun h => by simpa only [sub_sub_cancel, sub_zero] using h.sub he,
    fun h => by simpa only [sub_add_cancel, zero_add] using he.add h⟩

/-- Forward marginal of the repository's actual dyadic neighboring-gap law. -/
def dyadicLaw (T : ℝ) : ProbabilityMeasure ℝ :=
  (dyadicGapPairLaw T).map continuous_snd.measurable.aemeasurable

private theorem uniform_phase {M : ℕ} (hM : 0 < M) (x : ℕ → ℝ) (ξ : ℝ) :
    (∫ u, phase ξ u ∂(UniformLabels.law M x)) =
      (∑ j ∈ Finset.range M, phase ξ (x j)) / (M : ℂ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  let g := fun j : Fin (n+1) => x j.val
  have hg : Measurable g := Measurable.of_discrete
  have he : (UniformLabels.law (n+1) x : Measure ℝ) =
      Measure.map g (PMF.uniformOfFintype (Fin (n+1))).toMeasure := by
    change ((PMF.uniformOfFintype (Fin (n+1))).map g).toMeasure = _
    exact (PMF.toMeasure_map g _ hg).symm
  rw [he, integral_map hg.aemeasurable (continuous_phase ξ).aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Finset.mul_sum, div_eq_inv_mul, g]
  rw [← Fin.sum_univ_eq_sum_range]

theorem dyadicLaw_charFun {T : ℝ} (hT : 0 ≤ T) (hn : 0 < Ncount T (2 * T)) (ξ : ℝ) :
    charFun (dyadicLaw T : Measure ℝ) ξ = spectrum T ξ := by
  have hl : dyadicLaw T = UniformLabels.law (Ncount T (2 * T))
      (fun i => gap T (Ncount 0 T + i)) := by
    unfold dyadicLaw dyadicGapPairLaw
    exact UniformLabels.map_law _ _ continuous_snd.measurable
  have hc := Ncount_add (a := 0) (b := T) hT (show T ≤ 2 * T by linarith)
  rw [hl, charFun_apply_real]
  calc
    _ = ∫ u, phase ξ u ∂(UniformLabels.law (Ncount T (2 * T))
        (fun i => gap T (Ncount 0 T + i))) := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [phase, Complex.ofReal_mul, mul_comm Complex.I]
    _ = _ := by
      rw [uniform_phase hn, spectrum, dyadicGapStarts,
        Finset.sum_Ico_eq_sub _ (Ncount_mono le_rfl (by linarith : T ≤ 2 * T)), hc,
        Finset.sum_range_add, add_sub_cancel_left]

/-- The first-gap law alone is characterized by signed survival Fourier integrals
at every frequency. A proposed sine-Palm marginal can be used directly as Q. -/
theorem dyadicLaw_tendsto_iff_contour (Q : ProbabilityMeasure ℝ) (R : ℝ → ℝ)
    (hR : Tendsto R atTop atTop) :
    Tendsto dyadicLaw atTop (𝓝 Q) ↔ ∀ ξ : ℝ,
      Tendsto (fun T => contourIntegral T ξ (R T)) atTop (𝓝 (charFun (Q : Measure ℝ) ξ)) := by
  have he (ξ : ℝ) : Tendsto (fun T => charFun (dyadicLaw T : Measure ℝ) ξ -
      contourIntegral T ξ (R T)) atTop (𝓝 0) := by
    have hb := (meanGap_tendsto_one.const_mul 2).div_atTop hR
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_gt_atTop (1 : ℝ), hR.eventually_gt_atTop 0,
      DyadicAnchoredSinePairs.block_mass_pos] with T ht hr hn
    have h0 := (zero_lt_one.trans ht).le
    rw [DyadicAnchoredSinePairs.block_mass h0] at hn
    have hpos : 0 < Ncount T (2 * T) := by exact_mod_cast hn
    rw [dyadicLaw_charFun h0 hpos]
    exact contourIntegral_error ht hr hpos ξ
  constructor
  · intro h ξ
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro t ht
    have hf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (h.comp ht)) ξ
    change Tendsto (fun n => contourIntegral (t n) ξ (R (t n))) atTop _
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using hf.sub ((he ξ).comp ht)
  · intro h
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro t ht
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro ξ
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      ((he ξ).comp ht).add ((h ξ).comp ht)

/-- info: 'RiemannResearch.Analysis.DyadicFirstGapContour.criticalPower_sub_contour_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms criticalPower_sub_contour_tendsto
/-- info: 'RiemannResearch.Analysis.DyadicFirstGapContour.spectrum_deriv_zero_tendsto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spectrum_deriv_zero_tendsto
/-- info: 'RiemannResearch.Analysis.DyadicFirstGapContour.dyadicLaw_tendsto_iff_contour' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadicLaw_tendsto_iff_contour

end RiemannResearch.Analysis.DyadicFirstGapContour
