import RiemannResearch.Analysis.MontgomeryDensityOneHeights
import RiemannResearch.Analysis.MicroscopicSelbergSchedules
import RiemannResearch.Analysis.MicroscopicSelbergRates
import RiemannResearch.Analysis.MicroscopicSelbergTrimmed
import RiemannResearch.Analysis.MicroscopicSelbergCriterion
import RiemannResearch.Analysis.MicroscopicSelbergDiagonal
import RiemannResearch.Analysis.MontgomerySampledArgumentError
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryPositiveGapDensity
import RiemannResearch.Analysis.ActualZeroCollisionDensity
import RiemannResearch.Analysis.ActualZeroCountNormalization

/-! # What the cutoff comparison leaves for the zero statistics

The rational family of local one-sided comparisons is equivalent to strict
positive-gap PCC. For the equal-height atom alone a weaker, uncorrected
small-width upper bound suffices. See the triangle and collision argument of
Goldston, Lee, Schettler and Suriajaya, *Pair Correlation Conjecture for the
zeros of the Riemann zeta-function I*, https://doi.org/10.1112/mtk.70127.
The cutoff deductions here use the actual occurrence list and retain ties.
-/
noncomputable section
open Filter MeasureTheory Set Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap ActualZeroCollisionCertificate

/-- Error after removing the sine tail and the complete equal-height excess. -/
def cutoffCorrected (Y : ℝ → ℝ) (T q : ℝ) : ℝ :=
  cutoffTrace T (Y T) q - highVariance q - tieTerm T q

theorem sampled_iff_cutoff_corrected {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y) :
    RationalSampledLimit ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T => cutoffCorrected Y T q) atTop (𝓝 0) := by
  rw [sampled_iff_trimmed_trace]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs := cutoff_sub_trimmed hy hr
  constructor
  · intro h
    have hd := (h.sub_const (highVariance q)).add hs
    rw [sub_self, add_zero] at hd
    apply hd.congr'
    filter_upwards with T
    unfold cutoffCorrected
    ring
  · intro h
    have hd := (h.sub hs).add_const (highVariance q)
    rw [sub_zero, zero_add] at hd
    apply hd.congr'
    filter_upwards with T
    unfold cutoffCorrected
    ring

/-- Both neighbors are tested at one common step, fixed before T varies. -/
def CutoffLocalUpper (Y : ℝ → ℝ) (q : ℝ) (l : Filter ℝ := atTop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < q ∧ h < ε ∧
    ∀ᶠ T : ℝ in l,
      cutoffCorrected Y T (q-h) ≤ cutoffCorrected Y T q + ε*h ∧
      cutoffCorrected Y T (q+h) ≤ cutoffCorrected Y T q + ε*h

/-- Even at one real width, changing between admissible schedules cannot
change the truth of the local comparison. -/
theorem cutoff_local_transfer {Y Z : ℝ → ℝ} (hy : AdmissibleCutoff Y)
    (hz : AdmissibleCutoff Z) {q : ℝ} (hq : 0 < q) (h : CutoffLocalUpper Y q) :
    CutoffLocalUpper Z q := by
  intro ε hε
  obtain ⟨s,hs,hsq,hse,hb⟩ := h (ε/3) (by positivity)
  refine ⟨s,hs,hsq,by linarith,?_⟩
  have he := cutoff_stability (Q := fun _ => q+s) hy hz
    (Real.tendsto_log_atTop.const_div_atTop (q+s)) (by positivity : 0 < ε/3*s)
  filter_upwards [he,hb] with T ht hh
  have hc := (abs_lt.mp (ht q hq (by linarith))).2
  have hl := (abs_lt.mp (ht (q-s) (by linarith) (by linarith))).1
  have hr := (abs_lt.mp (ht (q+s) (by positivity) le_rfl)).1
  unfold cutoffCorrected at hh ⊢
  exact ⟨by linarith only [hc,hl,hh.1], by linarith only [hc,hr,hh.2]⟩

theorem cutoff_local_iff {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y) {q : ℝ} (hq : 0 < q) :
    CutoffLocalUpper Y q ↔ LocalUpperComparison q :=
  ⟨cutoff_local_transfer hy trimmed_admissible hq, cutoff_local_transfer trimmed_admissible hy hq⟩

/-- No uniformity in q or estimate on the zero-gap atom is inserted. In
the forward direction even the steps can be chosen rational. -/
theorem positiveGapPCC_iff_cutoff_local {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y) :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q → CutoffLocalUpper Y q := by
  rw [positiveGapPCC_iff_rationalSampledArgumentIncrement]
  change RationalSampledLimit ↔ _
  constructor
  · intro hp q hq ε hε
    have h := (sampled_iff_cutoff_corrected hy).mp hp
    have hr : 0 < (q : ℝ) := by exact_mod_cast hq
    obtain ⟨s,hs,hs'⟩ := exists_rat_btwn (lt_min hr hε)
    obtain ⟨hsq,hse⟩ := lt_min_iff.mp hs'
    have hs0 : (0 : ℚ) < s := by exact_mod_cast hs
    have hsq' : s < q := by exact_mod_cast hsq
    refine ⟨s,hs,hsq,hse,?_⟩
    have hnear (x : ℚ) (hx : 0 < x) :=
      (Metric.tendsto_nhds.mp (h x hx)) (ε * s / 2) (by positivity)
    filter_upwards [hnear q hq, hnear (q-s) (sub_pos.mpr hsq'),
      hnear (q+s) (add_pos hq hs0)] with T hc hl hu
    rw [Real.dist_eq, sub_zero, abs_lt] at hc hl hu
    rw [Rat.cast_sub] at hl
    rw [Rat.cast_add] at hu
    exact ⟨by linarith only [hc.1,hl.2], by linarith only [hc.1,hu.2]⟩
  · intro h q hq
    have hr : 0 < (q : ℝ) := by exact_mod_cast hq
    exact sampledArgumentIncrement_of_local_upper hr ((cutoff_local_iff hy hr).mp (h q hq))

/-- No tie subtraction, no limit at any prescribed width and no hypothesis
on the growth of a short-window moment at large widths. -/
def SmallWidthUpper (Y : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, 0 < q ∧ (q : ℝ) < ε ∧
    ∀ᶠ T : ℝ in atTop, cutoffTrace T (Y T) q ≤ (1 + ε) * q

private theorem low_small {q : ℝ} (hq : 0 < q) : lowVariance q ≤ 2*q^2 := by
  rw [lowVariance_eq hq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let f := fun u : ℝ => u * Real.sinc (Real.pi*u)^2
  have hf : Continuous f := by unfold f; fun_prop
  calc
    _ ≤ ∫ _u in (0 : ℝ)..q, q := by
      apply intervalIntegral.integral_mono_on hq.le (hf.intervalIntegrable _ _)
        intervalIntegrable_const
      intro u hu
      apply le_trans _ hu.2
      apply mul_le_of_le_one_right hu.1
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
        (Real.abs_sinc_le_one (Real.pi*u)) 2
    _ = q^2 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, sq]

/-- A one-sided test at a sparse sequence near zero is enough for the
atom. The q² term of the physical triangle is kept until the last inequality. -/
theorem collision_limit_of_small_width {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y)
    (h : SmallWidthUpper Y) :
    Tendsto (fun T : ℝ => (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)))
      atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [tendsto_count_div_mainTerm.eventually (lt_mem_nhds ha),
      eventually_gt_atTop (1 : ℝ)] with T hn hT
    have hC : Ncount 0 T ≤ actualCollision T := by
      rw [actualCollision_eq_count_add_excess T]
      omega
    have hD : 0 ≤ T * Real.log T / (2 * Real.pi) :=
      div_nonneg (mul_nonneg (zero_le_one.trans hT.le) (Real.log_nonneg hT.le)) (by positivity)
    exact hn.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hC) hD)
  · intro b hb
    let ε := (b - 1) / 6
    have hε : 0 < ε := by unfold ε; linarith
    obtain ⟨q,hq,hqe,hu⟩ := h ε hε
    have hr : 0 < (q : ℝ) := by exact_mod_cast hq
    have hc := (unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hr.le).add
      (admissible_comparison hy hr)
    rw [add_zero] at hc
    filter_upwards [hu, hc.eventually (gt_mem_nhds (mul_pos hε hr)),
      eventually_gt_atTop (1 : ℝ)] with T hupper herr hT
    have he : (q : ℝ) * ((actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))) ≤
        unfoldedWindowEnergy T q := by
      rw [unfoldedWindowEnergy, physicalTriangle_eq_collision_add_positive_gaps hT hr.le]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg hr.le (fun u _ => positiveGapMass_nonneg hT u)))
    apply lt_of_mul_lt_mul_left _ hr.le
    have hsmall := mul_lt_mul_of_pos_right hqe hr
    have hpos := mul_pos hε hr
    have hbe : b = 1 + 6 * ε := by unfold ε; ring
    rw [hbe]
    linarith only [he,hupper,herr,hsmall,hpos,low_small hr]

theorem density_one_of_small_width {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y)
    (h : SmallWidthUpper Y) :
    Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun T : ℝ => (criticalLineCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) :=
  density_one_of_collision_limit (collision_limit_of_small_width hy h)

/-- An unconditional lower bound in the complementary direction. This uses
only the diagonal occurrences, so the coefficient of q here is one. -/
theorem cutoffTrace_lower {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y)
    {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (1 - ε) * q - q^2 - lowVariance q ≤ cutoffTrace T (Y T) q := by
  have hc := (unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hq.le).add
    (admissible_comparison hy hq)
  rw [add_zero] at hc
  filter_upwards [hc.eventually (gt_mem_nhds (mul_pos (half_pos hε) hq)),
    tendsto_count_div_mainTerm.eventually (lt_mem_nhds (by linarith : 1 - ε/2 < 1)),
    eventually_gt_atTop (1 : ℝ)] with T herr hn hT
  have hC : Ncount 0 T ≤ actualCollision T := by
    rw [actualCollision_eq_count_add_excess T]
    omega
  have hD : 0 ≤ T * Real.log T / (2 * Real.pi) :=
    div_nonneg (mul_nonneg (zero_le_one.trans hT.le) (Real.log_nonneg hT.le)) (by positivity)
  have hl : 1 - ε/2 ≤ (actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)) :=
    hn.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hC) hD)
  have he : q * ((actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi))) ≤
      unfoldedWindowEnergy T q := by
    rw [unfoldedWindowEnergy, physicalTriangle_eq_collision_add_positive_gaps hT hq.le]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hq.le (fun u _ => positiveGapMass_nonneg hT u)))
  linarith only [he, herr, mul_le_mul_of_nonneg_left hl hq.le]

/-- Under strict PCC the entire further condition for the uncorrected
limit can be tested at arbitrarily small rational widths. -/
theorem cutoff_high_iff_local_and_small {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y) :
    (∀ q : ℚ, 0 < q → Tendsto (fun T => cutoffTrace T (Y T) q)
      atTop (𝓝 (highVariance q))) ↔
    (∀ q : ℚ, 0 < q → CutoffLocalUpper Y q) ∧ SmallWidthUpper Y := by
  rw [← positiveGapPCC_iff_cutoff_local hy]
  constructor
  · intro h
    constructor
    · apply positiveGapPCC_of_sineWindowMoment
      apply window_moment_of_trimmed_high
      intro q hq
      have hr : 0 < (q : ℝ) := by exact_mod_cast hq
      have he := (h q hq).sub (cutoff_sub_trimmed hy hr)
      simpa only [sub_zero, sub_sub_cancel] using he
    · intro ε hε
      obtain ⟨q,hq,hqe⟩ := exists_rat_btwn hε
      refine ⟨q,by exact_mod_cast hq,hqe,?_⟩
      have hv : highVariance q ≤ (q : ℝ) := by
        have hl : 0 ≤ lowVariance q := by
          rw [lowVariance_eq hq]
          exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hq.le
            (fun u hu => mul_nonneg hu.1 (sq_nonneg _)))
        have hh := sineVariance_split hq
        rw [sineWindowEnergy_eq] at hh
        have hn : 0 ≤ ∫ u in (0:ℝ)..(q:ℝ), (q-u) * Real.sinc (Real.pi*u)^2 :=
          intervalIntegral.integral_nonneg hq.le
            (fun u hu => mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg _))
        linarith only [hl,hh,hn]
      have hs : highVariance q < (1 + ε) * q := by linarith only [hv,mul_pos hε hq]
      exact ((h q (by exact_mod_cast hq)).eventually (gt_mem_nhds hs)).mono fun _ h' => h'.le
  · rintro ⟨hp,hs⟩ q hq
    have hr : 0 < (q : ℝ) := by exact_mod_cast hq
    have hc := (sampled_iff_cutoff_corrected hy).mp
      (positiveGapPCC_iff_rationalSampledArgumentIncrement.mp hp) q hq
    have ht := ((collision_limit_of_small_width hy hs).sub_const 1).const_mul (q : ℝ)
    have he := (hc.add ht).add_const (highVariance q)
    rw [sub_self,mul_zero,add_zero,zero_add] at he
    apply he.congr'
    filter_upwards with T
    unfold cutoffCorrected tieTerm
    ring

/-- The quantifier on heights can even be weakened separately at each
width. This still leaves an arithmetic condition equivalent to strict PCC. -/
theorem positiveGapPCC_iff_density_one_local {Y : ℝ → ℝ} (hy : AdmissibleCutoff Y) :
    PositiveGapPCC ↔ ∀ q : ℚ, 0 < q → ∃ S : Set ℝ,
      HeightDensityOne S ∧ CutoffLocalUpper Y q (atTop ⊓ 𝓟 S) := by
  constructor
  · intro hp q hq
    refine ⟨univ,by simp [HeightDensityOne, missingLength],?_⟩
    rw [principal_univ, inf_eq_left.mpr le_top]
    exact (positiveGapPCC_iff_cutoff_local hy).mp hp q hq
  · intro h
    apply positiveGapPCC_of_density_one_heights
    intro r hr
    obtain ⟨S,hS,hs⟩ := h r hr
    refine ⟨S,hS,?_⟩
    let q : ℝ := r
    have hq : 0 < q := by unfold q; exact_mod_cast hr
    have hd (x : ℝ) (hx : 0 < x) :
        Tendsto (fun T => cutoffCorrected Y T x + x * integratedGapDeficit T x)
          atTop (𝓝 0) := by
      have he := (cutoff_sub_trimmed hy hx).add (correctedError_add_deficit hx)
      rw [add_zero] at he
      apply he.congr'
      filter_upwards with T
      unfold cutoffCorrected correctedError
      ring
    change Tendsto (fun T => positiveGapMass T q) _ (𝓝 (sineGapMass q))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s, hpos, hsq, hse, hb⟩ := hs (ε/3) (by positivity)
    have hlim (x : ℝ) (hx : 0 < x) :=
      (Metric.tendsto_nhds.mp ((hd x hx).mono_left
        (show (atTop ⊓ 𝓟 S : Filter ℝ) ≤ atTop from inf_le_left))) (ε/3*s) (by positivity)
    have ht1 : ∀ᶠ T : ℝ in atTop ⊓ 𝓟 S, 1 < T :=
      (eventually_gt_atTop 1).filter_mono inf_le_left
    change s < q at hsq
    filter_upwards [hb,hlim q hq,hlim (q-s) (sub_pos.mpr hsq),
      hlim (q+s) (by positivity),ht1] with T ht hc hl hu hT
    have he := gap_error_mul_bounds_of_integrated_deficit hT hpos hsq
    dsimp only at he
    rw [Real.dist_eq, sub_zero, abs_lt] at hc hl hu
    rw [Real.dist_eq, abs_lt]
    have hp := mul_lt_mul_of_pos_right hse hpos
    change cutoffCorrected Y T (q-s) ≤ cutoffCorrected Y T q + ε/3*s ∧
      cutoffCorrected Y T (q+s) ≤ cutoffCorrected Y T q + ε/3*s at ht
    constructor
    · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*s)
      linarith only [he.1, ht.1, hl.1, hc.2, hp, mul_pos hε hpos]
    · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*s)
      linarith only [he.2, ht.2, hu.1, hc.2, hp, mul_pos hε hpos]

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.positiveGapPCC_iff_cutoff_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_cutoff_local

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.density_one_of_small_width' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms density_one_of_small_width

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.cutoffTrace_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutoffTrace_lower

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.positiveGapPCC_iff_density_one_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positiveGapPCC_iff_density_one_local

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.cutoff_high_iff_local_and_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_high_iff_local_and_small

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
