import RiemannResearch.Analysis.MicroscopicSelbergCriterion
import RiemannResearch.Analysis.MicroscopicSelbergMeanSquare
import RiemannResearch.Analysis.MicroscopicSelbergBoundary
import RiemannResearch.Analysis.MicroscopicSelbergEdge

/-! # The high-frequency criterion with a sublinear prime cutoff

Using T/log T in both Selberg terms retains the entire limiting unit band
and makes the summed Landau error vanish without a sharper Landau formula.
The width normalization is still log T/(2π). See the full-cutoff discussion
in `RIEMANN_MICROSCOPIC_SELBERG_TRACE_20261125.md`.
-/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap

/-- A specific prime cutoff with full logarithmic scale and sublinear length. -/
def trimmed (T : ℝ) : ℝ := T / Real.log T

private theorem log_over_self :
    Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) := by
  have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_log_atTop
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, pow_one, Real.exp_neg, Real.exp_log hT, div_eq_mul_inv]

theorem trimmed_atTop : Tendsto trimmed atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have h : 0 < max b 1 := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    log_over_self.eventually (gt_mem_nhds (one_div_pos.mpr h))] with T hT hsmall
  apply (le_max_left b 1).trans
  apply (le_div_iff₀ (Real.log_pos hT)).mpr
  have he := (div_lt_div_iff₀ (zero_lt_one.trans hT) h).mp hsmall
  linarith

theorem trimmed_scale :
    Tendsto (fun T => Real.log (trimmed T) / Real.log T) atTop (𝓝 1) := by
  have h := (log_over_self.comp Real.tendsto_log_atTop).const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [trimmed, Real.log_div (zero_lt_one.trans hT).ne' (Real.log_pos hT).ne',
    sub_div, div_self (Real.log_pos hT).ne']
  rfl

theorem trimmed_sublinear : Tendsto (fun T : ℝ => trimmed T / T) atTop (𝓝 0) := by
  apply (Real.tendsto_log_atTop.const_div_atTop (1 : ℝ)).congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  unfold trimmed
  field_simp [(zero_lt_one.trans hT).ne', (Real.log_pos hT).ne']

private theorem trimmed_range : ∀ᶠ T in atTop, 1 ≤ trimmed T ∧ trimmed T ≤ 2*T := by
  filter_upwards [trimmed_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hl hT hlog
  exact ⟨hl, (div_le_self (by linarith : 0 ≤ T) hlog).trans (by linarith)⟩

/-- All Landau errors for the shortened sum go to zero in absolute sum. -/
theorem trimmed_landau_abs_tendsto (q : ℝ) :
    Tendsto (fun T : ℝ => ∑ p ∈ primeCutoff (trimmed T),
      |traceWeight T (shift T q) p * modeError T p|) atTop (𝓝 0) := by
  obtain ⟨K, hK, hk⟩ := edge_mass_bound
  have hz := trimmed_sublinear.const_mul (4 * Real.pi * q^2 * K)
  rw [mul_zero] at hz
  apply squeeze_zero' (Eventually.of_forall fun T => Finset.sum_nonneg fun _ _ => abs_nonneg _) _ hz
  filter_upwards [hk, trimmed_range, eventually_gt_atTop (1 : ℝ)] with T h hY ht
  have hs : primeCutoff (trimmed T) ⊆ primeCutoff (2*T) := by
    intro p hp
    obtain ⟨hmem,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨h0,hpY⟩ := Finset.mem_Ioc.mp hmem
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨h0,hpY.trans (Nat.floor_mono hY.2)⟩, hp'⟩
  have h0 := zero_le_one.trans hY.1
  have hbound := h _ hs _ h0 (fun p hp => (Nat.le_floor_iff h0).mp
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
  calc
    _ ≤ (4 * Real.pi * q^2) * ∑ p ∈ primeCutoff (trimmed T), |edgeWeight T p| := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      rw [traceWeight_mul_modeError ht (Finset.mem_filter.mp hp).2, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [response, abs_of_nonneg (by positivity)]
      apply mul_le_of_le_one_right (by positivity)
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
        (Real.abs_sinc_le_one (Real.pi*q*(Real.log p / Real.log T))) 2
    _ ≤ (4 * Real.pi * q^2) * (K * trimmed T / T) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

/-- The mixed term is the signed horizontal trace plus o(1) with the
actual discrepancy, no further Landau hypothesis and no restriction on β. -/
theorem trimmed_mixed_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => incrementCovariance T (shift T q)
      (fun t => discrepancy t - polynomial (primeCutoff (trimmed T)) t)
      (polynomial (primeCutoff (trimmed T))) -
      horizontalTrace T (shift T q) (primeCutoff (trimmed T))) atTop (𝓝 0) := by
  have hs : Tendsto (fun T : ℝ => ∑ p ∈ primeCutoff (trimmed T),
      traceWeight T (shift T q) p * modeError T p) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (trimmed_landau_abs_tendsto q)
    filter_upwards with T
    rw [Real.norm_eq_abs]
    exact Finset.abs_sum_le_sum_abs _ _
  have hb := covariance_endpoint_tendsto (Y := trimmed)
    (trimmed_range.mono fun _ h => ⟨zero_le_one.trans h.1, h.2⟩) hq
  have he := (hb.sub hs).sub (prime_error_tendsto q trimmed_range)
  simp only [sub_zero] at he
  apply he.congr'
  filter_upwards with T
  exact (mixed_covariance_sub_horizontal T (shift T q) (primeCutoff (trimmed T))
    (fun p hp => (Finset.mem_filter.mp hp).2.one_lt)).symm

/-- Same statistic as the full-cutoff proposal, with T/log T in both
prime sums and no change to the scale or the observation horizon. -/
def trimmedTrace (T q : ℝ) : ℝ :=
  let s := primeCutoff (trimmed T)
  let y := fun t => discrepancy t - polynomial s t
  incrementCovariance T (shift T q) y y + 2 * horizontalTrace T (shift T q) s

/-- Unconditional comparison of the actual count variance to the
observable formed with the shortened prime cutoff. -/
theorem trimmed_comparison {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => pureArgumentWidthMoment T q -
      (lowVariance q + trimmedTrace T q)) atTop (𝓝 0) := by
  have hp := (prime_error_tendsto q trimmed_range).add
    (diagonal_tendsto hq trimmed_atTop trimmed_scale)
  simp only [zero_add, sub_add_cancel] at hp
  have h := ((trimmed_mixed_tendsto hq).const_mul 2).add (hp.sub_const (lowVariance q))
  simp only [mul_zero, sub_self, zero_add] at h
  apply h.congr'
  filter_upwards with T
  rw [variance_identity T q (primeCutoff (trimmed T))]
  dsimp only [trimmedTrace]
  ring

/-- Switching the prime cutoff costs exactly the same signed scalar
as in the full mixed-term comparison, up to a vanishing error. -/
theorem full_sub_trimmed {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T => remainderTrace T q - trimmedTrace T q -
      2 * response q 1 * edgeMass T) atTop (𝓝 0) := by
  have h := (trimmed_comparison hq).sub (actual_remainder_comparison hq)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with T
  ring

/-- Precise remaining condition for the positive-gap law, without any
independent input on ties or the real parts of the zeros. -/
theorem sampled_iff_trimmed_trace :
    RationalSampledLimit ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T : ℝ => trimmedTrace T q - tieTerm T q)
        atTop (𝓝 (highVariance q)) := by
  unfold RationalSampledLimit
  rw [← positiveGapPCC_iff_rationalSampledArgumentIncrement,
    positiveGapPCC_iff_collisionCorrectedPureArgument]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [sineVariance_split hr]
  have hc := trimmed_comparison hr
  constructor
  · intro h
    have hd := (h.sub hc).add_const (highVariance q)
    rw [sub_zero, zero_add] at hd
    apply hd.congr'
    filter_upwards with T
    unfold tieTerm
    ring
  · intro h
    have hd := (h.sub_const (highVariance q)).add hc
    rw [sub_self, add_zero] at hd
    apply hd.congr'
    filter_upwards with T
    unfold tieTerm
    ring

/-- The uncorrected high-frequency limit on rational widths is sufficient.
It also fixes the zero-gap atom. This is the sole open input in this implication. -/
theorem window_moment_of_trimmed_high
    (h : ∀ r : ℚ, 0 < r → Tendsto (fun T : ℝ => trimmedTrace T r)
      atTop (𝓝 (highVariance r))) : SineWindowMoment := by
  apply sineWindowMoment_of_rational
  intro q hq
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hd := (unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hr.le).add
    ((trimmed_comparison hr).add ((h q hq).const_add (lowVariance q)))
  rw [zero_add, zero_add, ← sineVariance_split hr] at hd
  have he := hd.add_const ((q : ℝ)^2)
  rw [sub_add_cancel] at he
  apply he.congr'
  filter_upwards with T
  ring

/-- The requested limit, including every positive real width, from one
family of high-frequency limits at positive rational widths. -/
theorem sampledArgumentIncrement_of_trimmed_high
    (h : ∀ r : ℚ, 0 < r → Tendsto (fun T : ℝ => trimmedTrace T r)
      atTop (𝓝 (highVariance r))) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q) atTop (𝓝 (sineGapMass q - q)) :=
  positiveGapPCC_iff_sampledArgumentIncrement.mp
    (positiveGapPCC_of_sineWindowMoment (window_moment_of_trimmed_high h)) q hq

/-- Error after subtracting the sine tail and the actual equal-ordinate excess. -/
def correctedError (T q : ℝ) : ℝ := trimmedTrace T q - highVariance q - tieTerm T q

theorem correctedError_add_deficit {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T => correctedError T q + q * integratedGapDeficit T q)
      atTop (𝓝 0) := by
  have he := ((unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hq.le).add
    (trimmed_comparison hq)).neg
  simp only [add_zero, neg_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  unfold correctedError tieTerm
  linarith only [unfoldedWindowEnergy_sub_sine_eq_collision_sub_deficit hT hq,
    sineVariance_split hq]

/-- The two adjacent values need only upper bounds relative to the middle
one, at arbitrarily small fixed steps. No limit of the middle value is
assumed. -/
def LocalUpperComparison (q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < q ∧ h < ε ∧
    ∀ᶠ T : ℝ in atTop,
      correctedError T (q-h) ≤ correctedError T q + ε*h ∧
      correctedError T (q+h) ≤ correctedError T q + ε*h

/-- The sampled limit at a single width from local one-sided comparisons
of genuine remainder energies and horizontal traces. -/
theorem sampledArgumentIncrement_of_local_upper {q : ℝ} (hq : 0 < q)
    (h : LocalUpperComparison q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q) atTop (𝓝 (sineGapMass q - q)) := by
  have hm : Tendsto (fun T : ℝ => positiveGapMass T q) atTop (𝓝 (sineGapMass q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s, hs, hsq, hse, hb⟩ := h (ε/3) (by positivity)
    have hlim (x : ℝ) (hx : 0 < x) :=
      (Metric.tendsto_nhds.mp (correctedError_add_deficit hx)) (ε/3*s) (by positivity)
    filter_upwards [hb, hlim q hq, hlim (q-s) (sub_pos.mpr hsq),
      hlim (q+s) (by positivity), eventually_gt_atTop (1 : ℝ)] with T ht hc hl hr hT
    have he := gap_error_mul_bounds_of_integrated_deficit hT hs hsq
    dsimp only at he
    rw [Real.dist_eq, sub_zero, abs_lt] at hc hl hr
    rw [Real.dist_eq, abs_lt]
    have hp := mul_lt_mul_of_pos_right hse hs
    constructor
    · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*s)
      linarith only [he.1, ht.1, hl.1, hc.2, hp, mul_pos hε hs]
    · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*s)
      linarith only [he.2, ht.2, hr.1, hc.2, hp, mul_pos hε hs]
  have hD : Tendsto unfoldedCutoff atTop atTop :=
    (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop).atTop_div_const (by positivity)
  have hx := (positiveGapMass_div_width_tendsto_iff_sampledArgumentIncrement
    (R := fun _ => q) (Eventually.of_forall fun _ => hq)
    (hD.const_div_atTop q)).mp (hm.div_const q)
  simpa only [sub_mul, div_mul_cancel₀ _ hq.ne', one_mul] using hx.mul_const q

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.trimmed_mixed_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trimmed_mixed_tendsto

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.sampled_iff_trimmed_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampled_iff_trimmed_trace

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.sampledArgumentIncrement_of_trimmed_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledArgumentIncrement_of_trimmed_high

/--
info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.sampledArgumentIncrement_of_local_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sampledArgumentIncrement_of_local_upper

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
