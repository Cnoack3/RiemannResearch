import RiemannResearch.Analysis.MicroscopicSelbergMeanSquare
import RiemannResearch.Analysis.MicroscopicSelbergBoundary
import RiemannResearch.Analysis.MicroscopicSelbergEdge
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import RiemannResearch.Analysis.MontgomerySampledArgumentError
import RiemannResearch.Analysis.MontgomeryWindowVarianceCriterion

/-! # The full Selberg remainder and positive-gap pair correlation

The polynomial and the signed horizontal trace use every prime through 2T.
See `RIEMANN_MICROSCOPIC_SELBERG_TRACE_20261125.md` for the analytic proposal.
The unconditional comparison below keeps the possible Landau edge value,
and the equivalence with strict gaps keeps all coincident occurrences.
-/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap
open ActualZeroCollisionCertificate

/-- The full prime polynomial at height T. -/
def fullPrime (T : ℝ) : ℝ → ℝ := polynomial (primeCutoff (2*T))

/-- The actual right-continuous discrepancy minus the full prime polynomial. -/
def remainder (T t : ℝ) : ℝ := discrepancy t - fullPrime T t

/-- The precise statistic proposed for the high-frequency part. -/
def remainderTrace (T q : ℝ) : ℝ :=
  incrementCovariance T (shift T q) (remainder T) (remainder T) +
    2 * horizontalTrace T (shift T q) (primeCutoff (2*T))

/-- All subtraction and integration are exact, even at finite height. -/
theorem variance_identity (T q : ℝ) (s : Finset ℕ) :
    pureArgumentWidthMoment T q =
      incrementCovariance T (shift T q) (fun t => discrepancy t - polynomial s t)
        (fun t => discrepancy t - polynomial s t) +
      2 * incrementCovariance T (shift T q) (fun t => discrepancy t - polynomial s t) (polynomial s) +
      incrementCovariance T (shift T q) (polynomial s) (polynomial s) := by
  let h := shift T q
  let x := fun t : ℝ => discrepancy (t+h) - discrepancy t
  let y := fun t : ℝ => polynomial s (t+h) - polynomial s t
  have hy : Continuous y := by unfold y polynomial; fun_prop
  have hx : IntervalIntegrable x volume 0 T :=
    (show IntervalIntegrable (fun t : ℝ => discrepancy (t+h)) volume 0 T by
      simpa only [sub_self, add_sub_cancel_right] using
        (discrepancy_intervalIntegrable h (T+h)).comp_add_right h).sub
        (discrepancy_intervalIntegrable 0 T)
  have hx2 : IntervalIntegrable (fun t => x t ^ 2) volume 0 T := by
    simpa [x, Real.norm_eq_abs, sq_abs] using discrepancy_increment_pow_intervalIntegrable h 0 T 2
  have hxy := hx.mul_continuousOn hy.continuousOn
  have hy2 : IntervalIntegrable (fun t => y t * y t) volume 0 T :=
    (hy.mul hy).intervalIntegrable _ _
  have he : incrementCovariance T h (fun t => discrepancy t - polynomial s t)
      (fun t => discrepancy t - polynomial s t) =
      pureArgumentWidthMoment T q - 2 * incrementCovariance T h discrepancy (polynomial s) +
      incrementCovariance T h (polynomial s) (polynomial s) := by
    have he' : (∫ t in (0 : ℝ)..T, (x t - y t) *
        (x t - y t)) = (∫ t in (0 : ℝ)..T, x t ^ 2) -
        2 * (∫ t in (0 : ℝ)..T, x t * y t) + ∫ t in (0 : ℝ)..T, y t * y t := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hx2
        (hxy.const_mul 2), ← intervalIntegral.integral_add (hx2.sub (hxy.const_mul 2)) hy2]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [x, y]
      ring
    have hxy' (t : ℝ) : (discrepancy (t+h) - polynomial s (t+h)) -
        (discrepancy t - polynomial s t) = x t - y t := by dsimp [x, y]; ring
    unfold incrementCovariance
    simp_rw [hxy']
    rw [he', add_div, sub_div, mul_div_assoc]
    rfl
  have hsub : incrementCovariance T h (fun t => discrepancy t - polynomial s t) (polynomial s) =
      incrementCovariance T h discrepancy (polynomial s) -
      incrementCovariance T h (polynomial s) (polynomial s) :=
    remainder_covariance_eq_sub T h _ _
  rw [he, hsub]
  ring

/-- The measured mixed term differs from H by one signed edge value times
the response. The fixed-width error tends to zero unconditionally. -/
theorem mixed_sub_horizontal_add_edge {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => incrementCovariance T (shift T q) (remainder T) (fullPrime T) -
      horizontalTrace T (shift T q) (primeCutoff (2*T)) + response q 1 * edgeMass T)
        atTop (𝓝 0) := by
  have h := ((full_covariance_endpoint_tendsto hq).sub (landauError_sub_edge_tendsto q)).sub
    (full_prime_error_tendsto q)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards with T
  have he := mixed_covariance_sub_horizontal T (shift T q) (primeCutoff (2*T))
    (fun p hp => (Finset.mem_filter.mp hp).2.one_lt)
  unfold remainder fullPrime landauError modeError
  rw [he]
  ring

/-- No assumption on the critical line, ties, or a limiting point process. -/
theorem actual_remainder_comparison {q : ℝ} (hq : 0 < q) :
    Tendsto (fun T : ℝ => pureArgumentWidthMoment T q -
      (lowVariance q + remainderTrace T q - 2 * response q 1 * edgeMass T))
        atTop (𝓝 0) := by
  have h := ((mixed_sub_horizontal_add_edge hq).const_mul 2).add
    ((full_prime_variance_tendsto hq).sub_const (lowVariance q))
  simp only [mul_zero, sub_self, zero_add] at h
  apply h.congr'
  filter_upwards with T
  rw [variance_identity T q (primeCutoff (2*T)), remainderTrace]
  unfold remainder fullPrime
  ring

/-- A fixed integer width annihilates the edge regardless of its size. -/
theorem integer_remainder_comparison (n : ℕ) (hn : 0 < n) :
    Tendsto (fun T : ℝ => pureArgumentWidthMoment T n -
      (lowVariance n + remainderTrace T n)) atTop (𝓝 0) := by
  have he : response n 1 = 0 := by
    rw [response_one, mul_comm (2 * Real.pi), Real.cos_nat_mul_two_pi]
    ring
  simpa only [he, mul_zero, zero_mul, sub_zero] using
    actual_remainder_comparison (q := (n : ℝ)) (by exact_mod_cast hn)

/-- Equal-height correction with the exact zero count normalization. -/
def tieTerm (T q : ℝ) : ℝ :=
  q * ((actualCollision T : ℝ) / (T * Real.log T / (2 * Real.pi)) - 1)

/-- The target on all rational widths, stated in terms of the measured
increment at actual zero occurrences. -/
def RationalSampledLimit : Prop :=
  ∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ => sampledArgumentIncrement T q)
    atTop (𝓝 (sineGapMass q - q))

/-- Exact criterion for the sampled limit. Both error terms are retained. -/
theorem sampled_iff_corrected_remainder :
    RationalSampledLimit ↔ ∀ q : ℚ, 0 < q →
      Tendsto (fun T : ℝ => remainderTrace T q - 2 * response q 1 * edgeMass T -
        highVariance q - tieTerm T q) atTop (𝓝 0) := by
  unfold RationalSampledLimit
  rw [← positiveGapPCC_iff_rationalSampledArgumentIncrement,
    positiveGapPCC_iff_collisionCorrectedPureArgument]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [sineVariance_split hr]
  have hc := actual_remainder_comparison hr
  constructor
  · intro h
    have hd := h.sub hc
    rw [sub_zero] at hd
    apply hd.congr'
    filter_upwards with T
    unfold tieTerm
    ring
  · intro h
    have hd := h.add hc
    rw [add_zero] at hd
    apply hd.congr'
    filter_upwards with T
    unfold tieTerm
    ring

/-- The exact high-frequency limit proposed in the research note. -/
def HighFrequencyLimit : Prop :=
  ∀ q : ℚ, 0 < q → Tendsto (fun T : ℝ => remainderTrace T q) atTop (𝓝 (highVariance q))

/-- With the edge included, an uncentered high-frequency limit controls
even the coincident atom and yields the sampled limit. -/
theorem sampled_of_edge_adjusted_high
    (h : ∀ q : ℚ, 0 < q → Tendsto
      (fun T : ℝ => remainderTrace T q - 2 * response q 1 * edgeMass T)
        atTop (𝓝 (highVariance q))) : RationalSampledLimit := by
  apply positiveGapPCC_iff_rationalSampledArgumentIncrement.mp
  apply positiveGapPCC_of_sineWindowMoment
  apply sineWindowMoment_of_rational
  intro q hq
  have hr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hd := (unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hr.le).add
    ((actual_remainder_comparison hr).add ((h q hq).const_add (lowVariance q)))
  rw [zero_add, zero_add, ← sineVariance_split hr] at hd
  have he := hd.add_const ((q : ℝ)^2)
  rw [sub_add_cancel] at he
  apply he.congr'
  filter_upwards with T
  ring

/-- Conditional fixed-width theorem with exactly two inputs, the proposed
remainder limit and vanishing of the single Landau scalar. -/
theorem sampled_of_high_and_edge (hh : HighFrequencyLimit)
    (he : Tendsto edgeMass atTop (𝓝 0)) : RationalSampledLimit := by
  apply sampled_of_edge_adjusted_high
  intro q hq
  simpa only [mul_zero, sub_zero] using
    (hh q hq).sub (he.const_mul (2 * response q 1))

/-- The single width 1/2 detects the entire remaining mixed-term error. -/
theorem mixed_half_iff_edge :
    Tendsto (fun T : ℝ => incrementCovariance T (shift T (1/2)) (remainder T) (fullPrime T) -
      horizontalTrace T (shift T (1/2)) (primeCutoff (2*T))) atTop (𝓝 0) ↔
    Tendsto edgeMass atTop (𝓝 0) := by
  have hc := mixed_sub_horizontal_add_edge (q := 1/2) (by norm_num)
  have hn : response (1/2) 1 ≠ 0 := by
    rw [response_one, show 2 * Real.pi * (1/2) = Real.pi by ring, Real.cos_pi]
    positivity
  constructor
  · intro h
    simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ hn, sub_zero, zero_div] using
      ((hc.sub h).div_const (response (1/2) 1))
  · intro h
    simpa only [add_sub_cancel_right, mul_zero, sub_zero] using
      hc.sub (h.const_mul (response (1/2) 1))

/-- Assuming the proposed high-frequency law, the single scalar is also
necessary for strict pair correlation. Width 1 first isolates ties, then
width 1/2 isolates the edge. No separate simplicity hypothesis is used. -/
theorem sampled_iff_edge_of_high (hh : HighFrequencyLimit) :
    RationalSampledLimit ↔ Tendsto edgeMass atTop (𝓝 0) := by
  refine ⟨fun h => ?_, sampled_of_high_and_edge hh⟩
  have hl := sampled_iff_corrected_remainder.mp h
  have hd (q : ℚ) (hq : 0 < q) :
      Tendsto (fun T => 2 * response q 1 * edgeMass T + tieTerm T q)
        atTop (𝓝 0) := by
    have he := ((hh q hq).sub_const (highVariance q)).sub (hl q hq)
    simp only [sub_self] at he
    apply he.congr'
    filter_upwards with T
    ring
  have h1 : response 1 1 = 0 := by
    rw [response_one, mul_one, Real.cos_two_pi]
    ring
  have ht : Tendsto (fun T => tieTerm T 1) atTop (𝓝 0) := by
    simpa only [Rat.cast_one, h1, mul_zero, zero_mul, zero_add] using hd 1 (by norm_num)
  have hn : 2 * response (1/2) 1 ≠ 0 := by
    rw [response_one, show 2 * Real.pi * (1/2) = Real.pi by ring, Real.cos_pi]
    positivity
  have ha := hd (1/2) (by norm_num)
  norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at ha
  have ht' : Tendsto (fun T => tieTerm T (1/2)) atTop (𝓝 0) := by
    have he := ht.const_mul (1/2 : ℝ)
    simpa only [tieTerm, one_mul, mul_zero] using he
  simpa only [add_sub_cancel_right, mul_div_cancel_left₀ _ hn, sub_zero, zero_div] using
    (ha.sub ht').div_const (2 * response (1/2) 1)

/-- Form of the requested sampled limit with the Gonek-type saving
and the high-frequency hypothesis displayed separately. -/
theorem sampledArgumentIncrement_of_selberg (hG : PrimeLandauSaving)
    (hY : HighFrequencyLimit) (q : ℚ) (hq : 0 < q) :
    Tendsto (fun T : ℝ => sampledArgumentIncrement T q)
      atTop (𝓝 (sineGapMass q - q)) :=
  sampled_of_high_and_edge hY (edge_tendsto_of_saving hG) q hq

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
