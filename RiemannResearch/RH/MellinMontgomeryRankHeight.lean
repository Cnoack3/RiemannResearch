import RiemannResearch.RH.MellinExponentialHeightEmptyLimit
import RiemannResearch.RH.MellinFrequencyLogUpper
import RiemannResearch.RH.MellinFrequencyCellCutoff
import RiemannResearch.RH.MellinFrequencyScalingTargets
import RiemannResearch.RH.MellinWindowCount
import RiemannResearch.Probability.ContinuousProjectionFredholm
import RiemannResearch.LinearAlgebra.WindowCompressionComparison
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Rank and height in the Montgomery chart for the finite legal Mellin process

The chart t = T + 2πx/log T converts the reference measure dt/(2π) to
dx/log T. The cutoff estimate for the conductor prefix gives a uniform
kernel bound. Subpolynomial ranks therefore give local holes with probability
tending to one. Unit diagonal intensity at even a single unfolded point
requires a lower rank exponent of at least one third.

The schedule may be indexed by real heights or by any type equipped with a
filter. Only eventual conditions at large height matter. The extended
nonnegative real liminf also covers schedules with superpolynomial growth.
The exact cell coefficients give a vanishing diagonal at the cubic schedule
and raise the necessary exponent at the center to two thirds.
All count and compression statements refer to the finite law `mellinLaw`.

Source: the user's rank-height deduction from the exponential-prefix result.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal ComplexConjugate ComplexOrder

namespace RiemannResearch.RH.Pareto.MellinFrequency

def prefixRankExponent (n : ℕ) (T : ℝ) : ℝ := Real.log ((n : ℝ) + 1) / Real.log T

def montgomeryPrefixPoint (T x : ℝ) : ℝ := T + 2 * Real.pi * x / Real.log T

def montgomeryPrefixKernel (n : ℕ) (T x y : ℝ) : ℂ :=
  (((Real.log T)⁻¹ : ℝ) : ℂ) * kernel n (montgomeryPrefixPoint T x) (montgomeryPrefixPoint T y)

def montgomeryPrefixWindow (T a b : ℝ) : Set ℝ :=
  Set.Ioc (montgomeryPrefixPoint T a) (montgomeryPrefixPoint T b)

abbrev montgomeryPrefixCompression (n : ℕ) (T a b : ℝ) :=
  mellinWindowCompression n (montgomeryPrefixWindow T a b)

theorem montgomeryPrefixKernel_diagonal (n : ℕ) (T x : ℝ) :
    (montgomeryPrefixKernel n T x x).re =
      (kernel n (montgomeryPrefixPoint T x) (montgomeryPrefixPoint T x)).re / Real.log T := by
  simp only [montgomeryPrefixKernel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, div_eq_mul_inv, mul_comm]

/-- The original logarithmic majorant bounds every entry, uniformly in x and y. -/
theorem montgomeryPrefixKernel_norm_le (n : ℕ) {T : ℝ} (hT : 1 < T) (x y : ℝ) :
    ‖montgomeryPrefixKernel n T x y‖ ≤ prefixLogUpper n / Real.log T := by
  simp only [montgomeryPrefixKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.log_pos hT).le), div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left (legal_kernel_norm_log_upper n _ _)
    (inv_nonneg.mpr (Real.log_pos hT).le)).trans_eq (mul_comm _ _)

theorem montgomeryPrefixKernel_diagonal_bounds (n : ℕ) {T : ℝ} (hT : 1 < T) (x : ℝ) :
    0 ≤ (montgomeryPrefixKernel n T x x).re ∧
      (montgomeryPrefixKernel n T x x).re ≤ prefixLogUpper n / Real.log T := by
  rw [montgomeryPrefixKernel_diagonal]
  constructor
  · apply div_nonneg _ (Real.log_pos hT).le
    rw [diagonal_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact div_le_div_of_nonneg_right (legal_diagonal_log_upper n _) (Real.log_pos hT).le

theorem montgomeryPrefixWindow_measure {T a b : ℝ} (hT : 1 < T) (hab : a ≤ b) :
    frequencyMeasure.real (montgomeryPrefixWindow T a b) = (b - a) / Real.log T := by
  have hlog := Real.log_pos hT
  have horder : montgomeryPrefixPoint T a ≤ montgomeryPrefixPoint T b :=
    add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 2 * Real.pi)) hlog.le)
  change (frequencyMeasure (montgomeryPrefixWindow T a b)).toReal = _
  rw [frequencyMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi)),
    montgomeryPrefixWindow, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr horder)]
  dsimp [montgomeryPrefixPoint]
  field_simp [Real.pi_ne_zero, hlog.ne']
  ring

theorem montgomeryPrefixCompression_posSemidef (n : ℕ) (T a b : ℝ) :
    (montgomeryPrefixCompression n T a b).PosSemidef :=
  ContinuousProjectionDPP.windowCompression_posSemidef frequencyMeasure (angularFeatures n)
    (fun i => modeFeature_memLp i.val) _

/-- The finite positive compression has exactly the physical diagonal integral
as its trace norm, including the dt/(2π) reference measure. -/
theorem montgomeryPrefixCompression_traceNorm_eq_integral (n : ℕ) (T a b : ℝ) :
    Zeta23.Tail.traceNorm (montgomeryPrefixCompression_posSemidef n T a b).isHermitian =
      ∫ t in montgomeryPrefixWindow T a b, (kernel n t t).re ∂frequencyMeasure := by
  rw [WindowComparison.traceNorm_eq_trace (montgomeryPrefixCompression_posSemidef n T a b)]
  have ht := ContinuousProjectionDPP.windowCompression_trace frequencyMeasure
    (angularFeatures n) (fun i => modeFeature_memLp i.val) (montgomeryPrefixWindow T a b)
  rw [angularFeatures_kernel] at ht
  have hi : Integrable (fun t => kernel n t t) frequencyMeasure := by
    rw [← angularFeatures_kernel n]
    exact ContinuousProjectionDPP.kernel_diagonal_integrable
      (angularFeatures n) (fun i => modeFeature_memLp i.val)
  exact (congrArg Complex.re ht).trans (integral_re hi.integrableOn).symm

theorem montgomeryPrefixCompression_traceNorm_le (n : ℕ) {T a b : ℝ}
    (hT : 1 < T) (hab : a ≤ b) :
    Zeta23.Tail.traceNorm (montgomeryPrefixCompression_posSemidef n T a b).isHermitian ≤
      (prefixLogUpper n / Real.log T) * (b - a) := by
  let I := montgomeryPrefixWindow T a b
  have hfinite : frequencyMeasure I < ⊤ := by
    rw [frequencyMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [I, montgomeryPrefixWindow])
  let : IsFiniteMeasure (frequencyMeasure.restrict I) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hi : Integrable (fun t => (kernel n t t).re) frequencyMeasure := by
    rw [← angularFeatures_kernel n]
    exact (ContinuousProjectionDPP.kernel_diagonal_integrable
      (angularFeatures n) (fun i => modeFeature_memLp i.val)).re
  rw [montgomeryPrefixCompression_traceNorm_eq_integral]
  calc
    _ ≤ ∫ _t in I, prefixLogUpper n ∂frequencyMeasure :=
      integral_mono hi.integrableOn (integrable_const _) (fun t => legal_diagonal_log_upper n t)
    _ = frequencyMeasure.real I * prefixLogUpper n := by
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    _ = _ := by rw [montgomeryPrefixWindow_measure hT hab]; ring

section Schedule
variable {ι : Type*} {l : Filter ι} {rank : ι → ℕ} {height : ι → ℝ}

private theorem prefixError_tendsto (hT : Tendsto height l atTop)
    (hr : Tendsto (fun i => prefixRankExponent (rank i) (height i)) l (𝓝 0)) :
    Tendsto (fun i => prefixLogUpper (rank i) / Real.log (height i)) l (𝓝 0) := by
  have hconst : Tendsto (fun i => 256 / Real.log (height i)) l (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hT)
  simpa only [prefixRankExponent, prefixLogUpper, linearBandwidth, add_div, mul_div_assoc,
    mul_zero, add_zero] using (hr.const_mul 16).add hconst

/-- Uniform on the entire unfolded plane, without a growth or monotonicity
assumption on the rank beyond the stated subpolynomial condition. -/
theorem montgomeryPrefixKernel_uniformly_empty (hT : Tendsto height l atTop)
    (hr : Tendsto (fun i => prefixRankExponent (rank i) (height i)) l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ x y, ‖montgomeryPrefixKernel (rank i) (height i) x y‖ < ε := by
  intro ε hε
  filter_upwards [hT.eventually (eventually_gt_atTop 1),
    (prefixError_tendsto hT hr).eventually (gt_mem_nhds hε)] with i hi he x y
  exact (montgomeryPrefixKernel_norm_le (rank i) hi x y).trans_lt he

theorem montgomeryPrefixCompression_traceNorm_tendsto (hT : Tendsto height l atTop)
    (hr : Tendsto (fun i => prefixRankExponent (rank i) (height i)) l (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => Zeta23.Tail.traceNorm
      (montgomeryPrefixCompression_posSemidef (rank i) (height i) a b).isHermitian) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0) from tendsto_const_nhds)
    (by simpa using (prefixError_tendsto hT hr).mul_const (b - a))
    (Eventually.of_forall fun i => Zeta23.Tail.traceNorm_nonneg _)
  filter_upwards [hT.eventually (eventually_gt_atTop 1)] with i hi
  exact montgomeryPrefixCompression_traceNorm_le (rank i) hi hab

theorem montgomeryPrefixCompression_hs_tendsto (hT : Tendsto height l atTop)
    (hr : Tendsto (fun i => prefixRankExponent (rank i) (height i)) l (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => RHLinalg.frobSq (montgomeryPrefixCompression (rank i) (height i) a b))
      l (𝓝 0) := by
  apply squeeze_zero (fun i => ?_) (fun i => Zeta23.Tail.frobSq_le_traceNorm_sq
    (montgomeryPrefixCompression_posSemidef (rank i) (height i) a b).isHermitian)
    (by simpa using (montgomeryPrefixCompression_traceNorm_tendsto hT hr hab).pow 2)
  rw [RHLinalg.frobSq_hermitian_eq_sum_sq_eigenvalues
    (montgomeryPrefixCompression_posSemidef (rank i) (height i) a b).isHermitian]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem montgomeryPrefixCompression_det_tendsto (hT : Tendsto height l atTop)
    (hr : Tendsto (fun i => prefixRankExponent (rank i) (height i)) l (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    Tendsto (fun i => (1 + z • montgomeryPrefixCompression (rank i) (height i) a b).det)
      l (𝓝 1) := by
  have htrace : Tendsto (fun i => RHLinalg.rtrace
      (montgomeryPrefixCompression (rank i) (height i) a b)) l (𝓝 0) :=
    (montgomeryPrefixCompression_traceNorm_tendsto hT hr hab).congr fun i =>
      WindowComparison.traceNorm_eq_trace (montgomeryPrefixCompression_posSemidef _ _ _ _)
  have hlim : Tendsto (fun i => Real.exp (‖z‖ * RHLinalg.rtrace
      (montgomeryPrefixCompression (rank i) (height i) a b)) - 1) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero, sub_self] using
      ((Real.continuous_exp.tendsto _).comp (htrace.const_mul ‖z‖)).sub_const 1
  have hz := squeeze_zero_norm (fun i => WindowComparison.det_distance_le_exp_trace
    (montgomeryPrefixCompression_posSemidef (rank i) (height i) a b) z) hlim
  simpa using hz.add_const 1

theorem montgomeryPrefixWindowCount_generating_tendsto (hT : Tendsto height l atTop)
    (hr : Tendsto (fun i => prefixRankExponent (rank i) (height i)) l (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    Tendsto (fun i => ∫ x, z ^ mellinWindowCount (rank i) (montgomeryPrefixWindow (height i) a b) x
      ∂mellinLaw (rank i)) l (𝓝 1) := by
  apply (montgomeryPrefixCompression_det_tendsto hT hr hab (z - 1)).congr
  intro i
  exact (ContinuousProjectionDPP.windowCount_generating_det (angularFeatures (rank i))
    (fun j => modeFeature_memLp j.val) (angularFeatures_gram _) measurableSet_Ioc z).symm

theorem montgomeryPrefixWindow_fredholm_tendsto (hT : Tendsto height l atTop)
    (hr : Tendsto (fun i => prefixRankExponent (rank i) (height i)) l (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    Tendsto (fun i => ContinuousProjectionDPP.finiteKernelFredholmSeries
      (frequencyMeasure.restrict (montgomeryPrefixWindow (height i) a b))
      (angularFeatures (rank i)) z) l (𝓝 1) := by
  apply (montgomeryPrefixWindowCount_generating_tendsto hT hr hab (z + 1)).congr
  intro i
  simpa only [mellinWindowCount, mellinLaw, add_sub_cancel_right] using
    ContinuousProjectionDPP.windowCount_generating_fredholm (angularFeatures (rank i))
      (fun j => modeFeature_memLp j.val) (angularFeatures_gram (rank i))
      (I := montgomeryPrefixWindow (height i) a b) measurableSet_Ioc (z + 1)

/-- Holes on each fixed unfolded interval have probability tending to one
under the actual rank-dependent Mellin sampling law. -/
theorem montgomeryPrefixWindowCount_hole_tendsto (hT : Tendsto height l atTop)
    (hr : Tendsto (fun i => prefixRankExponent (rank i) (height i)) l (𝓝 0))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun i => (mellinLaw (rank i)).real
      {x | mellinWindowCount (rank i) (montgomeryPrefixWindow (height i) a b) x = 0}) l (𝓝 1) := by
  have h := (Complex.continuous_re.tendsto 1).comp
    (montgomeryPrefixWindowCount_generating_tendsto hT hr hab 0)
  apply (show Tendsto _ l (𝓝 (1 : ℝ)) by simpa only [Complex.one_re] using h).congr
  intro i
  let N := mellinWindowCount (rank i) (montgomeryPrefixWindow (height i) a b)
  have hE : MeasurableSet {x | N x = 0} :=
    (measurableSet_singleton (0 : ℕ)).preimage (mellinWindowCount_measurable _ measurableSet_Ioc)
  have he : (fun x => (0 : ℂ) ^ N x) = {x | N x = 0}.indicator (fun _ => (1 : ℂ)) := by
    funext x
    by_cases hx : N x = 0 <;> simp [hx]
  change (∫ x, (0 : ℂ) ^ N x ∂mellinLaw (rank i)).re = _
  rw [he, integral_indicator hE, setIntegral_const, Complex.real_smul, mul_one, Complex.ofReal_re]

end Schedule

/-- The cubic cutoff in square-root intensity units, with its finite-height
remainder. -/
theorem montgomeryPrefixKernel_sqrt_diagonal_le (n : ℕ) {T : ℝ} (hT : 1 < T) (x : ℝ) :
    Real.sqrt (montgomeryPrefixKernel n T x x).re ≤
      Real.sqrt (3 * prefixRankExponent n T) + 8 / Real.sqrt (Real.log T) := by
  let t := montgomeryPrefixPoint T x
  have hdiag : 0 ≤ (kernel n t t).re := by
    rw [diagonal_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hk := Real.sqrt_le_sqrt (legal_diagonal_cubic_log_upper n t)
  rw [Real.sqrt_sq (by positivity)] at hk
  rw [montgomeryPrefixKernel_diagonal, Real.sqrt_div hdiag, prefixRankExponent,
    ← mul_div_assoc, Real.sqrt_div (by positivity), ← add_div]
  exact div_le_div_of_nonneg_right hk (Real.sqrt_pos.mpr (Real.log_pos hT)).le

/-- Inverting the finite-height bound gives a lower bound with a finite limit,
even when the schedule's upper rank exponent is unbounded. -/
theorem montgomeryPrefix_rank_lower (n : ℕ) {T : ℝ} (hT : 1 < T) (x : ℝ) :
    (max (Real.sqrt (montgomeryPrefixKernel n T x x).re - 8 / Real.sqrt (Real.log T)) 0) ^ 2 / 3
      ≤ prefixRankExponent n T := by
  have hr : 0 ≤ prefixRankExponent n T :=
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Real.log_pos hT).le
  have h := max_le (sub_le_iff_le_add.mpr (montgomeryPrefixKernel_sqrt_diagonal_le n hT x))
    (Real.sqrt_nonneg (3 * prefixRankExponent n T))
  have hs := pow_le_pow_left₀ (le_max_right _ (0 : ℝ)) h 2
  rw [Real.sq_sqrt (by positivity)] at hs
  linarith

section UnitIntensity
variable {ι : Type*} {l : Filter ι} {rank : ι → ℕ} {height x : ι → ℝ}

private theorem montgomeryRankLower_tendsto (hT : Tendsto height l atTop)
    (hu : Tendsto (fun i => (montgomeryPrefixKernel (rank i) (height i) (x i) (x i)).re) l (𝓝 1)) :
    Tendsto (fun i => (max (Real.sqrt (montgomeryPrefixKernel (rank i) (height i) (x i) (x i)).re -
      8 / Real.sqrt (Real.log (height i))) 0) ^ 2 / 3) l (𝓝 (1 / 3)) := by
  have hcost : Tendsto (fun i => 8 / Real.sqrt (Real.log (height i))) l (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hT))
  simpa using (((((Real.continuous_sqrt.tendsto 1).comp hu).sub hcost).max
    (tendsto_const_nhds (x := (0 : ℝ)))).pow 2).div_const 3

/-- Unit diagonal intensity at one possibly moving point forces a rank
exponent of at least 1/3. ENNReal includes the value +∞. -/
theorem montgomeryPrefix_unitIntensity_liminf [NeBot l] (hT : Tendsto height l atTop)
    (hu : Tendsto (fun i => (montgomeryPrefixKernel (rank i) (height i) (x i) (x i)).re) l (𝓝 1)) :
    ENNReal.ofReal (1 / 3) ≤ liminf
      (fun i => ENNReal.ofReal (prefixRankExponent (rank i) (height i))) l := by
  have hl := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (montgomeryRankLower_tendsto hT hu)
  rw [← hl.liminf_eq]
  refine liminf_le_liminf ?_ (isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩)
    (isCoboundedUnder_ge_of_le l (fun _ => le_top))
  filter_upwards [hT.eventually (eventually_gt_atTop 1)] with i hi
  exact ENNReal.ofReal_le_ofReal (montgomeryPrefix_rank_lower (rank i) hi (x i))

end UnitIntensity

/-- At the origin the real gauge phase cancels. This exact identity also
handles schedules whose scale is only asymptotically Montgomery. -/
private theorem scaledKernel_origin_normalization (p : FrequencyScaling) (i : ℕ)
    (hs : 0 < p.scale i) (hT : 1 < p.center i) :
    ((2 * Real.pi * p.scale i) / Real.log (p.center i)) * (scaledKernel p i 0 0).re =
      (montgomeryPrefixKernel (p.rank i) (p.center i) 0 0).re := by
  let u := Complex.exp ((p.phase i 0 : ℂ) * Complex.I)
  have hu : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [u, Complex.norm_exp, Complex.mul_re]
  have he : scaledKernel p i 0 0 =
      ((1 / (2 * Real.pi * p.scale i) : ℝ) : ℂ) * kernel (p.rank i) (p.center i) (p.center i) := by
    simp only [scaledKernel, zero_div, add_zero]
    rw [mul_assoc _ u (star u), hu, mul_one]
  rw [he, montgomeryPrefixKernel_diagonal]
  simp only [montgomeryPrefixPoint, mul_zero, zero_div, add_zero, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [Real.pi_ne_zero, hs.ne', (Real.log_pos hT).ne']

private theorem montgomeryPrefix_unit_of_sine {p : FrequencyScaling} (hs : SineKernelLimitTarget p)
    (hm : MontgomeryScaleTarget p) :
    Tendsto (fun i => (montgomeryPrefixKernel (p.rank i) (p.center i) 0 0).re) atTop (𝓝 1) := by
  have hdiag : Tendsto (fun i => (scaledKernel p i 0 0).re) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sineKernel_diagonal, Complex.one_re] using
      (Complex.continuous_re.tendsto (sineKernel 0 0)).comp (hs.2.2 0 0)
  apply (show Tendsto _ atTop (𝓝 (1 : ℝ)) by simpa only [one_mul] using hm.2.mul hdiag).congr'
  filter_upwards [hm.1.eventually (eventually_gt_atTop 1)] with i hi
  exact scaledKernel_origin_normalization p i (hs.1 i) hi

theorem sine_montgomery_rankExponent_liminf {p : FrequencyScaling} (hs : SineKernelLimitTarget p)
    (hm : MontgomeryScaleTarget p) :
    ENNReal.ofReal (1 / 3) ≤ liminf (fun i => ENNReal.ofReal
      (prefixRankExponent (p.rank i) (p.center i))) atTop :=
  montgomeryPrefix_unitIntensity_liminf (x := fun _ => 0) hm.1 (montgomeryPrefix_unit_of_sine hs hm)

theorem montgomery_not_sine_of_subpolynomial_rank {p : FrequencyScaling} (hm : MontgomeryScaleTarget p)
    (hr : Tendsto (fun i => prefixRankExponent (p.rank i) (p.center i)) atTop (𝓝 0)) :
    ¬ SineKernelLimitTarget p := by
  intro hs
  have hzero : liminf (fun i => ENNReal.ofReal (prefixRankExponent (p.rank i) (p.center i)))
      atTop = 0 := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr).liminf_eq
  have h := sine_montgomery_rankExponent_liminf hs hm
  rw [hzero] at h
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3))) h

/-- A polynomial upper envelope on the actual ranks excludes the sine target
below exponent 1/3. All gauge phases and asymptotically Montgomery scales
are allowed. -/
theorem montgomery_not_sine_of_polynomial_rank {p : FrequencyScaling} (hm : MontgomeryScaleTarget p)
    {C α : ℝ} (hC : 0 ≤ C) (hα : α < 1 / 3)
    (hr : ∀ᶠ i in atTop, (p.rank i : ℝ) ≤ C * (p.center i) ^ α) : ¬ SineKernelLimitTarget p := by
  intro hs
  let β := max α 0
  have hT := hm.1.eventually (eventually_gt_atTop 1)
  have hupper : ∀ᶠ i in atTop, prefixRankExponent (p.rank i) (p.center i) ≤
      β + Real.log (C + 1) / Real.log (p.center i) := by
    filter_upwards [hT, hr] with i hi hri
    have hpow := Real.rpow_le_rpow_of_exponent_le hi.le (le_max_left α 0)
    have hone := Real.one_le_rpow hi.le (le_max_right α 0)
    have he : (p.rank i : ℝ) + 1 ≤ (C + 1) * (p.center i) ^ β := by
      calc
        _ ≤ C * (p.center i) ^ β + (p.center i) ^ β :=
          add_le_add (hri.trans (mul_le_mul_of_nonneg_left hpow hC)) hone
        _ = _ := by ring
    have hlog := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by positivity : C + 1 ≠ 0)
      (Real.rpow_pos_of_pos (zero_lt_one.trans hi) β).ne',
      Real.log_rpow (zero_lt_one.trans hi)] at hlog
    unfold prefixRankExponent
    apply (div_le_iff₀ (Real.log_pos hi)).mpr
    rw [add_mul, div_mul_cancel₀ _ (Real.log_pos hi).ne']
    linarith
  have hconst : Tendsto (fun i => Real.log (C + 1) / Real.log (p.center i)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hm.1)
  have hu : Tendsto (fun i => β + Real.log (C + 1) / Real.log (p.center i)) atTop (𝓝 β) := by
    simpa using hconst.const_add β
  have hl := montgomeryRankLower_tendsto (x := fun _ => 0) hm.1
    (montgomeryPrefix_unit_of_sine hs hm)
  have hle : 1 / 3 ≤ β := le_of_tendsto_of_tendsto hl hu (by
    filter_upwards [hT, hupper] with i hi hi'
    exact (montgomeryPrefix_rank_lower (p.rank i) hi 0).trans hi')
  exact (not_le_of_gt (max_lt hα (by norm_num : (0 : ℝ) < 1 / 3))) hle

/-- The literal polynomial endpoint, using the natural floor of the real cube root. -/
def cubicPrefixRank (T : ℝ) : ℕ := ⌊T ^ (1 / 3 : ℝ)⌋₊

private theorem cubicPrefixRank_cube_le {T : ℝ} (hT : 1 ≤ T) :
    ((cubicPrefixRank T : ℝ) + 1) ^ 3 ≤ 8 * T := by
  let u := T ^ (1 / 3 : ℝ)
  have hT0 := zero_lt_one.trans_le hT
  have hu : 1 ≤ u := Real.one_le_rpow hT (by norm_num)
  have hcube : u ^ 3 = T := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hT0.le]
    norm_num
  have hfloor : (cubicPrefixRank T : ℝ) ≤ u := Nat.floor_le (zero_le_one.trans hu)
  calc
    _ ≤ (2 * u) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hfloor, hu]) 3
    _ = _ := by rw [mul_pow, hcube]; norm_num

/-- The exact cubic endpoint has a uniform O(1/log T) diagonal on each fixed
unfolded window, including frequencies away from the chart origin. -/
theorem cubicPrefix_diagonal_window_bound (R : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, |x| ≤ R →
      (montgomeryPrefixKernel (cubicPrefixRank T) T x x).re ≤
        (Real.sqrt (Real.log 16) + 12) ^ 2 / Real.log T := by
  have hshift : Tendsto (fun T : ℝ => 2 * Real.pi * R / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ), hshift.eventually (gt_mem_nhds zero_lt_one)]
    with T hT hcost x hx
  let t := montgomeryPrefixPoint T x
  have hlog := Real.log_pos (show 1 < T by linarith)
  have hdist : |2 * Real.pi * x / Real.log T| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos hlog]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity))
      hlog.le).trans hcost.le
  have ht : T / 2 ≤ t := by
    change _ ≤ T + 2 * Real.pi * x / Real.log T
    linarith only [(abs_le.mp hdist).1, hT]
  have ht1 : 1 ≤ t := by linarith only [ht, hT]
  have hcube : ((cubicPrefixRank T : ℝ) + 1) ^ 3 ≤ 16 * t :=
    (cubicPrefixRank_cube_le (by linarith only [hT])).trans (by linarith only [ht])
  have he := Real.log_le_log (by positivity) hcube
  rw [Real.log_pow, Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (zero_lt_one.trans_le ht1).ne'] at he
  have hmax : max (3 * Real.log ((cubicPrefixRank T : ℝ) + 1) - Real.log t) 0 ≤ Real.log 16 :=
    max_le (by norm_num only [Nat.cast_ofNat] at he; linarith only [he])
      (Real.log_nonneg (by norm_num))
  rw [montgomeryPrefixKernel_diagonal]
  apply div_le_div_of_nonneg_right _ hlog.le
  exact (legal_diagonal_height_log_upper (cubicPrefixRank T) ht1).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt hmax) le_rfl) 2)

/-- At each fixed unfolded point the legal Mellin diagonal converges to zero
at rank floor(T^(1/3)). -/
theorem cubicPrefix_diagonal_tendsto_zero (x : ℝ) :
    Tendsto (fun T : ℝ => (montgomeryPrefixKernel (cubicPrefixRank T) T x x).re) atTop (𝓝 0) := by
  have hcap : Tendsto (fun T : ℝ => (Real.sqrt (Real.log 16) + 12) ^ 2 / Real.log T)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) from tendsto_const_nhds) hcap
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact (montgomeryPrefixKernel_diagonal_bounds (cubicPrefixRank T) hT x).1
  · filter_upwards [cubicPrefix_diagonal_window_bound |x|] with T hT
    exact hT x le_rfl

/-- The leading normalized intensity at the center is controlled by the
positive part of 3 times the rank exponent minus one. -/
theorem montgomeryPrefix_center_sqrt_le (n : ℕ) {T : ℝ} (hT : 1 < T) :
    Real.sqrt (montgomeryPrefixKernel n T 0 0).re ≤
      Real.sqrt (max (3 * prefixRankExponent n T - 1) 0) + 12 / Real.sqrt (Real.log T) := by
  have hL := Real.log_pos hT
  have hdiag : 0 ≤ (kernel n T T).re := by
    rw [diagonal_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := Real.sqrt_le_sqrt (legal_diagonal_height_log_upper n hT.le)
  rw [Real.sqrt_sq (by positivity)] at hs
  have he : max (3 * Real.log ((n : ℝ) + 1) - Real.log T) 0 / Real.log T =
      max (3 * prefixRankExponent n T - 1) 0 := by
    rw [← max_div_div_right hL.le, sub_div, div_self hL.ne', zero_div, mul_div_assoc]
    rfl
  simp only [montgomeryPrefixKernel_diagonal, montgomeryPrefixPoint, mul_zero, zero_div, add_zero]
  rw [Real.sqrt_div hdiag]
  calc
    _ ≤ (Real.sqrt (max (3 * Real.log ((n : ℝ) + 1) - Real.log T) 0) + 12) /
        Real.sqrt (Real.log T) := div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = _ := by rw [add_div, ← Real.sqrt_div (le_max_right _ 0), he]

/-- A unit diagonal at the center requires lower rank exponent at least 2/3
along the given cofinal heights. There is no upper growth assumption on the rank. -/
theorem montgomeryPrefix_unit_center_two_thirds {ι : Type*} {l : Filter ι} [NeBot l]
    {rank : ι → ℕ} {height : ι → ℝ} (hT : Tendsto height l atTop)
    (hu : Tendsto (fun i => (montgomeryPrefixKernel (rank i) (height i) 0 0).re) l (𝓝 1)) :
    ENNReal.ofReal (2 / 3) ≤ liminf
      (fun i => ENNReal.ofReal (prefixRankExponent (rank i) (height i))) l := by
  let q (i : ι) := Real.sqrt (montgomeryPrefixKernel (rank i) (height i) 0 0).re -
    12 / Real.sqrt (Real.log (height i))
  have hcost : Tendsto (fun i => 12 / Real.sqrt (Real.log (height i))) l (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hT))
  have hq : Tendsto q l (𝓝 1) := by
    simpa [q, Function.comp_def] using ((Real.continuous_sqrt.tendsto 1).comp hu).sub hcost
  have hlo : ∀ᶠ i in l, (1 + q i ^ 2) / 3 ≤ prefixRankExponent (rank i) (height i) := by
    filter_upwards [hT.eventually (eventually_gt_atTop 1), hq.eventually (lt_mem_nhds zero_lt_one)]
      with i hi hqi
    have h : q i ≤ Real.sqrt (max (3 * prefixRankExponent (rank i) (height i) - 1) 0) :=
      sub_le_iff_le_add.mpr (montgomeryPrefix_center_sqrt_le (rank i) hi)
    have hm := Real.sqrt_pos.mp (hqi.trans_le h)
    have hp := (lt_max_iff.mp hm).resolve_right (lt_irrefl 0)
    rw [max_eq_left hp.le] at h
    have hs := pow_le_pow_left₀ hqi.le h 2
    rw [Real.sq_sqrt hp.le] at hs
    linarith only [hs]
  have hlim : Tendsto (fun i => (1 + q i ^ 2) / 3) l (𝓝 (2 / 3 : ℝ)) := by
    convert ((hq.pow 2).const_add 1).div_const 3 using 1 <;> norm_num
  have hcoe := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  rw [← hcoe.liminf_eq]
  refine liminf_le_liminf ?_ (isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩)
    (isCoboundedUnder_ge_of_le l (fun _ => le_top))
  exact hlo.mono fun _ h => ENNReal.ofReal_le_ofReal h

theorem sine_montgomery_rankExponent_two_thirds {p : FrequencyScaling}
    (hs : SineKernelLimitTarget p) (hm : MontgomeryScaleTarget p) :
    ENNReal.ofReal (2 / 3) ≤ liminf (fun i => ENNReal.ofReal
      (prefixRankExponent (p.rank i) (p.center i))) atTop :=
  montgomeryPrefix_unit_center_two_thirds hm.1 (montgomeryPrefix_unit_of_sine hs hm)

end RiemannResearch.RH.Pareto.MellinFrequency

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.montgomeryPrefixWindowCount_hole_tendsto'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Pareto.MellinFrequency.montgomeryPrefixWindowCount_hole_tendsto

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.sine_montgomery_rankExponent_liminf'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Pareto.MellinFrequency.sine_montgomery_rankExponent_liminf

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.cubicPrefix_diagonal_tendsto_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Pareto.MellinFrequency.cubicPrefix_diagonal_tendsto_zero

/--
info: 'RiemannResearch.RH.Pareto.MellinFrequency.sine_montgomery_rankExponent_two_thirds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RiemannResearch.RH.Pareto.MellinFrequency.sine_montgomery_rankExponent_two_thirds
