import RiemannResearch.RH.MellinLogUnfoldingBounds
import RiemannResearch.RH.MellinWindowCount
import RiemannResearch.LinearAlgebra.WindowCompressionComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# An unconditional empty Mellin-prefix limit at exponential moving height

The actual legal rank is n. The center is T_n=exp(n+1), and the unfolded
coordinate is t=T_n+2πx/(n+1). Thus log T_n=n+1, rank/log T_n→1, and the
inverse-spacing scale is exactly log T_n/(2π).

The proven uniform arithmetic bound K_n(t,t)≤16log(n+1)+256 forces the
actual local trace to zero on every fixed unfolded interval (a,b]. We prove
finite compression trace-norm and Hilbert–Schmidt control, then determinant
continuity, and only then actual count-PGF and hole-probability limits.

`Zeta23.Tail.traceNorm` is the repository's finite Hermitian matrix trace
norm, defined as the sum of absolute eigenvalues. No common-L² infinite
trace-class operator is constructed here. Determinant continuity is supplied
by the existing finite positive-compression estimate. No PNT, zero matching,
nonempty limit, sine limit, or Airy scaling is assumed or concluded.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate ComplexOrder

namespace RiemannResearch.RH.Pareto.MellinFrequency
open ProbabilityTheory

def linearBandwidth (n : ℕ) : ℝ := (n : ℝ) + 1

theorem linearBandwidth_pos (n : ℕ) : 0 < linearBandwidth n := by
  dsimp [linearBandwidth]
  positivity

theorem linearBandwidth_atTop : Tendsto linearBandwidth atTop atTop :=
  tendsto_atTop_mono (fun n => show (n : ℝ) ≤ linearBandwidth n by
    dsimp [linearBandwidth]; linarith) tendsto_natCast_atTop_atTop

def exponentialPrefixCenter (n : ℕ) : ℝ := Real.exp (linearBandwidth n)

def exponentialPrefixScaling : FrequencyScaling where
  rank := fun n => n
  center := exponentialPrefixCenter
  scale := fun n => linearBandwidth n / (2 * Real.pi)
  phase := fun _ _ => 0

theorem exponentialPrefixScaling_schedule :
    (∀ n, 0 < exponentialPrefixScaling.scale n) ∧
      Tendsto exponentialPrefixScaling.rank atTop atTop ∧
      Tendsto exponentialPrefixScaling.center atTop atTop ∧
      Tendsto exponentialPrefixScaling.scale atTop atTop := by
  refine ⟨(fun n => div_pos (linearBandwidth_pos n) (by positivity)), tendsto_id, ?_, ?_⟩
  · exact Real.tendsto_exp_atTop.comp linearBandwidth_atTop
  · exact linearBandwidth_atTop.atTop_div_const (by positivity)

theorem exponentialPrefixCenter_log (n : ℕ) :
    Real.log (exponentialPrefixCenter n) = linearBandwidth n :=
  Real.log_exp _

theorem exponentialPrefix_rank_logHeight :
    Tendsto (fun n : ℕ => (n : ℝ) / Real.log (exponentialPrefixCenter n)) atTop (𝓝 1) := by
  have h : Tendsto (fun n => 1 / linearBandwidth n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop linearBandwidth_atTop
  have he (n : ℕ) : (n : ℝ) / Real.log (exponentialPrefixCenter n) =
      1 - 1 / linearBandwidth n := by
    rw [exponentialPrefixCenter_log]
    field_simp [(linearBandwidth_pos n).ne']
    simp [linearBandwidth]
  simp_rw [he]
  simpa using tendsto_const_nhds.sub h

theorem exponentialPrefixScaling_montgomery : MontgomeryScaleTarget exponentialPrefixScaling := by
  refine ⟨exponentialPrefixScaling_schedule.2.2.1, ?_⟩
  have he (n : ℕ) :
      (2 * Real.pi * exponentialPrefixScaling.scale n) /
        Real.log (exponentialPrefixScaling.center n) = 1 := by
    change (2 * Real.pi * (linearBandwidth n / (2 * Real.pi))) /
      Real.log (exponentialPrefixCenter n) = 1
    rw [exponentialPrefixCenter_log]
    field_simp [(linearBandwidth_pos n).ne', (ne_of_gt (by positivity) : (2 * Real.pi : ℝ) ≠ 0)] <;> ring
  simp_rw [he]
  exact tendsto_const_nhds

def prefixLogUpper (n : ℕ) : ℝ := 16 * Real.log (linearBandwidth n) + 256

theorem prefixLogUpper_nonneg (n : ℕ) : 0 ≤ prefixLogUpper n := by
  have hl : 0 ≤ Real.log (linearBandwidth n) := Real.log_nonneg (by
    dsimp [linearBandwidth]; linarith [Nat.cast_nonneg (α := ℝ) n])
  dsimp [prefixLogUpper]
  positivity

def exponentialPrefixError (n : ℕ) : ℝ := prefixLogUpper n / linearBandwidth n

theorem exponentialPrefixError_tendsto : Tendsto exponentialPrefixError atTop (𝓝 0) := by
  have hlogR : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
  have hlog := hlogR.comp linearBandwidth_atTop
  have hinv : Tendsto (fun n => 1 / linearBandwidth n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop linearBandwidth_atTop
  have he (n : ℕ) : exponentialPrefixError n =
      16 * (Real.log (linearBandwidth n) / linearBandwidth n) +
        256 * (1 / linearBandwidth n) := by
    dsimp [exponentialPrefixError, prefixLogUpper]
    ring
  change Tendsto (fun n : ℕ => exponentialPrefixError n) atTop (𝓝 0)
  simp_rw [he]
  simpa using (hlog.const_mul 16).add (hinv.const_mul 256)

def exponentialPrefixKernel (n : ℕ) (x y : ℝ) : ℂ :=
  (((linearBandwidth n)⁻¹ : ℝ) : ℂ) * kernel n
    (exponentialPrefixCenter n + 2 * Real.pi * x / linearBandwidth n)
    (exponentialPrefixCenter n + 2 * Real.pi * y / linearBandwidth n)

theorem exponentialPrefixScaling_kernel (n : ℕ) (x y : ℝ) :
    scaledKernel exponentialPrefixScaling n x y = exponentialPrefixKernel n x y := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hH := (linearBandwidth_pos n).ne'
  have hden : 2 * Real.pi * (linearBandwidth n / (2 * Real.pi)) = linearBandwidth n := by
    field_simp [hp] <;> ring
  have harg (v : ℝ) : v / (linearBandwidth n / (2 * Real.pi)) =
      2 * Real.pi * v / linearBandwidth n := by
    field_simp [hp, hH] <;> ring
  simp only [scaledKernel, exponentialPrefixScaling, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, star_one, mul_one]
  rw [hden, harg x, harg y]
  simp only [exponentialPrefixKernel, one_div]

theorem legal_kernel_norm_log_upper (n : ℕ) (t u : ℝ) :
    ‖kernel n t u‖ ≤ prefixLogUpper n := by
  have hu : 0 ≤ (kernel n u u).re := by
    rw [diagonal_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ‖kernel n t u‖ ^ 2 ≤ (prefixLogUpper n) ^ 2 :=
    (kernel_cauchy n t u).trans (by
      simpa only [pow_two, prefixLogUpper, linearBandwidth] using
        mul_le_mul (legal_diagonal_log_upper n t) (legal_diagonal_log_upper n u)
          hu (prefixLogUpper_nonneg n))
  exact (sq_le_sq₀ (norm_nonneg _) (prefixLogUpper_nonneg n)).mp hsq

theorem exponentialPrefixKernel_norm_le (n : ℕ) (x y : ℝ) :
    ‖exponentialPrefixKernel n x y‖ ≤ exponentialPrefixError n := by
  simp only [exponentialPrefixKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (inv_nonneg.mpr (linearBandwidth_pos n).le)]
  calc
    _ ≤ (linearBandwidth n)⁻¹ * prefixLogUpper n :=
      mul_le_mul_of_nonneg_left (legal_kernel_norm_log_upper n _ _)
        (inv_nonneg.mpr (linearBandwidth_pos n).le)
    _ = _ := by dsimp [exponentialPrefixError]; ring

/-- The actual rescaled arithmetic kernel has the empty limit unconditionally. -/
theorem exponentialPrefixKernel_tendsto (x y : ℝ) :
    Tendsto (fun n => exponentialPrefixKernel n x y) atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => exponentialPrefixKernel_norm_le n x y) exponentialPrefixError_tendsto

theorem exponentialPrefixScaling_not_sine : ¬SineKernelLimitTarget exponentialPrefixScaling := by
  intro h
  have hs := h.2.2 0 0
  simp only [exponentialPrefixScaling_kernel, sineKernel_diagonal] at hs
  have hbad := tendsto_nhds_unique (exponentialPrefixKernel_tendsto 0 0) hs
  exact zero_ne_one hbad

def exponentialPrefixWindow (n : ℕ) (a b : ℝ) : Set ℝ :=
  Set.Ioc (exponentialPrefixCenter n + 2 * Real.pi * a / linearBandwidth n)
    (exponentialPrefixCenter n + 2 * Real.pi * b / linearBandwidth n)

def exponentialPrefixCompression (n : ℕ) (a b : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  mellinWindowCompression n (exponentialPrefixWindow n a b)

theorem exponentialPrefixCompression_posSemidef (n : ℕ) (a b : ℝ) :
    (exponentialPrefixCompression n a b).PosSemidef :=
  ContinuousProjectionDPP.windowCompression_posSemidef frequencyMeasure (angularFeatures n)
    (fun i => modeFeature_memLp i.val) _

private theorem exponentialPrefixWindow_order (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    exponentialPrefixCenter n + 2 * Real.pi * a / linearBandwidth n ≤
      exponentialPrefixCenter n + 2 * Real.pi * b / linearBandwidth n := by
  simpa only [add_comm] using add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hab (show (0 : ℝ) ≤ 2 * Real.pi by positivity))
      (linearBandwidth_pos n).le) (exponentialPrefixCenter n)

theorem exponentialPrefixWindow_finite (n : ℕ) (a b : ℝ) :
    frequencyMeasure (exponentialPrefixWindow n a b) < ⊤ := by
  rw [frequencyMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (by simp [exponentialPrefixWindow, Real.volume_Ioc])

/-- Exact mass in the reference measure dt/(2π), not in dt. -/
theorem exponentialPrefixWindow_measure (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    frequencyMeasure.real (exponentialPrefixWindow n a b) = (b - a) / linearBandwidth n := by
  change (frequencyMeasure (exponentialPrefixWindow n a b)).toReal = _
  rw [frequencyMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  rw [exponentialPrefixWindow, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (exponentialPrefixWindow_order n hab))]
  field_simp [(linearBandwidth_pos n).ne', (ne_of_gt (by positivity) : (2 * Real.pi : ℝ) ≠ 0)] <;> ring

theorem exponentialPrefixCompression_trace (n : ℕ) (a b : ℝ) :
    RHLinalg.rtrace (exponentialPrefixCompression n a b) =
      ∫ t in exponentialPrefixWindow n a b, (kernel n t t).re ∂frequencyMeasure := by
  have ht := ContinuousProjectionDPP.windowCompression_trace frequencyMeasure
    (angularFeatures n) (fun i => modeFeature_memLp i.val) (exponentialPrefixWindow n a b)
  rw [angularFeatures_kernel] at ht
  have hi : Integrable (fun t => kernel n t t) frequencyMeasure := by
    rw [← angularFeatures_kernel n]
    exact ContinuousProjectionDPP.kernel_diagonal_integrable
      (angularFeatures n) (fun i => modeFeature_memLp i.val)
  exact (congrArg Complex.re ht).trans (integral_re hi.integrableOn).symm

/-- Quantitative actual compression trace bound on each compact unfolded window. -/
theorem exponentialPrefixCompression_trace_bounds (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ RHLinalg.rtrace (exponentialPrefixCompression n a b) ∧
      RHLinalg.rtrace (exponentialPrefixCompression n a b) ≤
        exponentialPrefixError n * (b - a) := by
  letI : IsFiniteMeasure (frequencyMeasure.restrict (exponentialPrefixWindow n a b)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using exponentialPrefixWindow_finite n a b⟩
  have hi : Integrable (fun t => (kernel n t t).re) frequencyMeasure := by
    rw [← angularFeatures_kernel n]
    exact (ContinuousProjectionDPP.kernel_diagonal_integrable
      (angularFeatures n) (fun i => modeFeature_memLp i.val)).re
  have hn (t : ℝ) : 0 ≤ (kernel n t t).re := by
    rw [diagonal_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [exponentialPrefixCompression_trace]
  refine ⟨integral_nonneg hn, ?_⟩
  calc
    _ ≤ ∫ _t in exponentialPrefixWindow n a b, prefixLogUpper n ∂frequencyMeasure :=
      integral_mono hi.integrableOn (integrable_const _) (fun t => legal_diagonal_log_upper n t)
    _ = frequencyMeasure.real (exponentialPrefixWindow n a b) * prefixLogUpper n := by
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    _ = exponentialPrefixError n * (b - a) := by
      rw [exponentialPrefixWindow_measure n hab]
      dsimp [exponentialPrefixError]
      ring

theorem exponentialPrefixCompression_trace_tendsto {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n => RHLinalg.rtrace (exponentialPrefixCompression n a b)) atTop (𝓝 0) :=
  squeeze_zero (fun n => (exponentialPrefixCompression_trace_bounds n hab).1)
    (fun n => (exponentialPrefixCompression_trace_bounds n hab).2)
    (by simpa using exponentialPrefixError_tendsto.mul_const (b - a))

/-- Quantitative control in the repository's finite Hermitian trace norm. -/
theorem exponentialPrefixCompression_traceNorm_bound (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    Zeta23.Tail.traceNorm (exponentialPrefixCompression_posSemidef n a b).isHermitian ≤
      exponentialPrefixError n * (b - a) := by
  rw [WindowComparison.traceNorm_eq_trace (exponentialPrefixCompression_posSemidef n a b)]
  exact (exponentialPrefixCompression_trace_bounds n hab).2

theorem exponentialPrefixCompression_hs_bound (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
    RHLinalg.frobSq (exponentialPrefixCompression n a b) ≤
      (exponentialPrefixError n * (b - a)) ^ 2 :=
  (Zeta23.Tail.frobSq_le_traceNorm_sq
    (exponentialPrefixCompression_posSemidef n a b).isHermitian).trans
      (pow_le_pow_left₀ (Zeta23.Tail.traceNorm_nonneg _)
        (exponentialPrefixCompression_traceNorm_bound n hab) 2)

/-- The actual finite Hermitian compression trace norm tends to zero. -/
theorem exponentialPrefixCompression_traceNorm_tendsto {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n => Zeta23.Tail.traceNorm
      (exponentialPrefixCompression_posSemidef n a b).isHermitian) atTop (𝓝 0) := by
  have he (n : ℕ) :=
    WindowComparison.traceNorm_eq_trace (exponentialPrefixCompression_posSemidef n a b)
  simp_rw [he]
  exact exponentialPrefixCompression_trace_tendsto hab

theorem exponentialPrefixCompression_hs_tendsto {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n => RHLinalg.frobSq (exponentialPrefixCompression n a b)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun n => by
      rw [RHLinalg.frobSq_hermitian_eq_sum_sq_eigenvalues
        (exponentialPrefixCompression_posSemidef n a b).isHermitian]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun n => Zeta23.Tail.frobSq_le_traceNorm_sq
      (exponentialPrefixCompression_posSemidef n a b).isHermitian)
  simpa using (exponentialPrefixCompression_traceNorm_tendsto hab).pow 2

theorem exponentialPrefixCompression_hs_kernel (n : ℕ) (a b : ℝ) :
    RHLinalg.frobSq (exponentialPrefixCompression n a b) =
      ∫ t in exponentialPrefixWindow n a b, ∫ u in exponentialPrefixWindow n a b,
        ‖kernel n t u‖ ^ 2 ∂frequencyMeasure ∂frequencyMeasure := by
  have hQ := (exponentialPrefixCompression_posSemidef n a b).isHermitian
  have he : RHLinalg.frobSq (exponentialPrefixCompression n a b) =
      ∑ i, ∑ j, ‖exponentialPrefixCompression n a b i j‖ ^ 2 := by
    change ((exponentialPrefixCompression n a b).conjTranspose *
      exponentialPrefixCompression n a b).trace.re = _
    rw [hQ.eq, hQ.trace_mul_self_eq_sum_norm_sq, Complex.ofReal_re]
  have h := ContinuousProjectionDPP.windowCompression_hilbertSchmidt_eq_kernel_integral
    frequencyMeasure (angularFeatures n) (fun i => modeFeature_memLp i.val)
      (exponentialPrefixWindow n a b)
  rw [angularFeatures_kernel] at h
  exact he.trans h

theorem exponentialPrefixKernel_hs_tendsto {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n => ∫ t in exponentialPrefixWindow n a b,
      ∫ u in exponentialPrefixWindow n a b, ‖kernel n t u‖ ^ 2
        ∂frequencyMeasure ∂frequencyMeasure) atTop (𝓝 0) := by
  simp_rw [← exponentialPrefixCompression_hs_kernel]
  exact exponentialPrefixCompression_hs_tendsto hab

/-- Determinant continuity follows from the actual positive compression trace. -/
theorem exponentialPrefixCompression_det_tendsto {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    Tendsto (fun n => (1 + z • exponentialPrefixCompression n a b).det) atTop (𝓝 1) :=
  WindowComparison.det_tendsto_one (n := fun n => n) (fun n => exponentialPrefixCompression n a b)
    (fun n => exponentialPrefixCompression_posSemidef n a b)
    (exponentialPrefixCompression_trace_tendsto hab) z

/-- The actual finite Mellin count PGF has the empty-process limit. -/
theorem exponentialPrefixWindowCount_generating_tendsto {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    Tendsto (fun n => ∫ x, z ^ mellinWindowCount n (exponentialPrefixWindow n a b) x
      ∂mellinLaw n) atTop (𝓝 1) := by
  have he (n : ℕ) :
      (∫ x, z ^ mellinWindowCount n (exponentialPrefixWindow n a b) x ∂mellinLaw n) =
        (1 + (z - 1) • exponentialPrefixCompression n a b).det :=
    ContinuousProjectionDPP.windowCount_generating_det (angularFeatures n)
      (fun i => modeFeature_memLp i.val) (angularFeatures_gram n) measurableSet_Ioc z
  simp_rw [he]
  exact exponentialPrefixCompression_det_tendsto hab (z - 1)

private theorem exponentialPrefixWindowCount_hole_det (n : ℕ) (a b : ℝ) :
    ((mellinLaw n).real {x | mellinWindowCount n (exponentialPrefixWindow n a b) x = 0} : ℂ) =
      (1 + (-1 : ℂ) • exponentialPrefixCompression n a b).det := by
  have h := ContinuousProjectionDPP.windowCount_generating_det (angularFeatures n)
    (fun i => modeFeature_memLp i.val) (angularFeatures_gram n)
    (I := exponentialPrefixWindow n a b) measurableSet_Ioc (0 : ℂ)
  have hE : MeasurableSet {x | mellinWindowCount n (exponentialPrefixWindow n a b) x = 0} :=
    (measurableSet_singleton (0 : ℕ)).preimage
      (mellinWindowCount_measurable n measurableSet_Ioc)
  have he : (fun x => (0 : ℂ) ^ mellinWindowCount n (exponentialPrefixWindow n a b) x) =
      {x | mellinWindowCount n (exponentialPrefixWindow n a b) x = 0}.indicator
        (fun _ => (1 : ℂ)) := by
    funext x
    by_cases hx : mellinWindowCount n (exponentialPrefixWindow n a b) x = 0 <;> simp [hx]
  change (∫ x, (0 : ℂ) ^ mellinWindowCount n (exponentialPrefixWindow n a b) x ∂mellinLaw n) =
    (1 + (0 - 1 : ℂ) • exponentialPrefixCompression n a b).det at h
  rw [he, integral_indicator hE, setIntegral_const] at h
  simpa only [Complex.real_smul, mul_one, zero_sub] using h

/-- Actual holes have probability tending to one, after the trace-norm/determinant proof. -/
theorem exponentialPrefixWindowCount_hole_tendsto {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n => (mellinLaw n).real
      {x | mellinWindowCount n (exponentialPrefixWindow n a b) x = 0}) atTop (𝓝 1) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (exponentialPrefixCompression_det_tendsto hab (-1))
  have he (n : ℕ) : (1 + (-1 : ℂ) • exponentialPrefixCompression n a b).det.re =
      (mellinLaw n).real {x | mellinWindowCount n (exponentialPrefixWindow n a b) x = 0} := by
    rw [← exponentialPrefixWindowCount_hole_det, Complex.ofReal_re]
  simpa only [Function.comp_def, he, Complex.one_re] using h

end RiemannResearch.RH.Pareto.MellinFrequency
