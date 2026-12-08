import RiemannResearch.RH.MellinLogFredholmSeries
import RiemannResearch.RH.MellinWindowCount
import RiemannResearch.Probability.ContinuousProjectionFredholm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Actual finite Mellin count laws under logarithmic unfolding

The law remains the existing `mellinLaw n`. The unfolded interval (a,b]
corresponds to the physical-frequency interval
(c+2πa/H_n,c+2πb/H_n]. The normalized actual mode features give exactly the
dx kernel already used in `MellinLogFredholmSeries`; their restricted Gram
matrix is identified with the original dt/(2π) compression by an explicit
affine integral change of variables.

The finite Fredholm, count-PGF, and hole identities are unconditional. Their
limits are conditional on pointwise convergence of these actual unfolded
kernels. No nonempty limiting kernel or infinite point-process existence is
asserted.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate Topology

namespace RiemannResearch.RH.Pareto.MellinFrequency
open ProbabilityTheory

def logUnfoldedFeatures (n : ℕ) (c : ℝ) (i : Fin n) (x : ℝ) : ℂ :=
  (((Real.sqrt (logHeight n))⁻¹ : ℝ) : ℂ) *
    modeFeature i.val (c + 2 * Real.pi * x / logHeight n)

def logUnfoldedWindow (n : ℕ) (c a b : ℝ) : Set ℝ :=
  Set.Ioc (c + 2 * Real.pi * a / logHeight n)
    (c + 2 * Real.pi * b / logHeight n)

private theorem logUnfolded_scale_square (n : ℕ) :
    ((((Real.sqrt (logHeight n))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (logHeight n))⁻¹ : ℝ) : ℂ)) = (((logHeight n)⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  congr 1
  rw [← pow_two, inv_pow, Real.sq_sqrt (logHeight_pos n).le]

theorem logUnfoldedFeatures_kernel (n : ℕ) (c : ℝ) :
    ContinuousProjectionDPP.kernel (logUnfoldedFeatures n c) =
      logUnfoldedKernel n c := by
  funext x y
  simp only [ContinuousProjectionDPP.kernel, logUnfoldedFeatures, logUnfoldedKernel,
    kernel_eq_mode_sum, Finset.mul_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ((((Real.sqrt (logHeight n))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (logHeight n))⁻¹ : ℝ) : ℂ)) *
        (modeFeature i.val (c + 2 * Real.pi * x / logHeight n) *
          conj (modeFeature i.val (c + 2 * Real.pi * y / logHeight n))) := by ring
    _ = _ := by rw [logUnfolded_scale_square]

theorem logUnfoldedFeatures_continuous (n : ℕ) (c : ℝ) (i : Fin n) :
    Continuous (logUnfoldedFeatures n c i) := by
  have ha : Continuous (fun x : ℝ => c + 2 * Real.pi * x / logHeight n) :=
    continuous_const.add ((continuous_const.mul continuous_id).div_const _)
  have hm : Continuous (fun x : ℝ =>
      modeFeature i.val (c + 2 * Real.pi * x / logHeight n)) := by
    simpa only [Function.comp_def] using (modeFeature_continuous i.val).comp ha
  have hs : Continuous (fun _x : ℝ => (((Real.sqrt (logHeight n))⁻¹ : ℝ) : ℂ)) :=
    continuous_const
  change Continuous (fun x : ℝ => (((Real.sqrt (logHeight n))⁻¹ : ℝ) : ℂ) *
    modeFeature i.val (c + 2 * Real.pi * x / logHeight n))
  exact hs.mul hm

theorem logUnfoldedFeatures_cross_integrable (n : ℕ) (c a b : ℝ) (i j : Fin n) :
    Integrable (fun x => conj (logUnfoldedFeatures n c i x) *
      logUnfoldedFeatures n c j x) (volume.restrict (Set.Ioc a b)) := by
  have hc : Continuous (fun x => conj (logUnfoldedFeatures n c i x) *
      logUnfoldedFeatures n c j x) :=
    (Complex.continuous_conj.comp (logUnfoldedFeatures_continuous n c i)).mul
      (logUnfoldedFeatures_continuous n c j)
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem logUnfoldedWindow_order (n : ℕ) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    c + 2 * Real.pi * a / logHeight n ≤ c + 2 * Real.pi * b / logHeight n := by
  simpa only [add_comm] using add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hab (show (0 : ℝ) ≤ 2 * Real.pi by positivity))
      (logHeight_pos n).le) c

/-- The affine change of variables used for the actual reference measure. -/
theorem logUnfolded_setIntegral (n : ℕ) (c : ℝ) {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℂ) :
    (∫ x in Set.Ioc a b, f (c + 2 * Real.pi * x / logHeight n)) =
      (logHeight n / (2 * Real.pi)) • ∫ t in logUnfoldedWindow n c a b, f t := by
  have hs : 2 * Real.pi / logHeight n ≠ 0 :=
    ne_of_gt (div_pos (by positivity) (logHeight_pos n))
  have h := intervalIntegral.integral_comp_add_mul (a := a) (b := b)
    f hs c
  have he (x : ℝ) : c + (2 * Real.pi / logHeight n) * x =
      c + 2 * Real.pi * x / logHeight n := by ring
  simp_rw [he] at h
  rw [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (logUnfoldedWindow_order n c hab)] at h
  simpa only [inv_div, logUnfoldedWindow] using h

/-- Restricted unfolded modes give exactly the original Mellin compression. -/
theorem logUnfoldedFeatures_crossGram (n : ℕ) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ContinuousProjectionDPP.featureCrossGram (volume.restrict (Set.Ioc a b))
        (logUnfoldedFeatures n c) =
      mellinWindowCompression n (logUnfoldedWindow n c a b) := by
  ext i j
  let f : ℝ → ℂ := fun t => conj (modeFeature i.val t) * modeFeature j.val t
  have he (x : ℝ) : conj (logUnfoldedFeatures n c i x) *
      logUnfoldedFeatures n c j x = (((logHeight n)⁻¹ : ℝ) : ℂ) *
        f (c + 2 * Real.pi * x / logHeight n) := by
    simp only [logUnfoldedFeatures, map_mul, Complex.conj_ofReal, f]
    calc
      _ = ((((Real.sqrt (logHeight n))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (logHeight n))⁻¹ : ℝ) : ℂ)) *
          (conj (modeFeature i.val (c + 2 * Real.pi * x / logHeight n)) *
            modeFeature j.val (c + 2 * Real.pi * x / logHeight n)) := by ring
      _ = _ := by rw [logUnfolded_scale_square]
  change (∫ x in Set.Ioc a b, conj (logUnfoldedFeatures n c i x) *
    logUnfoldedFeatures n c j x) =
      ∫ t in logUnfoldedWindow n c a b, f t ∂frequencyMeasure
  simp_rw [he]
  rw [integral_const_mul, logUnfolded_setIntegral n c hab f,
    frequencyMeasure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have hscalar : (logHeight n)⁻¹ * (logHeight n / (2 * Real.pi)) =
      1 / (2 * Real.pi) := by
    calc
      _ = ((logHeight n)⁻¹ * logHeight n) / (2 * Real.pi) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (logHeight_pos n).ne']
  rw [hscalar]

private theorem fredholmCube_restrict_volume (a b : ℝ) (k : ℕ) :
    (volume : Measure (Fin k → ℝ)).restrict (fredholmCube a b k) =
      Measure.pi (fun _ : Fin k => volume.restrict (Set.Ioc a b)) := by
  change (Measure.pi (fun _ : Fin k => (volume : Measure ℝ))).restrict
    (Set.univ.pi fun _ : Fin k => Set.Ioc a b) = _
  exact Measure.restrict_pi_pi _ _

theorem logUnfoldedKernel_series_eq_finite (n : ℕ) (c a b : ℝ) (z : ℂ) :
    kernelFredholmSeries (logUnfoldedKernel n c) a b z =
      ContinuousProjectionDPP.finiteKernelFredholmSeries
        (volume.restrict (Set.Ioc a b)) (logUnfoldedFeatures n c) z := by
  unfold kernelFredholmSeries ContinuousProjectionDPP.finiteKernelFredholmSeries
  simp only [logUnfoldedFeatures_kernel]
  apply tsum_congr
  intro k
  unfold kernelFredholmCoefficient
  rw [fredholmCube_restrict_volume]

/-- Actual finite determinant representation, proved before any probability limit. -/
theorem logUnfoldedKernel_series_eq_compression (n : ℕ) (c : ℝ) {a b : ℝ}
    (hab : a ≤ b) (z : ℂ) :
    kernelFredholmSeries (logUnfoldedKernel n c) a b z =
      (1 + z • mellinWindowCompression n (logUnfoldedWindow n c a b)).det := by
  rw [logUnfoldedKernel_series_eq_finite,
    ContinuousProjectionDPP.finiteKernelFredholmSeries_eq_det
      (logUnfoldedFeatures n c) (logUnfoldedFeatures_cross_integrable n c a b),
    logUnfoldedFeatures_crossGram n c hab]

/-- Exact count-PGF identity under the existing arithmetic frequency law. -/
theorem mellinLogWindowCount_generating (n : ℕ) (c : ℝ) {a b : ℝ}
    (hab : a ≤ b) (z : ℂ) :
    (∫ x, z ^ mellinWindowCount n (logUnfoldedWindow n c a b) x ∂mellinLaw n) =
      kernelFredholmSeries (logUnfoldedKernel n c) a b (z - 1) := by
  rw [logUnfoldedKernel_series_eq_compression n c hab]
  exact ContinuousProjectionDPP.windowCount_generating_det (angularFeatures n)
    (fun i => modeFeature_memLp i.val) (angularFeatures_gram n) measurableSet_Ioc z

/-- Exact hole probability, expressed through the proved finite Fredholm series. -/
theorem mellinLogWindowCount_hole (n : ℕ) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ((mellinLaw n).real {x | mellinWindowCount n (logUnfoldedWindow n c a b) x = 0} : ℂ) =
      kernelFredholmSeries (logUnfoldedKernel n c) a b (-1) := by
  have hpgf := mellinLogWindowCount_generating n c hab (0 : ℂ)
  have hE : MeasurableSet {x | mellinWindowCount n (logUnfoldedWindow n c a b) x = 0} :=
    (measurableSet_singleton (0 : ℕ)).preimage
      (mellinWindowCount_measurable n measurableSet_Ioc)
  have he : (fun x => (0 : ℂ) ^ mellinWindowCount n (logUnfoldedWindow n c a b) x) =
      {x | mellinWindowCount n (logUnfoldedWindow n c a b) x = 0}.indicator
        (fun _ => (1 : ℂ)) := by
    funext x
    by_cases hx : mellinWindowCount n (logUnfoldedWindow n c a b) x = 0 <;> simp [hx]
  rw [he, integral_indicator hE, setIntegral_const] at hpgf
  simpa only [Complex.real_smul, mul_one, zero_sub] using hpgf

/-- Conditional count-PGF convergence for actual moving Mellin windows. -/
theorem mellinLogWindowCount_generating_tendsto (c : ℕ → ℝ) (K : ℝ → ℝ → ℂ)
    (hpoint : ∀ x y, Tendsto (fun n => logUnfoldedKernel n (c n) x y)
      atTop (𝓝 (K x y))) {a b : ℝ} (hab : a ≤ b) (z : ℂ) :
    Tendsto (fun n => ∫ x, z ^ mellinWindowCount n
      (logUnfoldedWindow n (c n) a b) x ∂mellinLaw n)
      atTop (𝓝 (kernelFredholmSeries K a b (z - 1))) := by
  simp_rw [mellinLogWindowCount_generating _ _ hab]
  exact logUnfoldedKernel_fredholmSeries_tendsto c K hpoint hab (z - 1)

/-- Conditional convergence of the actual hole probabilities, with no infinite-law premise. -/
theorem mellinLogWindowCount_hole_tendsto (c : ℕ → ℝ) (K : ℝ → ℝ → ℂ)
    (hpoint : ∀ x y, Tendsto (fun n => logUnfoldedKernel n (c n) x y)
      atTop (𝓝 (K x y))) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n => (mellinLaw n).real
      {x | mellinWindowCount n (logUnfoldedWindow n (c n) a b) x = 0})
      atTop (𝓝 (kernelFredholmSeries K a b (-1)).re) := by
  have h : Tendsto (fun n =>
      (kernelFredholmSeries (logUnfoldedKernel n (c n)) a b (-1)).re)
      atTop (𝓝 (kernelFredholmSeries K a b (-1)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (logUnfoldedKernel_fredholmSeries_tendsto c K hpoint hab (-1))
  have he (n : ℕ) : (kernelFredholmSeries (logUnfoldedKernel n (c n)) a b (-1)).re =
      (mellinLaw n).real {x | mellinWindowCount n (logUnfoldedWindow n (c n) a b) x = 0} := by
    rw [← mellinLogWindowCount_hole n (c n) hab, Complex.ofReal_re]
  simpa only [he] using h

end RiemannResearch.RH.Pareto.MellinFrequency
