import RiemannResearch.Analysis.DyadicSineFirstIntensity
import RiemannResearch.RH.SparseParetoCoreLimits
import RiemannResearch.RH.SparseParetoMellinFredholm

/-! # First Fredholm response at microscopic zero spacings

Choose a uniform physical height in the dyadic block and use the ordinary
logarithmic unfolding of every signed occurrence label. Test the resulting
point measure on a bounded Borel window against the diagonal of the sparse
Mellin kernel, including the angular-frequency factor. Its expected value
compares directly to a difference quotient of the full Fredholm series.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse
open RiemannResearch.Analysis.AriasRodgersHeight
open MellinFrequency
open ProbabilityTheory.ContinuousProjectionDPP (windowCount)

/-- Every bounded countable window has identically unit scalar Fredholm
series, including a bounded set of actual ordinates. -/
theorem countable_window_fredholm {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R)
    (hc : B.Countable) (w : ℂ) : localFredholm B w = 1 := by
  have hzero : frequencyMeasure B = 0 := by
    simp [frequencyMeasure, Measure.smul_apply, hc.measure_zero volume]
  have hp (N : ℕ) : prefixPolynomial B w N = 1 := by
    rw [← det_eq_prefixPolynomial]
    have hM : ProbabilityTheory.ContinuousProjectionDPP.windowCompression
        frequencyMeasure (features N) B = 0 := by
      ext i j
      change (∫ x in B, _ ∂frequencyMeasure) = 0
      rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]
    simp [hM]
  exact tendsto_nhds_unique (prefixPolynomial_tendsto hB w)
    (show Tendsto (prefixPolynomial B w) atTop (𝓝 1) by
      simpa only [show prefixPolynomial B w = (fun _ => 1) from funext hp] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)))

/-- Kernel-weighted linear statistic on the ordinary microscopic unfolding. -/
def diagonalTest (B : Set ℝ) : ℝ → ℝ :=
  B.indicator (fun x => (1 / (2 * Real.pi)) * (sparseKernel x x).re)

def zeroMean (B : Set ℝ) (T : ℝ) : ℝ :=
  ∫ t, physicalTest (k := 0) (fun v => diagonalTest B (v 0)) T t ∂heightMeasure T

theorem zeroMean_tendsto_mass {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R) (hm : MeasurableSet B) :
    Tendsto (zeroMean B) atTop (𝓝 (∑' k, mass B k)) := by
  have hc : Continuous (fun x => (1 / (2 * Real.pi)) * (sparseKernel x x).re) := by
    simp only [ArithmeticCore.global_kernel_factor]
    have hk := ArithmeticCore.coreKernel_continuous_uniform.1.comp (continuous_id.prodMk continuous_id)
    exact continuous_const.mul (Complex.continuous_re.comp
      ((ArithmeticCore.continuous_envelope.mul hk).mul ArithmeticCore.continuous_envelope.star))
  have hi : Integrable (diagonalTest B) := (integrable_indicator_iff hm).mpr
    ((hc.continuousOn.integrableOn_compact (isCompact_Icc : IsCompact (box R))).mono_set hB)
  have hs : HasCompactSupport (diagonalTest B) := by
    apply (isCompact_Icc : IsCompact (box R)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_Icc : IsClosed (box R))
    intro x hx
    apply hB
    by_contra h
    exact hx (Set.indicator_of_notMem h _)
  have he : (∫ x, diagonalTest B x) = ∑' k, mass B k := by
    rw [← diagonal_integral_eq_mass hB, diagonalTest, integral_indicator hm, integral_const_mul,
      frequencyMeasure, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * Real.pi)), smul_eq_mul]
  unfold zeroMean
  rw [← he]
  exact first_factorial_integrable_tendsto (diagonalTest B) hi hs

/-- The positive quadratic remainder bounds the error in the Fredholm
first difference without a continuum configuration-law provider. -/
theorem fredholm_response_remainder {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R)
    (hm : MeasurableSet B) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let m := ∑' k, mass B k
    let F := (localFredholm B (-(s : ℂ))).re
    0 ≤ F - 1 + s*m ∧ F - 1 + s*m ≤ (s*m)^2 := by
  have hz : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have h := sparse_count_pgf_ordered_tail_bounds hB hm 0 hz
  have hparam : ((1 - s : ℝ) : ℂ) - 1 = -(s : ℂ) := by push_cast; ring
  have hz0 : (∫ x, ((1 - s : ℝ) : ℂ) ^ windowCount B x ∂finiteLaw 0) = 1 := by
    rw [finite_count_fredholm 0 hm]
    exact Matrix.det_isEmpty
  dsimp only at h ⊢
  rw [hz0, Complex.one_re, hparam, sub_sub_cancel] at h
  simp only [Nat.add_zero] at h
  let m := ∑' k, mass B k
  let F := (localFredholm B (-(s : ℂ))).re
  change s*F*m ≤ 1-F ∧ 1-F ≤ s*m at h
  have hm0 : 0 ≤ m := tsum_nonneg fun k => mass_nonneg B k
  have hmul : (1-F)*(s*m) ≤ (s*m)*(s*m) :=
    mul_le_mul_of_nonneg_right h.2 (mul_nonneg hs.1 hm0)
  change 0 ≤ F - 1 + s*m ∧ F - 1 + s*m ≤ (s*m)^2
  constructor
  · linarith only [h.2]
  · calc
      F - 1 + s*m ≤ (1-F)*(s*m) := by nlinarith only [h.1]
      _ ≤ (s*m)^2 := by simpa only [pow_two] using hmul

/-- A native zero statistic and a full Fredholm observable on the same fixed
window have a difference tending to zero for every positive vanishing thinning. -/
theorem microscopic_zero_fredholm_response {B : Set ℝ} {R : ℕ} (hB : B ⊆ box R)
    (hm : MeasurableSet B) {s : ℝ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hpos : ∀ᶠ T in atTop, s T ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun T => zeroMean B T - (1 - (localFredholm B (-(s T : ℂ))).re) / s T)
      atTop (𝓝 0) := by
  let m := ∑' k, mass B k
  let F (T : ℝ) := (localFredholm B (-(s T : ℂ))).re
  have hbounds : ∀ᶠ T in atTop,
      m - s T*m^2 ≤ (1 - F T) / s T ∧ (1 - F T) / s T ≤ m := by
    filter_upwards [hpos] with T ht
    have hb := fredholm_response_remainder hB hm (s := s T) ⟨ht.1.le, ht.2⟩
    change 0 ≤ F T - 1 + s T*m ∧ F T - 1 + s T*m ≤ (s T*m)^2 at hb
    exact ⟨(le_div_iff₀ ht.1).mpr (by nlinarith only [hb.2]),
      (div_le_iff₀ ht.1).mpr (by linarith only [hb.1])⟩
  have hlo : Tendsto (fun T => m - s T*m^2) atTop (𝓝 m) := by
    simpa only [zero_mul, sub_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => m) atTop (𝓝 m)).sub (hs.mul_const (m^2))
  have hrate : Tendsto (fun T => (1 - F T) / s T) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  simpa only [m, sub_self] using (zeroMean_tendsto_mass hB hm).sub hrate

end RiemannResearch.RH.Pareto.SparseMellin.ZeroResponse
