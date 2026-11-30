import RiemannResearch.Analysis.SineGaussianMoment
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Positive probes on a whole interval of the sine process

The overlap length between an interval of length L and its translate is
max (L - |x|) 0. This yields the deterministic Campbell integral from the
two-point sine density. The probabilistic consumer takes the Campbell
expectation as an explicit hypothesis on the process. No independence is used.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace RiemannResearch.Analysis.GaussianGapTests

/-- Ordered distinct-pair integral over an interval of length L for a gap test. -/
def sineWindowPairMass (L : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, max (L - |x|) 0 * f x * (1 - Real.sinc (Real.pi * x) ^ 2)

private theorem window_sine_nonneg (x : ℝ) :
    0 ≤ 1 - Real.sinc (Real.pi * x) ^ 2 := by
  have h := (sq_le_sq₀ (abs_nonneg (Real.sinc (Real.pi*x))) zero_le_one).2
    (Real.abs_sinc_le_one _)
  rw [sq_abs, one_pow] at h
  linarith

/-- Cubic bandwidth estimates reduce to a single second-moment integral. -/
theorem sineWindowPairMass_le_secondMoment {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hi : Integrable (fun x : ℝ => x^2 * f x)) :
    sineWindowPairMass L f ≤
      (L * (Real.pi^2 / 3)) * ∫ x : ℝ, x^2 * f x := by
  rw [sineWindowPairMass, ← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ (fun x => mul_nonneg (mul_nonneg (le_max_right _ _) (hf x))
      (window_sine_nonneg x))
  · exact hi.const_mul _
  · apply ae_of_all _; intro x
    have hov : max (L - |x|) 0 ≤ L := max_le (sub_le_self _ (abs_nonneg x)) hL
    calc
      _ ≤ (L * f x) * ((Real.pi*x)^2/3) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hov (hf x))
          (one_sub_sinc_sq_le _) (window_sine_nonneg x) (mul_nonneg hL (hf x))
      _ = _ := by ring

/-- Applies in particular to the parabolic Fourier probe once its second
moment, 3 / (π² B³), has been supplied. -/
theorem sineWindowPairMass_le_cubic {L B : ℝ} (hL : 0 ≤ L) (hB : 0 < B)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hi : Integrable (fun x : ℝ => x^2 * f x))
    (hm : (∫ x : ℝ, x^2 * f x) ≤ 3 / (Real.pi^2 * B^3)) :
    sineWindowPairMass L f ≤ L / B^3 := by
  calc
    _ ≤ (L * (Real.pi^2/3)) * (∫ x : ℝ, x^2 * f x) :=
      sineWindowPairMass_le_secondMoment hL hf hi
    _ ≤ (L * (Real.pi^2/3)) * (3 / (Real.pi^2 * B^3)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero, hB.ne'] <;> ring

/-- The cumulative Gaussian sine benchmark has an unconditional absolute
bound on every interval, at every positive precision. -/
theorem sineWindowGaussian_le {L a : ℝ} (hL : 0 ≤ L) (ha : 0 < a) :
    sineWindowPairMass L (fun x => Real.exp (-a*x^2)) ≤
      L * (Real.pi^2 * Real.sqrt Real.pi / 6) / a ^ (3/2 : ℝ) := by
  have hi : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < (2 : ℕ))
  apply (sineWindowPairMass_le_secondMoment hL (fun x => Real.exp_nonneg _) hi).trans_eq
  rw [integral_gaussian_second_moment ha]
  field_simp [(Real.rpow_pos_of_pos ha (3 / 2 : ℝ)).ne'] <;> ring

/-- Positive L is arbitrary, in particular L = 2^j. Choosing
a = (L (j+1)^2)^(2/3) gives an absolute summable bound. -/
theorem sineWindowGaussian_schedule {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    sineWindowPairMass L (fun x => Real.exp (-((L*r^2)^(2/3 : ℝ))*x^2)) ≤
      (Real.pi^2 * Real.sqrt Real.pi / 6) * (r^2)⁻¹ := by
  have hb : 0 < (L*r^2)^(2/3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  apply (sineWindowGaussian_le hL.le hb).trans_eq
  rw [← Real.rpow_mul (by positivity : 0 ≤ L*r^2)]
  norm_num only [show (2/3 : ℝ) * (3/2) = 1 by norm_num, Real.rpow_one]
  field_simp [hL.ne', hr.ne'] <;> ring

/-- Summable bounds on mean nonnegative totals imply almost-sure convergence
of the cumulative totals themselves along the chosen growing windows. -/
theorem ae_sineProbeTotal_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hi : ∀ n, Integrable (Z n) μ) (hn : ∀ n ω, 0 ≤ Z n ω)
    (hm : ∀ n, (∫ ω, Z n ω ∂μ) ≤ b n) (hb : Summable b) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
  have he : Summable (fun n => ∫ ω, Z n ω ∂μ) :=
    hb.of_nonneg_of_le (fun n => integral_nonneg (hn n)) hm
  have hmeas (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (Z n ω)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aemeasurable
  have fint : (∫⁻ ω, ∑' n, ENNReal.ofReal (Z n ω) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    have eqn (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (Z n ω) ∂μ) =
        ENNReal.ofReal (∫ ω, Z n ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))).symm
    simp_rw [eqn]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) he]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) fint] with ω hω
  have hsum := ENNReal.summable_toReal hω.ne
  have hsame : (fun n => (ENNReal.ofReal (Z n ω)).toReal) = (fun n => Z n ω) :=
    funext fun n => ENNReal.toReal_ofReal (hn n ω)
  exact hsame ▸ hsum.tendsto_atTop_zero

/-- A sine two-point Campbell expectation on intervals of any growing lengths
passes the absolute vanishing test at the calibrated Gaussian schedule. -/
theorem ae_sineWindowGaussian_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ} {L : ℕ → ℝ}
    (hL : ∀ j, 0 < L j) (hi : ∀ j, Integrable (Z j) μ) (hn : ∀ j ω, 0 ≤ Z j ω)
    (hpair : ∀ j, (∫ ω, Z j ω ∂μ) =
      sineWindowPairMass (L j) (fun x =>
        Real.exp (-((L j*((j:ℝ)+1)^2)^(2/3 : ℝ))*x^2))) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => Z j ω) atTop (𝓝 0) := by
  apply ae_sineProbeTotal_tendsto_zero hi hn
    (b := fun j => (Real.pi^2 * Real.sqrt Real.pi / 6) * (((j:ℝ)+1)^2)⁻¹)
  · intro j
    rw [hpair j]
    exact sineWindowGaussian_schedule (hL j) (by positivity)
  · have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
    simpa only [Nat.cast_add, Nat.cast_one] using
      h.mul_left (Real.pi^2 * Real.sqrt Real.pi / 6)

end RiemannResearch.Analysis.GaussianGapTests
