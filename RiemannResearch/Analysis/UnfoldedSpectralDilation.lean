import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.UnfoldedPairComparison
import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.DyadicGUE2Dilation
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicGapVarianceDuality
import RiemannResearch.Analysis.DyadicFujiiTriangle
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import Mathlib.Tactic

/-! # Full dyadic GUE₂ as an upper test on the actual centered spectrum

The Fourier weight changes sign. The limit transfer keeps the diagonal
until it cancels against the diagonal of the comparison covariance.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing TentFourierIntegral MarkedFourierTail
open DyadicGapVarianceDuality (triangle triangleDefect dilationDefect sineTriangle
  sineTriangle_bounds sineTriangle_le_quartic triangle_double_lower dyadicGUE2_iff_dilationUpper)
open DyadicAnchoredSinePairs

def periodogram (T ξ : ℝ) := ‖Z T ξ‖^2 / countD T

def weight (r ξ : ℝ) := tentTransform (2*r) ξ - 3/2 * tentTransform r ξ

def signedDensity (T r ξ : ℝ) := weight r ξ * (periodogram T ξ - formFactor ξ)

def spectralDilation (T r : ℝ) := ∫ ξ, signedDensity T r ξ

def SpectralUpper : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, spectralDilation T r ≤ ε

theorem periodogram_nonneg (T ξ : ℝ) : 0 ≤ periodogram T ξ :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem periodogram_integrable (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ξ => tentTransform r ξ * periodogram T ξ) := by
  simp only [periodogram,← mul_div_assoc]
  exact (centered_spectral (observed T) (reference T) hr).1.div_const (countD T)

theorem tent_error (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ξ => tentTransform r ξ * (periodogram T ξ - formFactor ξ)) ∧
    (∫ ξ, tentTransform r ξ * (periodogram T ξ - formFactor ξ)) =
      covariance T (tent r) - (r + sineTriangle r - r^2) := by
  simp only [mul_sub]
  refine ⟨(periodogram_integrable T hr).sub (model_integrable r),?_⟩
  rw [integral_sub (periodogram_integrable T hr) (model_integrable r),
    model_integral hr]
  exact congrArg (fun z => z - (r + sineTriangle r - r^2)) (spectral_identity T hr)

theorem spectral_dilation_exact (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (signedDensity T r) ∧ spectralDilation T r =
      (covariance T (tent (2*r)) - (2*r + sineTriangle (2*r) - (2*r)^2)) -
        3/2 * (covariance T (tent r) - (r + sineTriangle r - r^2)) := by
  obtain ⟨ha,ha'⟩ := tent_error T (show 0 ≤ 2*r by positivity)
  obtain ⟨hb,hb'⟩ := tent_error T hr
  have he : signedDensity T r = fun ξ =>
      tentTransform (2*r) ξ * (periodogram T ξ - formFactor ξ) -
        3/2 * (tentTransform r ξ * (periodogram T ξ - formFactor ξ)) := by
    funext ξ
    rw [signedDensity,weight,sub_mul,mul_assoc (3/2:ℝ)]
  rw [spectralDilation,he]
  refine ⟨ha.sub (hb.const_mul _),?_⟩
  rw [integral_sub ha (hb.const_mul _),integral_const_mul,ha',hb']

theorem spectral_transfer {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => spectralDilation T r - dilationDefect T r) atTop (𝓝 0) := by
  have h (v : ℝ) (hv : 0 ≤ v) := (covariance_sub_triangle hv).sub
    (tendsto_const_nhds (x:=v-v^2))
  have ht := (h (2*r) (by positivity)).sub ((h r hr).const_mul (3/2))
  simp only [sub_self,mul_zero] at ht
  apply ht.congr'
  filter_upwards with T
  rw [(spectral_dilation_exact T hr).2,dilationDefect,triangleDefect,triangleDefect]
  ring

theorem dyadicGUE2_iff_spectralUpper : DyadicGUE2 ↔ SpectralUpper := by
  rw [dyadicGUE2_iff_dilationUpper]
  constructor
  · intro h r hr ε hε
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    filter_upwards [h r hr (ε/2) (by positivity),
      (spectral_transfer hp.le).eventually_lt_const (half_pos hε)] with T hb ht
    change spectralDilation T r - dilationDefect T r < ε/2 at ht
    linarith
  · intro h r hr ε hε
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    filter_upwards [h r hr (ε/2) (by positivity),
      (spectral_transfer hp.le).eventually_const_lt (show -(ε/2) < 0 by linarith)]
      with T hb ht
    change -(ε/2) < spectralDilation T r - dilationDefect T r at ht
    linarith

theorem sine_le_square {r : ℝ} (hr : 0 ≤ r) : sineTriangle r ≤ r^2 := by
  have h := integral_mono (model_integrable r) (transform_integrable r)
    (fun ξ => mul_le_of_le_one_right (TentFourierInversion.tentTransform_nonneg r ξ)
      (show formFactor ξ ≤ 1 from min_le_right _ _))
  rw [model_integral hr,integral_transform hr] at h
  linarith

theorem triangle_nonneg (T r : ℝ) : 0 ≤ triangle T r :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => le_max_right _ _) (Nat.cast_nonneg _)

/-- At any fixed width the open upper bound is relaxed by at most a
linear plus quadratic term. The lower bound retains quartic repulsion. -/
theorem spectral_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 0 ≤ r → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T : ℝ in atTop,
        -(Real.pi^2*(2*r)^4/18) - ε ≤ spectralDilation T r ∧
        spectralDilation T r ≤ K*(r+r^2) + ε := by
  obtain ⟨C,hC,hb⟩ := triangle_envelope
  refine ⟨4*C+2,by positivity,?_⟩
  intro r hr ε he
  have hp : 0 ≤ 2*r := by positivity
  filter_upwards [hb _ hp,(spectral_transfer hr).eventually_lt_const he,
    (spectral_transfer hr).eventually_const_lt (neg_neg_of_pos he)] with T h h1 h2
  change spectralDilation T r - dilationDefect T r < ε at h1
  change -ε < spectralDilation T r - dilationDefect T r at h2
  unfold dilationDefect triangleDefect at h1 h2
  constructor
  · linarith only [h2,triangle_double_lower T r,triangle_nonneg T r,
      (sineTriangle_bounds hr).1,sineTriangle_le_quartic hp]
  · linarith only [h,h1,triangle_nonneg T r,(sineTriangle_bounds hp).1,
      sine_le_square hr,mul_nonneg hC hr,hr,sq_nonneg r]

end RiemannResearch.Analysis.ExactDyadicUnfolding
