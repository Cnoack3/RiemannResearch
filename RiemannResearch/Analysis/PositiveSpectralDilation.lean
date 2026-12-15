import RiemannResearch.Analysis.ReverseTriangleDilation
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.TentFourierInversion
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.UnfoldedPairComparison
import RiemannResearch.Analysis.UnfoldedZetaCovariance
import RiemannResearch.Analysis.UnfoldedSpectralDilation
import RiemannResearch.Analysis.DyadicGUE2Dilation
import RiemannResearch.Analysis.DyadicAnchoredSinePairs
import RiemannResearch.Analysis.DyadicGapTriangleSecants
import Mathlib.Tactic

/-! # A nonnegative spectral upper comparison for all of dyadic GUE₂

For 4 < c < 16 the reverse dilation is equivalent to the original signed
test. Its spectrum is (c - 4 cos²(πrξ)) times the ordinary tent transform.
Thus testing an upper estimate never requires reversing the comparison
on a negative Fourier lobe.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open DyadicAnchoredSinePairs MarkedFourierTail TentSpectralPairing TentFourierIntegral
open TentFourierInversion
open DyadicGapVarianceDuality (triangleDefect sineTriangle)

def positiveWeight (c r ξ : ℝ) := c * tentTransform r ξ - tentTransform (2*r) ξ

theorem positiveWeight_eq (c r ξ : ℝ) :
    positiveWeight c r ξ =
      (c - 4 * Real.cos (Real.pi*r*ξ)^2) * tentTransform r ξ := by
  by_cases hx : ξ = 0
  · simp [hx,positiveWeight,tentTransform]
    ring
  rw [positiveWeight,tentTransform,tentTransform,if_neg hx,if_neg hx,
    show Real.pi * (2*r) * ξ = 2 * (Real.pi*r*ξ) by ring, Real.sin_two_mul]
  ring

theorem positiveWeight_bounds {c : ℝ} (hc : 4 ≤ c) (r ξ : ℝ) :
    0 ≤ positiveWeight c r ξ ∧ positiveWeight c r ξ ≤ c * tentTransform r ξ := by
  constructor
  · rw [positiveWeight_eq]
    refine mul_nonneg ?_ (tentTransform_nonneg _ _)
    linarith only [hc,Real.sin_sq_add_cos_sq (Real.pi*r*ξ),sq_nonneg (Real.sin (Real.pi*r*ξ))]
  · exact sub_le_self _ (tentTransform_nonneg _ _)

def tentError (T r : ℝ) := ∫ ξ, tentTransform r ξ * (periodogram T ξ - formFactor ξ)

theorem tentError_transfer {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => tentError T r - triangleDefect T r) atTop (𝓝 0) := by
  have h := (covariance_sub_triangle hr).sub_const (r-r^2)
  rw [sub_self] at h
  apply h.congr'
  filter_upwards with T
  rw [tentError,(tent_error T hr).2,triangleDefect]
  ring

def positiveDensity (c T r ξ : ℝ) := positiveWeight c r ξ * (periodogram T ξ - formFactor ξ)

def positiveTest (c T r : ℝ) := ∫ ξ, positiveDensity c T r ξ

theorem positiveTest_eq (c T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (positiveDensity c T r) ∧
      positiveTest c T r = c * tentError T r - tentError T (2*r) := by
  have ha := (tent_error T hr).1.const_mul c
  have hb := (tent_error T (show 0 ≤ 2*r by positivity)).1
  have he : positiveDensity c T r = fun ξ =>
      c * (tentTransform r ξ * (periodogram T ξ - formFactor ξ)) -
      tentTransform (2*r) ξ * (periodogram T ξ - formFactor ξ) := by
    funext ξ
    rw [positiveDensity,positiveWeight,sub_mul,mul_assoc c]
  rw [positiveTest,he]
  refine ⟨ha.sub hb,?_⟩
  rw [integral_sub ha hb,integral_const_mul]
  rfl

theorem positive_transfer (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun T => positiveTest c T r - reverseDefect c T r) atTop (𝓝 0) := by
  have h := ((tentError_transfer hr).const_mul c).sub
    (tentError_transfer (show 0 ≤ 2*r by positivity))
  rw [mul_zero,sub_self] at h
  apply h.congr'
  filter_upwards with T
  rw [(positiveTest_eq c T hr).2,reverseDefect]
  ring

def PositiveUpper (c : ℝ) : Prop :=
  ∀ r : ℚ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, positiveTest c T r ≤ ε

theorem dyadicGUE2_iff_positiveUpper {c : ℝ} (h4 : 4 < c) (h16 : c < 16) :
    DyadicGUE2 ↔ PositiveUpper c := by
  rw [dyadicGUE2_iff_reverseUpper h4 h16]
  constructor
  · intro h r hr ε he
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    filter_upwards [h r hr _ (half_pos he),
      (positive_transfer c hp.le).eventually_lt_const (half_pos he)] with T ht hu
    change positiveTest c T r - reverseDefect c T r < ε/2 at hu
    linarith
  · intro h r hr ε he
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    filter_upwards [h r hr _ (half_pos he),
      (positive_transfer c hp.le).eventually_const_lt (show -(ε/2) < 0 by linarith)]
      with T ht hu
    change -(ε/2) < positiveTest c T r - reverseDefect c T r at hu
    linarith

end RiemannResearch.Analysis.ExactDyadicUnfolding
