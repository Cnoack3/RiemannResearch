import RiemannResearch.Analysis.ExactDyadicUnfolding
import RiemannResearch.Analysis.CenteredPairCovariance
import RiemannResearch.Analysis.TentSpectralPairing
import RiemannResearch.Analysis.TentSineSpectrum
import RiemannResearch.Analysis.TentFourierIntegral
import RiemannResearch.Analysis.MarkedFourierTail
import RiemannResearch.Analysis.DyadicPrimeGapZeroMode
import Mathlib.Tactic

/-! # The centered pair covariance of actual Riemann–Siegel ordinates

Every occurrence in the dyadic block has its own index. The continuous
background is Lebesgue measure between the unfolded endpoints.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RiemannResearch.Analysis.ExactDyadicUnfolding
open TentSpectralPairing TentFourierIntegral MarkedFourierTail DyadicPrimeGapZeroMode

def observed (T : ℝ) := atoms (ranks T) (position T)
def reference (T : ℝ) := background (U T) (U (2*T))

instance (T : ℝ) : IsFiniteMeasure (observed T) := by unfold observed; infer_instance
instance (T : ℝ) : IsFiniteMeasure (reference T) := by unfold reference; infer_instance

def Z (T ξ : ℝ) := amplitude (observed T) ξ - amplitude (reference T) ξ

theorem Z_eq (T ξ : ℝ) :
    Z T ξ = (∑ i ∈ ranks T, wave ξ (-(position T i))) -
      ∫ x in Ioc (U T) (U (2*T)), wave ξ (-x) := by
  rw [Z,amplitude,observed,atoms_integral]
  rfl

def covariance (T : ℝ) (f : ℝ → ℝ) := centered (observed T) (reference T) f / countD T
def factorial (T : ℝ) (f : ℝ → ℝ) := pairs (ranks T) (position T) f / countD T

theorem covariance_exact {T : ℝ} (h : U T ≤ U (2*T))
    {f : ℝ → ℝ} (hc : Continuous f) (hf : Integrable f) (he : ∀ x, f (-x) = f x) :
    covariance T f =
      (countD T * f 0 + pairs (ranks T) (position T) f -
        2 * (∑ i ∈ ranks T, row (U T) (U (2*T)) f (position T i)) +
        ∫ u, tent (lengthU T) u * f u) / countD T :=
  congrArg (fun z => z / countD T) (centered_exact (ranks T) (position T) h hc hf he)

theorem spectral_identity (T : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ ξ, tentTransform r ξ * (‖Z T ξ‖^2 / countD T)) = covariance T (tent r) := by
  simp_rw [← mul_div_assoc]
  rw [integral_div, covariance,← (centered_spectral (observed T) (reference T) hr).2]
  rfl

end RiemannResearch.Analysis.ExactDyadicUnfolding
