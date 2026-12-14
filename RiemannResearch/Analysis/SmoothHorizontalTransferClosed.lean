import RiemannResearch.Analysis.SmoothHorizontalTransfer
import RiemannResearch.Analysis.ActualSelbergOne
import RiemannResearch.Analysis.ActualZeroOrdinate
import RiemannResearch.Analysis.ZeroOrdinateEquidistribution

/-! # Closing the smooth horizontal and Compact Orbit transfers

The conditional smooth transfer is proved in SmoothHorizontalTransfer.
The provider uniformSelbergDensity_one was added at commit
ddf9381e4ed93cc0d3f51ad75d46e148707e0743. These specializations discharge
the density premise with that proved declaration. All zero occurrences,
the real height test, and the inclusive extended frequency band are retained.

Source for the contour argument: RH/SignedHorizontalTransferSlopeTwo.md,
equations (3)--(5), originally at commit
1c23e47b92f7cf41245f3d6b4ee461c8573a8644.
-/
noncomputable section
open Filter Complex
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.ActualZeroOrdinate
open ZeroOrdinate

/-- Full smooth horizontal transfer with no domain-specific analytic input.
The only premise describes the chosen real C² height test. -/
theorem smooth_dyadic_transfer_closed
    {ψ d e : ℝ → ℝ} (h : DyadicTest ψ d e) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ u : ℝ,
      |u| ≤ 2*Real.log T + 2*Real.log (Real.log T) →
      ‖sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*phase u ρ.im) -
       sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*Complex.exp ((u:ℂ)*(ρ-1/2)))‖ / T ≤
        K*u^2/Real.log T :=
  smooth_dyadic_transfer zero_lt_one uniformSelbergDensity_one h

/-- Compact Orbit comparison with the same closed provider.
The constant and threshold are uniform over finite supports, coefficients,
frequencies and translates satisfying the displayed frequency condition. -/
theorem smooth_orbit_transfer_closed
    {ψ d e : ℝ → ℝ} (h : DyadicTest ψ d e)
    {ι : Type*} :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ T : ℝ in atTop, ∀ (S : Finset ι) (b : ι → ℂ) (u : ι → ℝ),
      (∀ i ∈ S, |u i| ≤ 2*Real.log T + 2*Real.log (Real.log T)) →
      ‖∑ i ∈ S, b i * (sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*phase (u i) ρ.im) -
        sum (2*T) (fun ρ => (ψ (ρ.im/T) : ℂ)*Complex.exp ((u i:ℂ)*(ρ-1/2))))‖ / T ≤
      K / Real.log T * ∑ i ∈ S, ‖b i‖ * (u i)^2 :=
  smooth_orbit_transfer zero_lt_one uniformSelbergDensity_one h

/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.smooth_dyadic_transfer_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smooth_dyadic_transfer_closed
/--
info: 'RiemannResearch.Analysis.ActualZeroOrdinate.smooth_orbit_transfer_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smooth_orbit_transfer_closed

end RiemannResearch.Analysis.ActualZeroOrdinate
