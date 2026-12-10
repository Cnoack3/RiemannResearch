import RiemannResearch.RH.MellinOccupationCompression
import RiemannResearch.RH.HilbertPolyaProjectionObstruction

/-!
# The actual occupation operator cannot cover unscaled zeta ordinates

The all-mode Mellin occupation operator is bounded when `0 ≤ θ ≤ 1`.
The existing Hilbert--Pólya obstruction therefore applies directly to
this actual operator, including the harmonic and prefix-budget choices.
This does not exclude bounded resolvent transforms of an independently
constructed unbounded Hamiltonian. No inverse, unbounded operator domain,
or arithmetic spectral identification is constructed here.
-/

open Zeta23

namespace RiemannResearch.RH.Pareto.MellinOccupations
open RiemannResearch.RH.HilbertPolya

/-- No occupation operator with the displayed bounds can realize every
actual nontrivial zero through the unscaled coordinate `-I * (ρ - 1/2)`. -/
theorem operator_cannot_cover_zeta_zeros (θ : ℕ → ℝ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) :
    ¬ ∀ ρ : ℂ, IsNontrivialZero ρ → ∃ f : Space,
      f ≠ 0 ∧ operator θ hθ0 hθ1 f = spectralCoordinate ρ • f :=
  bounded_operator_cannot_cover_zeta_zeros (operator θ hθ0 hθ1)

end RiemannResearch.RH.Pareto.MellinOccupations
