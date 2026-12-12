import RiemannResearch.Analysis.RunContourAssembly
import RiemannResearch.Analysis.RunSparseStrip

/-!
# One finite prime inequality on consecutive indices

All contour, tail and prime-power estimates are supplied here. The open
arithmetic assertion is the existence of arbitrarily long runs of the sign.
-/

noncomputable section
open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

theorem prime_comparison : FixedComparison runReading :=
  fixedComparison_of_contour fixedContour

/-- A single sign on arbitrarily long runs, with no comparison input. -/
theorem prime_runs_iff_RH :
    LongRuns (fun n => sampled runPrimeSum n ≤ sampled runMain n) ↔ RiemannHypothesis :=
  longRuns_prime_iff_RH prime_comparison

/-- The fraction of sign violations need only be small on selected intervals. -/
theorem sparse_overshoots_iff_RH :
    SparseIntervals (fun n => sampled runMain n < sampled runPrimeSum n) ↔ RiemannHypothesis :=
  sparse_prime_overshoots_iff_RH prime_comparison

theorem upper_overshoots_iff_strip {b : ℝ} (hb : 0 ≤ b) :
    SparseIntervals (upperPrimeOvershoot b) ↔ maximalDisplacement ≤ b :=
  sparse_upper_prime_iff_strip fixedContour hb

theorem lower_overshoots_iff_strip {b : ℝ} (hb : 0 ≤ b) :
    SparseIntervals (lowerPrimeOvershoot b) ↔ maximalDisplacement ≤ b :=
  sparse_lower_prime_iff_strip fixedContour hb

theorem both_prime_gaps {b : ℝ} (hb : 0 ≤ b) (hd : b < maximalDisplacement) :
    BoundedGaps (fun n => sampled runReading n < -Real.exp (runCenter n * b)) ∧
    BoundedGaps (fun n => Real.exp (runCenter n * b) < sampled runReading n) :=
  both_gaps prime_comparison hb hd

#print axioms prime_comparison
#print axioms prime_runs_iff_RH
#print axioms sparse_overshoots_iff_RH
#print axioms upper_overshoots_iff_strip
#print axioms lower_overshoots_iff_strip
#print axioms both_prime_gaps

end RiemannResearch.Analysis.PrimeRuns
