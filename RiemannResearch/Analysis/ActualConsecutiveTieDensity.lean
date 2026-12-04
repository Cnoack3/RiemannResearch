import RiemannResearch.Analysis.ActualConsecutiveGapCriterion
import RiemannResearch.Analysis.ActualFirstGapMarginal
import RiemannResearch.Analysis.ActualZeroCollisionDensity
import RiemannResearch.Analysis.ActualZeroCollisionMultiplicity
import RiemannResearch.Analysis.ZeroDPPMontgomery
import RiemannResearch.Probability.ZeroOrdinateDPPSampling

/-! # Tied consecutive ordinates and density of simple critical zeros

We count every actual zero with its analytic multiplicity and take only the
gaps between successive occurrences. The finite comparison applies at every
cutoff, including cutoffs with fewer than two occurrences.

Goldston, Lee, Schettler and Suriajaya, *Pair Correlation Conjecture for the
Zeros of the Riemann Zeta-function I*, §7, https://arxiv.org/abs/2503.15449,
give the reflection argument for a singly occupied ordinate. Here the number
of tied consecutive gaps counts the excess over one occurrence per ordinate.
-/

open Filter Zeta23
open scoped Topology

namespace RiemannResearch.Analysis.ActualZeroOrdinate

open ActualZeroCollisionCertificate ZeroDPPCorrelation
open RiemannResearch.Probability.DPP.ZeroOrdinateInfinite

/-- For the logarithmic dictionary the finite vacancy equals the number of
tied interior gaps, with one tie for each occurrence after the first at a height. -/
theorem logarithmic_cutoffVacancy_eq_zeroInteriorGapCount (T : ℝ) :
    cutoffVacancy (fun k => Real.log ((k : ℝ) + 1)) T = (zeroInteriorGapCount T : ℝ) := by
  rw [logarithmic_cutoff_vacancy, eq_comm, eq_sub_iff_add_eq]
  exact_mod_cast zeroInteriorGapCount_add_support T

/-- The number of exceptional zero occurrences is between the number of tied
consecutive gaps and twice that number. -/
theorem zeroInteriorGapCount_bounds_simpleCriticalDeficit (T : ℝ) :
    zeroInteriorGapCount T ≤ Ncount 0 T - simpleCriticalCount T ∧
      Ncount 0 T - simpleCriticalCount T ≤ 2 * zeroInteriorGapCount T := by
  have hcount := (simpleCriticalCount_le_criticalLineCount T).trans (criticalLineCount_le_count T)
  have h := logarithmic_cutoffVacancy_sandwich T
  simp only [logarithmic_cutoffVacancy_eq_zeroInteriorGapCount, ← Nat.cast_sub hcount] at h
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

/-- The tied consecutive gaps have density zero exactly when the simple
critical-line zeros have density one. Both denominators count all occurrences. -/
theorem zeroInteriorGapDensity_zero_iff_simpleCriticalDensity_one :
    Tendsto (fun T : ℝ => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) ↔
      Tendsto (fun T : ℝ => (simpleCriticalCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 1) := by
  simpa only [logarithmic_cutoffVacancy_eq_zeroInteriorGapCount] using
    logarithmic_relativeVacancy_tendsto_zero_iff

end RiemannResearch.Analysis.ActualZeroOrdinate
