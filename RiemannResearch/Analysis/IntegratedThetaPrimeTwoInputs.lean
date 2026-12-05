import RiemannResearch.Analysis.IntegratedThetaPrimeForward
import RiemannResearch.Analysis.IntegratedThetaPrimeCriterion

/-! # The cofinal prime-passage criterion from two arithmetic inputs

The classical square-root-decaying normalized remainder gives both directions
when combined with the prime-count lower bound in short intervals. -/

noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.IntegratedThetaPrimePassage
open IntegratedThetaHeatTrace

theorem sqrtRemainder_implies_integratedPsiFormula (hF : IntegratedPsiSqrtRemainder) :
    IntegratedPsiFormula := by
  obtain ⟨C,hC,hF⟩ := hF
  refine ⟨C,fun x hx => (hF x hx).trans ?_⟩
  have hx0 : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mpr
  simpa using mul_le_mul_of_nonneg_left hs hC

theorem cofinal_primePassage_iff_of_two_inputs (hF : IntegratedPsiSqrtRemainder)
    (hP : ShortIntervalCount) :
    (∃ᶠ n : ℕ in atTop, primePassage n ≤ 0) ↔ RiemannHypothesis := by
  constructor
  · intro hn
    by_contra hRH
    have hruns := positiveRuns_from_formula (sqrtRemainder_implies_integratedPsiFormula hF) hP
    exact hn (by simpa only [not_le] using eventually_primePassage_pos hruns hRH)
  · intro hRH; exact (eventual_primePassage_nonpos_of_RH hF hRH).frequently

#print axioms cofinal_primePassage_iff_of_two_inputs
end RiemannResearch.Analysis.IntegratedThetaPrimePassage
