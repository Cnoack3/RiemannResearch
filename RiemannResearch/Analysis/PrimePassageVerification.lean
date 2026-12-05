import RiemannResearch.Analysis.CertifiedShiftedRowTable
import RiemannResearch.Analysis.IntegratedThetaPrimeTwoInputs
import RiemannResearch.Analysis.SparsePrimeCellMoment

/-! Verification of the atlas statements at their precise types.
The four-edge bounds verify exact finite real expressions. The
integrated-prime criterion has explicit formula and prime-count inputs.
The uniform integrability criterion for the four substituted cells has
no analytic premise. The weak limit has separate hypotheses. -/

noncomputable section
open Filter
open RiemannResearch.Analysis RiemannResearch.Analysis.PrimePhasePassage.SharedArray
open RiemannResearch.Analysis.PrimePhasePassage

namespace RiemannResearch.Analysis.PrimePassageVerification

/-- The four-edge and four-cell tests are equivalent with no density or stochastic input. -/
theorem certified_tables_iff_four_cell_UI (v : View) (hv : v ≠ .orbit) (order : RowOrder) :
    (∀ L : ℕ, ∃ K : ℕ, L ≤ K ∧ ∃ η : ℚ, ∃ δ : ℝ, ∃ M J X : ℕ,
      CertifiedShiftedRows K η δ M J X) ↔ SparseCells.PrefixUI (SparseCells.excess v order) :=
  certified_shifted_rows_iff_RH.trans (SparseCells.excess_prefixUI_iff_RH v hv order).symm

/-- The prime-only test joins the other two when the stated arithmetic inputs hold. -/
theorem prime_sign_iff_four_cell_UI
    (hF : IntegratedThetaPrimePassage.IntegratedPsiSqrtRemainder)
    (hp : IntegratedThetaPrimePassage.ShortIntervalCount)
    (v : View) (hv : v ≠ .orbit) (order : RowOrder) :
    (∃ᶠ n : ℕ in atTop, IntegratedThetaPrimePassage.primePassage n ≤ 0) ↔
      SparseCells.PrefixUI (SparseCells.excess v order) :=
  (IntegratedThetaPrimePassage.cofinal_primePassage_iff_of_two_inputs hF hp).trans
    (SparseCells.excess_prefixUI_iff_RH v hv order).symm

end RiemannResearch.Analysis.PrimePassageVerification

/-- info: 'RiemannResearch.Analysis.FourEdgeCertificate.explicit_four_edge_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FourEdgeCertificate.explicit_four_edge_error

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.certified_shifted_rows_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certified_shifted_rows_iff_RH

/-- info: 'RiemannResearch.Analysis.IntegratedThetaPrimePassage.cofinal_primePassage_iff_of_two_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IntegratedThetaPrimePassage.cofinal_primePassage_iff_of_two_inputs

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.excess_prefixUI_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SparseCells.excess_prefixUI_iff_RH

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.excess_cofinalMeanBound_iff_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SparseCells.excess_cofinalMeanBound_iff_RH

/-- info: 'RiemannResearch.Analysis.IntegratedThetaPrimePassage.integratedTheta_passage_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IntegratedThetaPrimePassage.integratedTheta_passage_exponent
