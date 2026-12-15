import RiemannResearch.Analysis.MontgomeryStopLossTransfer
import RiemannResearch.Analysis.MontgomeryWidthStopLoss
import RiemannResearch.Analysis.MontgomeryLocalStopLoss
import RiemannResearch.Analysis.MontgomeryFujiiStopLoss
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import RiemannResearch.Analysis.MontgomeryWindowPairCorrelation
import RiemannResearch.Analysis.MontgomeryAverageMiddleEnergy
import RiemannResearch.Analysis.MicroscopicSelbergCriterion
import RiemannResearch.Analysis.MicroscopicSelbergDiagonal
import RiemannResearch.Analysis.SievedGUE2
import RiemannResearch.Analysis.GLSSZeroCounts
import Mathlib.Tactic

/-!
# The same local test for argument increments and the signed Selberg remainder

The remainderTrace reading retains the horizontal term. Neither transfer
uses a separate upper bound on its absolute size.
-/

noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace
open MontgomeryPositiveGap MontgomeryWidthLoss MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroCollisionCertificate

def argumentError (T r : ℝ) :=
  pureArgumentWidthMoment T r - (sineWindowEnergy r - r^2)

def selbergError (T r : ℝ) := remainderTrace T r - highVariance r

theorem localStopLower_iff_argument (b : ℝ → ℝ) (k : ℝ) :
    LocalStopLower b k ↔ Balance argumentError b k := by
  rw [localStopLower_iff_balance]
  apply balance_iff_of_sub_limit
  intro r hr
  apply (unfoldedWindowEnergy_sub_sq_sub_pureArgument_tendsto hr.le).congr
  intro T
  unfold argumentError windowError
  ring

theorem localStopLower_iff_selberg (b : ℝ → ℝ) (k : ℝ) :
    LocalStopLower b k ↔ Balance selbergError b k :=
  (localStopLower_iff_balance b k).trans
    (balance_iff_of_sub_limit (fun _ hr => full_defect_transfer hr))

theorem pcc_counts_of_selberg_stop {b k : ℝ} (hb : 0 ≤ b) (hb' : 3 * b < 8)
    (hk : 0 ≤ k) (hk' : k < 288) (hs : CenteredSelbergApproximation)
    (h : Balance selbergError (fun _ => b) k) :
    PositiveGapPCC ∧ GLSSCountAsymptotics :=
  pcc_counts_of_localStop hb hb' hk hk' hs.fujii ((localStopLower_iff_selberg _ _).mpr h)

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.localStopLower_iff_selberg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localStopLower_iff_selberg

/-- info: 'RiemannResearch.Analysis.MontgomeryPrimeTrace.pcc_counts_of_selberg_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcc_counts_of_selberg_stop

end RiemannResearch.Analysis.MontgomeryPrimeTrace
