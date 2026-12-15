import RiemannResearch.Analysis.FullPrimeIncrementSaving
import RiemannResearch.Analysis.MicroscopicSelbergRates
import RiemannResearch.Analysis.MicroscopicSelbergUniformDiagonal
import RiemannResearch.Analysis.MicroscopicSelbergBoundary
import RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
import RiemannResearch.Analysis.MicroscopicSelbergCriterion
import RiemannResearch.Analysis.MontgomeryArgumentWindowVariance
import Mathlib.Tactic

/-!
# Signed prime cancellation with the original observation endpoints

All cutoffs up to 2T and all unfolded widths in a fixed physical
neighborhood of zero use a common threshold. The signed mixed term
is centered at the actual horizontal correction, without a hypothesis
on the real parts. The end correction is kept exactly before it is bounded.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open ActualZeroOrdinate ActualZeroDiscrepancy MontgomeryPositiveGap

def endpointError (T Y q : ℝ) :=
  incrementCovariance T (shift T q) discrepancy (polynomial (primeCutoff Y)) -
    completeWindows T (shift T q) (primeCutoff Y)

def mixedError (T Y q : ℝ) :=
  let s := primeCutoff Y
  incrementCovariance T (shift T q) (fun t => discrepancy t - polynomial s t)
    (polynomial s) - horizontalTrace T (shift T q) s

def diagonalError (T Y q : ℝ) :=
  pureArgumentWidthMoment T q - (primeDiagonal T (shift T q) (primeCutoff Y) +
    cutoffTrace T Y q)

theorem mixedError_identity (T Y q : ℝ) :
    mixedError T Y q - endpointError T Y q =
      -(∑ p ∈ primeCutoff Y, traceWeight T (shift T q) p * modeError T p)
      - incrementOffDiagonal T Y (shift T q) := by
  have h := mixed_covariance_sub_horizontal T (shift T q) (primeCutoff Y)
    (fun _ hp => (Finset.mem_filter.mp hp).2.one_lt)
  dsimp only [mixedError,endpointError,modeError,incrementOffDiagonal]
  linarith only [h]

theorem diagonalError_identity (T Y q : ℝ) :
    diagonalError T Y q - 2 * endpointError T Y q =
      -2 * (∑ p ∈ primeCutoff Y, traceWeight T (shift T q) p * modeError T p)
      - incrementOffDiagonal T Y (shift T q) := by
  have h := cutoff_identity T Y q
  dsimp only at h
  unfold diagonalError endpointError incrementOffDiagonal
  linarith only [h]

theorem signed_errors_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → Y ≤ 2*T → ∀ q : ℝ,
      |mixedError T Y q - endpointError T Y q| ≤ ε * min 1 (q^2) ∧
      |diagonalError T Y q - 2 * endpointError T Y q| ≤ ε * min 1 (q^2) := by
  have he' : 0 < ε/3 := by positivity
  filter_upwards [offDiagonal_saving he',landau_saving he'] with T ha hb
  intro Y hy hyt q
  have h1 := abs_le.mp (ha Y hy hyt q)
  have h2 := abs_le.mp ((Finset.abs_sum_le_sum_abs _ _).trans
    (show (∑ p ∈ primeCutoff Y, |traceWeight T (shift T q) p * modeError T p|) ≤ _
      from hb Y hyt q))
  rw [mixedError_identity,diagonalError_identity,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem signed_errors_physical :
    ∃ D > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → Y ≤ 2*T → ∀ q : ℝ, 0 < q → shift T q ≤ δ →
      |mixedError T Y q| ≤ D*q/Real.sqrt T + ε * min 1 (q^2) ∧
      |diagonalError T Y q| ≤ 2*(D*q/Real.sqrt T) + ε * min 1 (q^2) := by
  obtain ⟨D,hD,δ,hδ,h⟩ := covariance_endpoint_uniform
  refine ⟨D,hD,δ,hδ,?_⟩
  intro ε he
  filter_upwards [h,signed_errors_uniform he] with T ht he'
  intro Y hy hyt q hq hs
  have hb : |endpointError T Y q| ≤ D*q/Real.sqrt T :=
    ht q hq hs Y (zero_le_one.trans hy) hyt
  obtain ⟨h1,h2⟩ := he' Y hy hyt q
  rw [abs_le] at hb h1 h2
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [hb.1,hb.2,h1.1,h1.2,h2.1,h2.2]

/-- No loss proportional to Y/T. This includes Y = 2T. -/
theorem full_band_saving :
    ∃ D > (0:ℝ), ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, ∀ Y : ℝ, 1 < Y → Y ≤ 2*T → ∀ q : ℝ, 0 < q → shift T q ≤ δ →
      |pureArgumentWidthMoment T q -
        (lowVariance (q * (Real.log Y / Real.log T)) + cutoffTrace T Y q)| ≤
       2*(D*q/Real.sqrt T) + ε * min 1 (q^2) + C*(q/Real.log T)^2 := by
  obtain ⟨D,hD,δ,hδ,h⟩ := signed_errors_physical
  obtain ⟨C,hC,hc⟩ := diagonal_quadratic
  refine ⟨D,hD,C,hC,δ,hδ,?_⟩
  intro ε he
  filter_upwards [h ε he,eventually_gt_atTop (1:ℝ)] with T ht ht'
  intro Y hy hyt q hq hs
  apply (abs_sub_le _ (primeDiagonal T (shift T q) (primeCutoff Y) + cutoffTrace T Y q) _).trans
  rw [add_sub_add_right_eq_sub]
  exact add_le_add (ht Y hy.le hyt q hq hs).2 (hc ht' hy hq)

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.full_band_saving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms full_band_saving

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
