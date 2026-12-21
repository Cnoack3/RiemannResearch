import RiemannResearch.Analysis.FZMixedLimit
import RiemannResearch.Analysis.FZEdgeHigh
import RiemannResearch.Analysis.FZShiftSecond
import RiemannResearch.Analysis.FZShiftBalance
import RiemannResearch.Analysis.FZEdgeTiles
import RiemannResearch.Analysis.BandSpectral
import Mathlib.Tactic

/-!
# What the signed mixed-word estimate would prove

For every fixed radius below one the error tends to zero uniformly
over all centers c ≥ r. Below one the signed statistic has the exact
ramp limit. Above one only a one-sided estimate is required.
-/

noncomputable section
open Filter Zeta23
open scoped BigOperators Topology ComplexConjugate
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPositiveGap DyadicAnchoredSinePairs
open OrdinateCollisionCertificate ActualZeroCollisionCertificate MontgomeryPrimeTrace

theorem mixed_close (hRH : RiemannHypothesis) {r ε : ℝ} (hr : 0 < r) (hu : r ≤ 1)
    (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ c : ℝ, r ≤ c → |shiftedPairs T r c - mixedTest T r c| ≤ ε := by
  have h : Tendsto (fun T => (1/r+r/3+14)/mixedSize T) atTop (𝓝 0) :=
    mixedSize_atTop.const_div_atTop _
  filter_upwards [mixed_error_of_RH hRH hr hu,h.eventually_le_const he] with T ht hx c hc
  exact (ht c hc).trans hx

theorem mixed_ramp (hRH : RiemannHypothesis) {r c : ℝ}
    (hr : 0 < r) (hl : r ≤ c) (hu : c + r ≤ 1) :
    Tendsto (fun T => mixedTest T r c) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [mixed_close hRH hr (by linarith) (half_pos he),
    Metric.tendsto_nhds.mp (shifted_ramp hRH hr hl hu) _ (half_pos he)] with T ht hx
  rw [Real.dist_eq] at hx ⊢
  refine (abs_sub_le _ (shiftedPairs T r c) _).trans_lt ?_
  rw [abs_sub_comm (mixedTest T r c)]
  linarith only [ht c hl,hx]

def MixedWordUpper : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∀ c : ℝ, 1 ≤ c → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ T : ℝ in atTop, mixedTest T r c ≤ 1+ε

theorem mixed_iff_shifted (hRH : RiemannHypothesis) :
    MixedWordUpper ↔ ShiftedPairUpper := by
  constructor
  · intro h r hr hu c hc ε he
    filter_upwards [mixed_close hRH hr hu.le (half_pos he),
      h r hr hu c hc _ (half_pos he)] with T ht hm
    linarith only [hm,(abs_le.mp (ht c (hu.le.trans hc))).2]
  intro h r hr hu c hc ε he
  filter_upwards [mixed_close hRH hr hu.le (half_pos he),
    h r hr hu c hc _ (half_pos he)] with T ht hm
  linarith only [hm,(abs_le.mp (ht c (hu.le.trans hc))).1]

theorem mixed_iff_high (hRH : RiemannHypothesis) :
    MixedWordUpper ↔ HighZeroPowerUpper :=
  (mixed_iff_shifted hRH).trans (shifted_iff_high hRH)

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_close' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_close

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_ramp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_ramp

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_iff_shifted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_iff_shifted

/-- info: 'RiemannResearch.Analysis.AnnularPairs.mixed_iff_high' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixed_iff_high

end RiemannResearch.Analysis.AnnularPairs
