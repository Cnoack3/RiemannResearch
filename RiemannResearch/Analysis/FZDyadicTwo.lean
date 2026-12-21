import RiemannResearch.Analysis.DyadicCosineScore
import RiemannResearch.Analysis.DyadicCosineLags0000
import RiemannResearch.Analysis.DyadicCosineLags0280
import RiemannResearch.Analysis.DyadicCosineLags0560
import RiemannResearch.Analysis.DyadicCosineLags0840
import RiemannResearch.Analysis.DyadicCosineLags1120
import RiemannResearch.Analysis.DyadicCosineLags1400
import RiemannResearch.Analysis.DyadicCosineVector
import RiemannResearch.Analysis.FZDyadicCertificate
import RiemannResearch.Analysis.FZDyadicTwoBand
import RiemannResearch.Analysis.FZDyadicEndpoint
import RiemannResearch.Analysis.FZDyadicFejer
import Mathlib.Tactic

/-!
# An explicit RH-only lower bound at radius two

The integer score is evaluated before specializing the real inequality.
All pairs are indexed with their original multiplicities.
-/

noncomputable section
open Filter
namespace RiemannResearch.Analysis.CosineCertificate

theorem taps_score : score 96 (10^13) taps 1680 =
    1460832649893970652155013971221 := by
  change score 96 (10^13) taps ((((((0 + 280) + 280) + 280) + 280) + 280) + 280) = _
  rw [score_add,score_add,score_add,score_add,score_add,score_add,score]
  change (0:ℤ) + sectionScore 96 (10^13) taps 0 280 +
    sectionScore 96 (10^13) taps 280 280 + sectionScore 96 (10^13) taps 560 280 +
    sectionScore 96 (10^13) taps 840 280 + sectionScore 96 (10^13) taps 1120 280 +
    sectionScore 96 (10^13) taps 1400 280 = _
  rw [lags0,lags280,lags560,lags840,lags1120,lags1400]
  norm_num

end RiemannResearch.Analysis.CosineCertificate

namespace RiemannResearch.Analysis.AnnularPairs
open CosineCertificate

def twoFloor : ℝ :=
  1460832649893970652155013971221 / 265420800000000000000000000000000

theorem dyadic_two_lower (hRH : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, twoFloor - ε ≤ dyadicLoss T 2 := by
  refine dyadic_two_of_score hRH (by decide : 0 < (96:ℕ))
    (by decide : 2*96 ≤ (1680:ℕ)) (by norm_num : (0:ℤ) < 10^13) taps_length.le ?_
  rw [taps_score]
  norm_num [twoFloor]
  linarith only [he]

theorem dyadic_two_explicit (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, 5503836/1000000000 ≤ dyadicLoss T 2 := by
  have hp : 0 < twoFloor - 5503836/1000000000 := by norm_num [twoFloor]
  simpa only [sub_sub_cancel] using dyadic_two_lower hRH hp

theorem secondTriangle_upper (hRH : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, secondTriangle T ≤ 2 - twoFloor + ε :=
  (dyadic_two_iff hRH twoFloor).mp (fun _ h => dyadic_two_lower hRH h) _ he

theorem dyadic_chord_two (hRH : RiemannHypothesis) {r ε : ℝ}
    (hr : 1 ≤ r) (hr' : r ≤ 2) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      (2-r)^2*(r+4)/6 + (r-1)*twoFloor - ε ≤ dyadicLoss T r := by
  filter_upwards [dyadic_two_lower hRH (half_pos he),
    chord_lower hRH hr hr' (half_pos he)] with T hl hc
  linarith only [hc,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hr') he.le]

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadic_two_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_two_lower

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadic_two_explicit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_two_explicit

/-- info: 'RiemannResearch.Analysis.AnnularPairs.secondTriangle_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms secondTriangle_upper

/-- info: 'RiemannResearch.Analysis.AnnularPairs.dyadic_chord_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dyadic_chord_two

end RiemannResearch.Analysis.AnnularPairs
