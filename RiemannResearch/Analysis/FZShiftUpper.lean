import RiemannResearch.Analysis.FZShiftCertificate
import RiemannResearch.Analysis.FZShiftAverage
import RiemannResearch.Analysis.FZShiftPrice
import RiemannResearch.Analysis.FZShiftBoundary
import RiemannResearch.Analysis.FZShiftRows
import RiemannResearch.Analysis.FZShiftLags
import RiemannResearch.Analysis.BandSpectral
import Mathlib.Tactic

/-!
# A uniform upper bound for folded unweighted zeta power

Both endpoints may vary with T. This still allows excess over
the conjectured coefficient two on arbitrarily long intervals.
-/
noncomputable section
open Filter Set MeasureTheory Zeta23
open scoped Topology BigOperators
namespace RiemannResearch.Analysis.AnnularPairs
open ActualZeroOrdinate ZeroOrdinate MontgomeryPrimeTrace MontgomeryPositiveGap
open OrdinateCollisionCertificate DyadicAnchoredSinePairs CosinePacket

private theorem factor64_valid :
    0 < (total (lags factor64) : ℝ) ∧
    (price 64 (lags factor64) : ℝ) <
      3*(64 : ℝ)*(13207165/10000000)*(total (lags factor64) : ℝ) ∧
    4*(13207165/10000000)*(total (lags factor64) : ℝ) + 267/100*(expense 64 (lags factor64) : ℝ) ≤
      377/100*(64 : ℝ)*(total (lags factor64) : ℝ) := by
  obtain ⟨h₁,h₂,h₃⟩ := factor64_checked
  rw [h₁,h₂,h₃]
  norm_num

theorem shifted_row_of_RH (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ (a : ℝ) (n : ℕ),
      (1000000002006000001006009 : ℝ)*(2*testRow T (grid 64) a n) ≤
        2*(n : ℝ)*(13207165/10000000)*1000000002006000001006009
        + 267/100*88311922310612807682526608 := by
  have h := row_upper_of_price hRH (m:=64) (by norm_num) factor64 factor64_valid.2.1
  rw [factor64_checked.1,factor64_checked.2.2] at h
  push_cast at h
  exact h

theorem shifted_average_of_RH (hRH : RiemannHypothesis) :
    ∀ᶠ T : ℝ in atTop, ∀ a b : ℝ, a ≤ b →
      (∫ x in a..b, foldedZeroPower T x) ≤ 26414330/10000000*(b-a)+377/100 := by
  obtain ⟨hd,hp,hb⟩ := factor64_valid
  have h := interval_of_price hRH (m:=64) (by norm_num) factor64 (by norm_num) hd hp hb
  norm_num at h ⊢
  exact h

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_row_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_row_of_RH

/-- info: 'RiemannResearch.Analysis.AnnularPairs.shifted_average_of_RH' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shifted_average_of_RH

end RiemannResearch.Analysis.AnnularPairs
