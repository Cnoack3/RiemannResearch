import RiemannResearch.Analysis.MicroscopicDyadicMoments
import RiemannResearch.Analysis.FujiiRowMomentProvider
import RiemannResearch.Analysis.FujiiThirdMomentConsequences
import RiemannResearch.Analysis.ActualSelbergOne
import Mathlib.Tactic

/-! # Consequences of the unconditional microscopic count estimates

The moment inputs of the horizontal third-moment comparison and the
Cauchy row estimate now have proofs for the actual occurrences.
-/
noncomputable section
open Filter MeasureTheory Zeta23
open scoped Topology
namespace RiemannResearch.Analysis.VerticalDisk
open ActualZeroOrdinate ActualZeroCollisionCertificate OrdinateCollisionCertificate
open ActualZeroWindowVariance MicroscopicRankCover MontgomeryPositiveGap
open ActualMontgomeryExceptionalPairs MontgomeryExceptionalPairs GLSSPrimeTwoBand
open GLSSHorizontalThirdMoment

theorem third_count {A : ℝ} (ha : 0 ≤ A) : FujiiThirdMomentAt A :=
  dyadic_count_moments 1 ha

theorem cubic_upper : CubicUpper :=
  cubicUpper_of_fujii_dyadic (third_count (by norm_num))

theorem glss_iff_adjacent_ties :
    GLSSCountAsymptotics ↔
      Tendsto (fun T : ℝ => (zeroInteriorGapCount T : ℝ) / (Ncount 0 T : ℝ)) atTop (𝓝 0) :=
  glss_counts_iff_ties_of_fujii_dyadic (third_count (by norm_num))

theorem microscopic_rows : FujiiMicroscopicRowMoments :=
  fujiiMicroscopicRowMoments_of_fixedWidth (rank_window_moments (by positivity))

theorem signed_pair_deletion
    {θ κ A : ℝ} (hθ : 0 < θ) (hκ : 0 ≤ κ) (hgap : κ < 1 - 2 * θ) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ T : ℝ in atTop, ∀ (E : Finset (Copies T))
      (F : Copies T × Copies T → ℂ),
      (∀ e ∈ incident Finset.univ E, ‖F e‖ ≤ A *
        (((Ncount 0 T : ℝ)⁻¹ * gapWeight T e.1 e.2) *
        Real.exp (θ * (mark T e.1 + mark T e.2)))) →
      ‖(∑ e ∈ (Finset.univ : Finset (Copies T)) ×ˢ Finset.univ, F e) -
        (∑ e ∈ (Finset.univ \ E) ×ˢ (Finset.univ \ E), F e)‖ ≤
          B * ((E.card : ℝ) / (Ncount 0 T : ℝ)) ^ κ := by
  apply eventually_signed_deletion_le_of_uniformSelbergDensity
    zero_lt_one uniformSelbergDensity_one microscopic_rows hθ hκ _ hA
  simpa using hgap

/-- info: 'RiemannResearch.Analysis.VerticalDisk.microscopic_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms microscopic_rows

/-- info: 'RiemannResearch.Analysis.VerticalDisk.glss_iff_adjacent_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glss_iff_adjacent_ties

end RiemannResearch.Analysis.VerticalDisk
