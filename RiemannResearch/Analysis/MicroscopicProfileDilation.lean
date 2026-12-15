import RiemannResearch.Analysis.MicroscopicRankReserve
import RiemannResearch.Analysis.MontgomeryLocalRankBound
import RiemannResearch.Analysis.SineDilationLower
import RiemannResearch.Analysis.HighDilationFiniteRanks
import RiemannResearch.Analysis.DyadicGUE2Tests
import Mathlib.Tactic

/-! # The stronger dilation test including all ties

This comparison uses the raw dilation with its full diagonal. It yields
the dyadic order-two law, whereas the corrected prime test is equivalent
to strict positive-gap PCC alone.
-/
noncomputable section
open Filter
open scoped Topology
namespace RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
open MicroscopicRankCover MontgomeryPrimeTrace DyadicAnchoredSinePairs MontgomeryPositiveGap

theorem fixedRankUpper_root {r : ℝ} (hr : 0 < r) {J : ℕ} (hJ : 0 < J)
    (hw : rootCap J + 1 / 4 ≤ 5 / 2 * r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, rankDilation T r J ≤ ε := by
  apply fixedRankUpper_of_profile hr (root_profileCap hJ) _ he
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hs : Real.sqrt (6*(J:ℝ)*(J+1)) ≤ 5/2*(J:ℝ)+3/2 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [sq_nonneg (J:ℝ)]
  have hb : 3/4 ≤ r := by unfold rootCap at hw; linarith
  linarith only [sineDilation_lower_quarter hb,mul_le_mul_of_nonneg_right hw hr.le]

theorem fixedRankUpper_linear {r : ℝ} (hr : 0 < r) {J : ℕ} (hJ : 0 < J)
    (hw : (4 - Real.sqrt 6) * (J : ℝ) + 5 / 4 ≤ 5 / 2 * r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, rankDilation T r J ≤ ε :=
  fixedRankUpper_root hr hJ (by linarith only [rootCap_le hJ,hw]) he

theorem fixedRankUpper_first {r : ℝ} (hr : 11 / 10 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, rankDilation T r 1 ≤ ε := by
  have hp : 0 < r := by linarith
  exact fixedRankUpper_of_profile hp first_profileCap
    (by linarith only [sineDilation_lower_quarter (show 3/4 ≤ r by linarith),
      mul_le_mul_of_nonneg_right hr hp.le]) he

def ProfileInteriorUpper : Prop :=
  ∀ q : ℚ, 0 < q → ∀ J : ℕ, 0 < J →
    (∀ c : ℝ, ProfileCap J c → sineDilation q < c*(q:ℝ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, rankDilation T q J ≤ ε

theorem dyadicGUE2_iff_profileInteriorUpper : DyadicGUE2 ↔ ProfileInteriorUpper := by
  rw [dyadicGUE2_iff_fixedRankUpper]
  constructor
  · exact fun h q hq J hJ _ => h q hq J hJ
  intro h q hq J hJ ε he
  by_cases hh : ∀ c : ℝ, ProfileCap J c → sineDilation q < c*(q:ℝ)
  · exact h q hq J hJ hh ε he
  push Not at hh
  obtain ⟨c,hc,hw⟩ := hh
  exact fixedRankUpper_of_profile (by exact_mod_cast hq : (0:ℝ) < q) hc hw he

theorem profileInteriorUpper_iff_pcc_and_ties :
    ProfileInteriorUpper ↔ PositiveGapPCC ∧ Tendsto tieMean atTop (𝓝 0) :=
  dyadicGUE2_iff_profileInteriorUpper.symm.trans dyadicGUE2_iff_pcc_and_ties

/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.fixedRankUpper_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedRankUpper_root
/-- info: 'RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace.profileInteriorUpper_iff_pcc_and_ties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms profileInteriorUpper_iff_pcc_and_ties

end RiemannResearch.Analysis.MicroscopicSelbergPrimeTrace
