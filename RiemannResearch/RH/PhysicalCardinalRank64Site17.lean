import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 17

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients17 : List ℤ :=
  [48488193, 31072303, 2431378, 15249414, -9308955, 11122358, -3255631, 2499342, -4812944,
   5712830, -1829022, 4352594, -5155785, -3718207, -710280, -15035126, 14974433,
   4640637, -151475, -1733812, -1462107, 2440146, 1301530, 16865, -1539444, -186754,
   799216, 1640379, 35784, 1462884, 593884, -1180520, 5665967, -784281, -5440895,
   1166795, -1524554, -809657, 347279, 694469, 878325, 1037963, -58736, -921860,
   -888975, 545859, -141253, -33207, -8931, 2584591, 63790, 661218, -2709484, -300250,
   148220, -919879, -643458, 569875, 880950, 282180, -474134, -768200, 165928, -10477]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site17_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients17) 0 5000 =
      82471878365 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site17_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients17) 5000 5000 =
      142986695 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site17_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients17) 10000 5000 =
      48074728 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site17_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients17) 15000 5000 =
      24358013 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site17_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients17 =
      35954742048699221690203 / 24003600120000000000000000 := by decide +kernel

theorem site17_energy :
    ‖hilbertOne - trial 100000000 coefficients17‖ ^ 2 ≤
      ((2020747573467258557810203 / 24003600120000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 82471878365 142986695 48074728 24358013
    (35954742048699221690203 / 24003600120000000000000000) _ site17_block0 site17_block1 site17_block2
    site17_block3 site17_covariance_tail
  decide +kernel

theorem site17_reflected :
    reflectedTest 100000000 coefficients17 (85 / 1000) 17 := by decide +kernel

theorem site17_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 17 := by
  apply section_positive_of_reflected_test 100000000 coefficients17 (85 / 1000) n 17
    hn _ (by decide) site17_reflected
  exact site17_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
