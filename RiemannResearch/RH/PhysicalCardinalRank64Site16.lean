import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 16

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients16 : List ℤ :=
  [46264690, 30220753, 3216731, 14328605, -7866887, 10074656, -2696949, 2691725, -4909505,
   5597987, -2252965, 3632753, -3994299, -4907093, -14320732, 17177173, -369296,
   2934901, 620354, -1924454, -1487004, 2369491, 567147, 409299, -906600, -83083,
   -475556, 1245420, 1518395, 1229788, 5155367, -943696, -5907018, -485626, 105656,
   1025782, -916395, -903580, 596242, 759718, 404783, 114589, -11350, 145314, -946432,
   333560, 2495469, 20365, -22900, -2974124, 204488, 569088, -173148, -543135, 982647,
   -564316, -464365, 295272, -342071, 480649, -649635, -203244, 276558, 55823]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site16_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients16) 0 5000 =
      64015463640 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site16_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients16) 5000 5000 =
      126650375 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site16_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients16) 10000 5000 =
      42674268 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site16_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients16) 15000 5000 =
      20898769 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site16_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients16 =
      14628702648530307465443 / 12001800060000000000000000 := by decide +kernel

theorem site16_energy :
    ‖hilbertOne - trial 100000000 coefficients16‖ ^ 2 ≤
      ((785212521361565130585443 / 12001800060000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 64015463640 126650375 42674268 20898769
    (14628702648530307465443 / 12001800060000000000000000) _ site16_block0 site16_block1 site16_block2
    site16_block3 site16_covariance_tail
  decide +kernel

theorem site16_reflected :
    reflectedTest 100000000 coefficients16 (66 / 1000) 16 := by decide +kernel

theorem site16_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 16 := by
  apply section_positive_of_reflected_test 100000000 coefficients16 (66 / 1000) n 16
    hn _ (by decide) site16_reflected
  exact site16_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
