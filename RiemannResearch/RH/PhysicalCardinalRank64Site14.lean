import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 14

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients14 : List ℤ :=
  [44284901, 33954199, 1719583, 19243437, -11811732, 6766331, 4026960, -757208, -6494955,
   4851734, -2720087, 2112635, -25294082, 16758933, 1316951, 3266711, 1515740, 3223202,
   471939, -2427844, -670925, 2881795, 384653, -1718964, 195793, -4430, 8276384,
   1329246, -6286383, 1577577, -966392, -826474, -882755, 64427, 264790, 501081,
   -1250017, -507790, -735487, 572229, 4963682, 380236, -273532, -3502309, -892994,
   406270, -487053, 993276, 800472, -537279, -582225, 352836, 29557, -851738, -150583,
   -675607, -438211, 437906, 360050, 508013, -630214, 126927, 189649, -113620]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site14_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients14) 0 5000 =
      126186924659 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site14_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients14) 5000 5000 =
      169912624 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site14_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients14) 10000 5000 =
      56797129 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site14_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients14) 15000 5000 =
      28408190 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site14_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients14 =
      5440553449165266575759 / 4000600020000000000000000 := by decide +kernel

theorem site14_energy :
    ‖hilbertOne - trial 100000000 coefficients14‖ ^ 2 ≤
      ((511284591611567318615759 / 4000600020000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 126186924659 169912624 56797129 28408190
    (5440553449165266575759 / 4000600020000000000000000) _ site14_block0 site14_block1 site14_block2
    site14_block3 site14_covariance_tail
  decide +kernel

theorem site14_reflected :
    reflectedTest 100000000 coefficients14 (128 / 1000) 14 := by decide +kernel

theorem site14_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 14 := by
  apply section_positive_of_reflected_test 100000000 coefficients14 (128 / 1000) n 14
    hn _ (by decide) site14_reflected
  exact site14_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
