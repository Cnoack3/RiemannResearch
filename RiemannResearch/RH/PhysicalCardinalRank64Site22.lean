import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 22

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients22 : List ℤ :=
  [46729198, 30949125, 1982517, 17001375, -10368769, 9082262, 1533127, 672256, -6428399,
   4280632, 451325, 4927840, -3071879, -3828061, -226575, 2691615, -982595, 2613023,
   -270416, -3073865, -9025147, 9412859, 105459, 190469, -1352114, 56011, -72109,
   1337293, 1425773, 1450012, -633331, 262066, -1165675, -1048792, 230938, 1122356,
   -944907, -883405, -76390, 661772, 1061511, 395199, 2925058, 118882, -3824806, 616188,
   -191020, 112756, 40692, -267800, -87797, 631313, -28068, 94475, -110871, -564732,
   -682123, 353567, -36644, 437380, -662884, 163119, 321063, 47340]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site22_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients22) 0 5000 =
      27716190557 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site22_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients22) 5000 5000 =
      83598377 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site22_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients22) 10000 5000 =
      27380274 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site22_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients22) 15000 5000 =
      13652819 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site22_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients22 =
      3536468269657949846401 / 4000600020000000000000000 := by decide +kernel

theorem site22_energy :
    ‖hilbertOne - trial 100000000 coefficients22‖ ^ 2 ≤
      ((114916461427690590386401 / 4000600020000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 27716190557 83598377 27380274 13652819
    (3536468269657949846401 / 4000600020000000000000000) _ site22_block0 site22_block1 site22_block2
    site22_block3 site22_covariance_tail
  decide +kernel

theorem site22_reflected :
    reflectedTest 100000000 coefficients22 (29 / 1000) 22 := by decide +kernel

theorem site22_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 22 := by
  apply section_positive_of_reflected_test 100000000 coefficients22 (29 / 1000) n 22
    hn _ (by decide) site22_reflected
  exact site22_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
