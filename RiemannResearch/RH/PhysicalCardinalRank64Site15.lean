import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 15

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients15 : List ℤ :=
  [47449043, 28236304, 5421792, 13125562, -7225179, 7357687, 848881, 1847253, -5169485,
   5660421, -3585544, 3406784, -4484270, -21505900, 16779249, 4912141, -1598891,
   3880254, 50003, -874319, -1961676, 2153717, 364384, 1405861, -1500990, -623431,
   463589, 1353438, 7467323, 1372469, -6635175, -534929, -1762826, 139648, 527070,
   1174644, -1068153, -244010, -1329785, 955438, 682262, 500172, -478925, 3367888,
   -977370, 526873, -2848331, 366299, -451289, -618834, 76830, 962164, 235888, -32268,
   -714593, -505730, -620987, 138948, 490470, 259249, -726841, -130270, 282980, 233961]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site15_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients15) 0 5000 =
      87627896869 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site15_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients15) 5000 5000 =
      155552277 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site15_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients15) 10000 5000 =
      50227932 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site15_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients15) 15000 5000 =
      25688863 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site15_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients15 =
      34420648480252215782023 / 24003600120000000000000000 := by decide +kernel

theorem site15_energy :
    ‖hilbertOne - trial 100000000 coefficients15‖ ^ 2 ≤
      ((2143361735324763728702023 / 24003600120000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 87627896869 155552277 50227932 25688863
    (34420648480252215782023 / 24003600120000000000000000) _ site15_block0 site15_block1 site15_block2
    site15_block3 site15_covariance_tail
  decide +kernel

theorem site15_reflected :
    reflectedTest 100000000 coefficients15 (90 / 1000) 15 := by decide +kernel

theorem site15_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 15 := by
  apply section_positive_of_reflected_test 100000000 coefficients15 (90 / 1000) n 15
    hn _ (by decide) site15_reflected
  exact site15_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
