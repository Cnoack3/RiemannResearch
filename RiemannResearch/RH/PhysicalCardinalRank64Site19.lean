import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 19

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients19 : List ℤ :=
  [48240521, 32357146, 2653397, 18160548, -15227211, 13740875, -324168, -2438008, -4760794,
   6500411, 469077, 4516152, -4882729, -4570886, -710761, 2510580, -575678, -14206101,
   15244910, -1694763, -1344382, 2245299, 926876, -112736, -1288714, 1033574, -680128,
   1308189, 1968210, 1340345, 309079, -1069916, -725379, -1494720, 729667, 878171,
   5144930, -789477, -5812469, 852988, 1090716, 418985, -278709, 517805, -1068028,
   658222, 361138, -54640, -863407, -266399, -9960, 732699, 59559, -850169, 235447,
   2538986, -535571, 474274, -2941480, 478675, -473674, -113277, 143696, 46223]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site19_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients19) 0 5000 =
      77898105617 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site19_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients19) 5000 5000 =
      167885696 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site19_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients19) 10000 5000 =
      51937962 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site19_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients19) 15000 5000 =
      27043497 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site19_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients19 =
      158207189609901505430329 / 96014400480000000000000000 := by decide +kernel

theorem site19_energy :
    ‖hilbertOne - trial 100000000 coefficients19‖ ^ 2 ≤
      ((7661249900839405235990329 / 96014400480000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 77898105617 167885696 51937962 27043497
    (158207189609901505430329 / 96014400480000000000000000) _ site19_block0 site19_block1 site19_block2
    site19_block3 site19_covariance_tail
  decide +kernel

theorem site19_reflected :
    reflectedTest 100000000 coefficients19 (80 / 1000) 19 := by decide +kernel

theorem site19_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 19 := by
  apply section_positive_of_reflected_test 100000000 coefficients19 (80 / 1000) n 19
    hn _ (by decide) site19_reflected
  exact site19_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
