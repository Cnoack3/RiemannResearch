import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 25

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients25 : List ℤ :=
  [47939718, 30966445, 3450341, 15016123, -10794864, 11184282, -1928101, 1848492, -5201493,
   5717747, -2849171, 6077850, -3937036, -2521229, 449235, 2836028, -1116503, 2661153,
   -337644, -2981721, -1903165, 1791253, 262647, -7750815, 5432996, 376298, 76478,
   1515756, 857326, 1381605, -192312, -925555, -782470, -582289, 701445, 1322455,
   -458436, -1982534, 143227, 769354, 1376872, 315984, -4312, -220802, -785846, 402378,
   141348, -90473, 3272839, -483645, -2920021, 691155, -11414, -387981, 65987, -534793,
   -418947, 444983, 212240, 247184, -407101, 186162, 267425, -361909]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site25_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients25) 0 5000 =
      28708649725 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site25_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients25) 5000 5000 =
      80250719 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site25_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients25) 10000 5000 =
      26744069 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site25_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients25) 15000 5000 =
      13662610 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site25_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients25 =
      6083600923548007478143 / 6000900030000000000000000 := by decide +kernel

theorem site25_energy :
    ‖hilbertOne - trial 100000000 coefficients25‖ ^ 2 ≤
      ((179085390902837921168143 / 6000900030000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 28708649725 80250719 26744069 13662610
    (6083600923548007478143 / 6000900030000000000000000) _ site25_block0 site25_block1 site25_block2
    site25_block3 site25_covariance_tail
  decide +kernel

theorem site25_reflected :
    reflectedTest 100000000 coefficients25 (30 / 1000) 25 := by decide +kernel

theorem site25_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 25 := by
  apply section_positive_of_reflected_test 100000000 coefficients25 (30 / 1000) n 25
    hn _ (by decide) site25_reflected
  exact site25_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
