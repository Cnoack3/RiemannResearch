import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 31

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients31 : List ℤ :=
  [48166320, 32023200, 1656124, 17525461, -13095033, 11315618, 844541, 22850, -7598311,
   7084101, 118451, 4685144, -4035179, -5244357, 1271576, 2969099, 249091, 2711748,
   478950, -2749195, -2172320, 1936511, -18383, -323435, -1692104, -80109, -433846,
   1029504, 1528521, -5607447, 5741828, -649316, -674222, -713237, 261621, 994364,
   -790748, -604801, -421787, 680359, 1254806, 634097, -191842, 317017, -398503, 916431,
   -1126034, 56092, 359643, -373528, 242588, 484255, 86399, -525782, -12829, -412266,
   -407296, 288044, 203889, 238841, 2263734, 17701, -2389779, 102162]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site31_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients31) 0 5000 =
      25605025919 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site31_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients31) 5000 5000 =
      82615265 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site31_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients31) 10000 5000 =
      27726093 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site31_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients31) 15000 5000 =
      13314115 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site31_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients31 =
      199032447368820227291 / 187528125937500000000000 := by decide +kernel

theorem site31_energy :
    ‖hilbertOne - trial 100000000 coefficients31‖ ^ 2 ≤
      ((5023883851653609032291 / 187528125937500000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 25605025919 82615265 27726093 13314115
    (199032447368820227291 / 187528125937500000000000) _ site31_block0 site31_block1 site31_block2
    site31_block3 site31_covariance_tail
  decide +kernel

theorem site31_reflected :
    reflectedTest 100000000 coefficients31 (27 / 1000) 31 := by decide +kernel

theorem site31_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 31 := by
  apply section_positive_of_reflected_test 100000000 coefficients31 (27 / 1000) n 31
    hn _ (by decide) site31_reflected
  exact site31_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
