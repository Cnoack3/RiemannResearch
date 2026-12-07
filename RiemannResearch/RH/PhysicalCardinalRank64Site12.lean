import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 12

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients12 : List ℤ :=
  [48692894, 31335769, -1507004, 19880293, -15668916, 14281916, 791488, -448015, -9158460,
   1519992, -28357898, 31766312, -2838223, -2543079, 1767695, 3095229, 1036275, 2951035,
   1659047, -3473983, -133824, 2373924, 10651154, -546673, -10965572, 315688, 224641,
   864574, 1344151, 1212954, -762514, 234213, -868823, -1597379, 4827102, 907582,
   -842063, -4951068, -1058279, 730852, 2046878, 545335, 482931, -971069, -1150960,
   470143, -624157, -157219, 389345, -340275, 427463, 646778, -68293, -263753, -678874,
   -361517, -294093, 202664, 2230532, 305465, -517958, -63042, 328231, -2279189]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site12_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients12) 0 5000 =
      184934185878 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site12_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients12) 5000 5000 =
      248166204 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site12_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients12) 10000 5000 =
      83037393 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site12_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients12) 15000 5000 =
      41406334 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site12_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients12 =
      44486724545156181531193 / 24003600120000000000000000 := by decide +kernel

theorem site12_energy :
    ‖hilbertOne - trial 100000000 coefficients12‖ ^ 2 ≤
      ((4492516950662884078611193 / 24003600120000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 184934185878 248166204 83037393 41406334
    (44486724545156181531193 / 24003600120000000000000000) _ site12_block0 site12_block1 site12_block2
    site12_block3 site12_covariance_tail
  decide +kernel

theorem site12_reflected :
    reflectedTest 100000000 coefficients12 (188 / 1000) 12 := by decide +kernel

theorem site12_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 12 := by
  apply section_positive_of_reflected_test 100000000 coefficients12 (188 / 1000) n 12
    hn _ (by decide) site12_reflected
  exact site12_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
