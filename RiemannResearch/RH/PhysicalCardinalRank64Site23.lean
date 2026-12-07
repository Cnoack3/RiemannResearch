import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 23

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients23 : List ℤ :=
  [47219653, 31438365, 2007798, 17147604, -10524343, 8909535, 1344389, 838255, -6299675,
   3918113, 672899, 4701753, -2446691, -4262674, 27966, 2685613, -989419, 2365770,
   20248, -2762029, -2200172, -6924951, 7964375, 709097, -1070339, 20895, -226956,
   1450749, 1594231, 1176204, -286588, -565439, -300146, -190577, -850360, 1034543,
   -575647, -783698, -352278, 866654, 731433, 454978, 165873, 46006, 2795870, 454727,
   -3447898, 219336, -46074, -466493, -161504, 665835, 309590, -249368, -333662,
   -176467, -317376, 397037, -476698, 344164, -603845, 238809, 247281, 39773]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site23_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients23) 0 5000 =
      34531397263 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site23_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients23) 5000 5000 =
      76207384 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site23_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients23) 10000 5000 =
      25572339 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site23_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients23) 15000 5000 =
      12496886 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site23_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients23 =
      1290018431345780049779 / 1627362720000000000000000 := by decide +kernel

theorem site23_energy :
    ‖hilbertOne - trial 100000000 coefficients23‖ ^ 2 ≤
      ((57671096499916631889779 / 1627362720000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 34531397263 76207384 25572339 12496886
    (1290018431345780049779 / 1627362720000000000000000) _ site23_block0 site23_block1 site23_block2
    site23_block3 site23_covariance_tail
  decide +kernel

theorem site23_reflected :
    reflectedTest 100000000 coefficients23 (36 / 1000) 23 := by decide +kernel

theorem site23_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 23 := by
  apply section_positive_of_reflected_test 100000000 coefficients23 (36 / 1000) n 23
    hn _ (by decide) site23_reflected
  exact site23_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
