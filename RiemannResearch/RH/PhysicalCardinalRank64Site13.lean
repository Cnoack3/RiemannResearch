import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 13

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients13 : List ℤ :=
  [52873763, 33147813, -3404809, 22247445, -18599636, 14744689, 2201629, -152846,
   -10474988, 3797995, -255589, -25597729, 21801557, -2369283, 1274320, 4301882,
   1749433, 2868873, 1749240, -2699439, -840943, 1674350, 860418, -665101, 9186853,
   188594, -9730265, 1554210, 2689988, 1192492, -400277, -512507, -1018206, -2939676,
   467362, 992976, -1248347, 4347310, -692378, 923860, -3044059, 399155, -56263,
   -275898, -267072, 610682, -49173, -1223750, 698066, -899476, 107891, 653536, -205887,
   -355876, 122164, -226564, -621231, 280719, -668033, 238919, -541923, -158200,
   -153370, 1362032]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site13_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients13) 0 5000 =
      193381890033 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site13_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients13) 5000 5000 =
      217003703 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site13_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients13) 10000 5000 =
      71535354 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site13_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients13) 15000 5000 =
      36657667 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site13_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients13 =
      52206557660844924549671 / 32004800160000000000000000 := by decide +kernel

theorem site13_energy :
    ‖hilbertOne - trial 100000000 coefficients13‖ ^ 2 ≤
      ((6251763158894412405669671 / 32004800160000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 193381890033 217003703 71535354 36657667
    (52206557660844924549671 / 32004800160000000000000000) _ site13_block0 site13_block1 site13_block2
    site13_block3 site13_covariance_tail
  decide +kernel

theorem site13_reflected :
    reflectedTest 100000000 coefficients13 (196 / 1000) 13 := by decide +kernel

theorem site13_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 13 := by
  apply section_positive_of_reflected_test 100000000 coefficients13 (196 / 1000) n 13
    hn _ (by decide) site13_reflected
  exact site13_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
