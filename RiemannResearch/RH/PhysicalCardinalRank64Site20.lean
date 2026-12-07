import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 20

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients20 : List ℤ :=
  [47688234, 33732764, -14677, 17194023, -13431155, 12220617, 1557448, -712430, -8083525,
   7427518, 748823, 4418058, -3911645, -4607950, -240447, 2076735, 63947, 1149328,
   -12598906, 9770432, -1175364, 2835031, -476150, 310290, -1206881, 98261, 293051,
   1187256, 2035893, 1328785, -104900, -1210720, -345552, -1244946, 302579, 830823,
   -342843, -1035131, 4653944, 750082, -3470603, 586175, -354955, 188722, -1121440,
   799694, -44878, -439643, 1076514, -473595, -187762, 301129, 62341, -511764, -171521,
   -245119, -499847, 335788, 2137044, 315526, -537806, -2162645, 198131, 131617]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site20_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients20) 0 5000 =
      54763298697 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site20_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients20) 5000 5000 =
      123900562 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site20_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients20) 10000 5000 =
      42378105 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site20_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients20) 15000 5000 =
      20693055 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site20_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients20 =
      14777253872346209869661 / 12001800060000000000000000 := by decide +kernel

theorem site20_energy :
    ‖hilbertOne - trial 100000000 coefficients20‖ ^ 2 ≤
      ((674279412684116635009661 / 12001800060000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 54763298697 123900562 42378105 20693055
    (14777253872346209869661 / 12001800060000000000000000) _ site20_block0 site20_block1 site20_block2
    site20_block3 site20_covariance_tail
  decide +kernel

theorem site20_reflected :
    reflectedTest 100000000 coefficients20 (57 / 1000) 20 := by decide +kernel

theorem site20_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 20 := by
  apply section_positive_of_reflected_test 100000000 coefficients20 (57 / 1000) n 20
    hn _ (by decide) site20_reflected
  exact site20_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
