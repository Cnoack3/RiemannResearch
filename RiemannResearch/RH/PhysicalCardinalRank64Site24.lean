import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 24

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients24 : List ℤ :=
  [47538809, 30683948, 2249206, 17515531, -11493188, 10750249, -1282581, 1944014, -6060416,
   5465657, -2136751, 5977679, -3094182, -4211455, 802848, 2978088, -1163046, 2703637,
   -491917, -2556163, -2122055, 1375380, -6680136, 6966586, -1207387, -31946, -228048,
   1366999, 1669839, 1340964, -636439, -614127, -728401, -1079782, 1628769, 561115,
   -1255162, -1143614, 404740, 597036, 979904, 429860, 136557, -246636, -554540, 425089,
   2810392, 43174, -2742476, -348060, -142238, 675633, 90626, -542915, 253143, -383524,
   -622999, 272745, 595280, 331330, -739591, -180820, 355080, -64610]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site24_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients24) 0 5000 =
      27558974643 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site24_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients24) 5000 5000 =
      79163811 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site24_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients24) 10000 5000 =
      26763088 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site24_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients24) 15000 5000 =
      13062372 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site24_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients24 =
      7697237745388866642029 / 8001200040000000000000000 := by decide +kernel

theorem site24_energy :
    ‖hilbertOne - trial 100000000 coefficients24‖ ^ 2 ≤
      ((229154163721204223202029 / 8001200040000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 27558974643 79163811 26763088 13062372
    (7697237745388866642029 / 8001200040000000000000000) _ site24_block0 site24_block1 site24_block2
    site24_block3 site24_covariance_tail
  decide +kernel

theorem site24_reflected :
    reflectedTest 100000000 coefficients24 (29 / 1000) 24 := by decide +kernel

theorem site24_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 24 := by
  apply section_positive_of_reflected_test 100000000 coefficients24 (29 / 1000) n 24
    hn _ (by decide) site24_reflected
  exact site24_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
