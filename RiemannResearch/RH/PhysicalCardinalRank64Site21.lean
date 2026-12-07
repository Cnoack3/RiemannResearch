import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 21

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients21 : List ℤ :=
  [49157462, 30613431, 735178, 17416812, -10968697, 8893934, 2197702, 706293, -8677339,
   7537289, -268544, 4876675, -3473415, -3506376, -705427, 2590206, -1207442, 2451931,
   -50323, -12834989, 7460179, 3163217, 56893, -171760, -1210554, 64988, 46973, 1465290,
   1909366, 1164722, 380278, -2032242, -759452, -198961, 281295, 986708, -968141,
   -867601, 104, 688780, 4763770, 689065, -3938711, 127812, -1162881, 456131, -209920,
   505158, 353152, -548460, 65425, 867813, 204854, -1117383, -60091, -364480, -523437,
   401066, -105189, 276905, -626203, 1902021, -165820, -1057944]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site21_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients21) 0 5000 =
      39315629605 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site21_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients21) 5000 5000 =
      116792750 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site21_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients21) 10000 5000 =
      36059248 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site21_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients21) 15000 5000 =
      18738419 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site21_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients21 =
      44358263845465795154893 / 32004800160000000000000000 := by decide +kernel

theorem site21_energy :
    ‖hilbertOne - trial 100000000 coefficients21‖ ^ 2 ≤
      ((1308138849523526598674893 / 32004800160000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 39315629605 116792750 36059248 18738419
    (44358263845465795154893 / 32004800160000000000000000) _ site21_block0 site21_block1 site21_block2
    site21_block3 site21_covariance_tail
  decide +kernel

theorem site21_reflected :
    reflectedTest 100000000 coefficients21 (41 / 1000) 21 := by decide +kernel

theorem site21_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 21 := by
  apply section_positive_of_reflected_test 100000000 coefficients21 (41 / 1000) n 21
    hn _ (by decide) site21_reflected
  exact site21_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
