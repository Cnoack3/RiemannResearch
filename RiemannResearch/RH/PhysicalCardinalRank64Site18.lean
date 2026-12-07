import RiemannResearch.RH.PhysicalCardinalRank64Blocks

/-!
# Reflected residue witness at physical site 18

The integer coefficients use conductors 2 through 65 in ascending order.
Each head block, the covariance-tail enclosure, and the strict sign test are exact.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
open ResidueCeiling

def coefficients18 : List ℤ :=
  [46305422, 31513651, 3373814, 17360483, -13721444, 13043705, -778177, -1787044, -4356671,
   6192422, -128149, 4551063, -4808335, -4936252, 275339, 1025155, -14097792, 16697701,
   863520, -2890476, -1386213, 2553380, 572480, 58519, -1251647, 216512, -84977,
   1304954, 2436396, 923485, -607342, -857053, -199852, -1283700, 5543007, 1002648,
   -6000045, -565918, -569309, 655177, 1583785, 485213, -599589, 1100442, -1007357,
   174166, -496833, 25353, -138459, 13211, -173220, 610966, 2562069, -631716, 97658,
   -2809070, -370013, 496487, -639751, 405499, -529544, 619814, 326638, -393134]

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site18_block0 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients18) 0 5000 =
      62402337683 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site18_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients18) 5000 5000 =
      156846316 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site18_block2 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients18) 10000 5000 =
      52102889 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site18_block3 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients18) 15000 5000 =
      25394463 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site18_covariance_tail :
    covarianceTailBound 100000000 20000 coefficients18 =
      16570295869847774378311 / 10668266720000000000000000 := by decide +kernel

theorem site18_energy :
    ‖hilbertOne - trial 100000000 coefficients18‖ ^ 2 ≤
      ((684795118977965713098311 / 10668266720000000000000000 : ℚ) : ℝ) := by
  apply energy_of_four_blocks _ 62402337683 156846316 52102889 25394463
    (16570295869847774378311 / 10668266720000000000000000) _ site18_block0 site18_block1 site18_block2
    site18_block3 site18_covariance_tail
  decide +kernel

theorem site18_reflected :
    reflectedTest 100000000 coefficients18 (65 / 1000) 18 := by decide +kernel

theorem site18_positive (n : ℕ) (hn : 64 ≤ n + 1) : 0 < sectionCoordinate (n + 1) 18 := by
  apply section_positive_of_reflected_test 100000000 coefficients18 (65 / 1000) n 18
    hn _ (by decide) site18_reflected
  exact site18_energy.trans (Rat.cast_le.mpr (by decide +kernel))

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal.Rank64
