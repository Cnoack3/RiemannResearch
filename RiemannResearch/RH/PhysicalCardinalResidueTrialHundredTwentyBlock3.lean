import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyData

namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem hundredTwenty_ceiling_block_3 :
    ceilingBlock 10000 (errorNumerator 100000 hundredTwentyCoefficients) 30000 10000 =
      247260723 := by
  decide +kernel

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal
