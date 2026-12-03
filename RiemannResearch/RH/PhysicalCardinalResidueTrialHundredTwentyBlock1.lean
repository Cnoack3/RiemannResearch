import RiemannResearch.RH.PhysicalCardinalResidueTrialHundredTwentyData

namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem hundredTwenty_ceiling_block_1 :
    ceilingBlock 10000 (errorNumerator 100000 hundredTwentyCoefficients) 10000 10000 =
      1514524654 := by
  decide +kernel

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal
