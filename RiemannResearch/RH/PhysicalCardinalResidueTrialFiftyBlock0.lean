import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyData

namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 60000000 in
theorem fifty_ceiling_block_0 :
    ceilingBlock 10000 (errorNumerator 10000 fiftyCoefficients) 0 10000 = 12514276581 := by
  decide +kernel

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal
