import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyData

namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 60000000 in
theorem fifty_ceiling_block_6 :
    ceilingBlock 10000 (errorNumerator 10000 fiftyCoefficients) 60000 10000 = 580197 := by
  decide +kernel

end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection.PhysicalCardinal
