import RiemannResearch.RH.PhysicalCardinalRank79Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank79
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
-- The kernel computes 10,000 rational head ceilings in this block.
theorem site26_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients26) 10000 10000 =
      50102687 := by decide +kernel

end PhysicalCardinal.Rank79
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
