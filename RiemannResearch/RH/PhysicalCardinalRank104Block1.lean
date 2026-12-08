import RiemannResearch.RH.PhysicalCardinalRank104Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank104
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site27_block1 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients27) 10000 10000 =
      48386997 := by decide +kernel

end PhysicalCardinal.Rank104
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
