import RiemannResearch.RH.PhysicalCardinalRank192Site30Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192Site30
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site30_block6 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients30) 30000 5000 =
      10045180 := by decide +kernel

end PhysicalCardinal.Rank192Site30
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
