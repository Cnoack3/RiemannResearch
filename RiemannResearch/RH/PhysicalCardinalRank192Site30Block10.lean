import RiemannResearch.RH.PhysicalCardinalRank192Site30Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192Site30
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site30_block10 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients30) 50000 5000 =
      4569468 := by decide +kernel

end PhysicalCardinal.Rank192Site30
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
