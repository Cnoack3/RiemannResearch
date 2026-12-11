import RiemannResearch.RH.PhysicalCardinalRank192Site29Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192Site29
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site29_block31 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients29) 155000 5000 =
      404418 := by decide +kernel

end PhysicalCardinal.Rank192Site29
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
