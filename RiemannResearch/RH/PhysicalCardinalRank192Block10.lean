import RiemannResearch.RH.PhysicalCardinalRank192Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site28_block10 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients28) 100000 10000 =
      1770502 := by decide +kernel

end PhysicalCardinal.Rank192
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
