import RiemannResearch.RH.PhysicalCardinalRank104Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank104
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site27_covariance_tail :
    covarianceTailBound 100000000 40000 coefficients27 =
      36322868970886720939447 / 32002400040000000000000000 := by decide +kernel

end PhysicalCardinal.Rank104
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
