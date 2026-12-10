import RiemannResearch.RH.PhysicalCardinalRank192Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site28_covariance_tail :
    covarianceTailBound 100000000 160000 coefficients28 =
      880266561350378161093037 / 1024019200080000000000000000 := by decide +kernel

end PhysicalCardinal.Rank192
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
