import RiemannResearch.RH.PhysicalCardinalRank192Site32Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192Site32
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site32_covariance_tail :
    covarianceTailBound 100000000 160000 coefficients32 =
      203798246544306107632133 / 227559822240000000000000000 := by decide +kernel

end PhysicalCardinal.Rank192Site32
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
