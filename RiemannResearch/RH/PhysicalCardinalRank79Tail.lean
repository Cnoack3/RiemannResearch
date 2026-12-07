import RiemannResearch.RH.PhysicalCardinalRank79Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank79
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
-- The kernel sums both ordered conductor-pair expressions for this tail.
theorem site26_covariance_tail :
    covarianceTailBound 100000000 40000 coefficients26 =
      8753689621505304495947 / 16001200020000000000000000 := by decide +kernel

end PhysicalCardinal.Rank79
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
