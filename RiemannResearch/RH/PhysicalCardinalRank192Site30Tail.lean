import RiemannResearch.RH.PhysicalCardinalRank192Site30Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192Site30
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site30_covariance_tail :
    covarianceTailBound 100000000 160000 coefficients30 =
      35794379412536137577607 / 37926637040000000000000000 := by decide +kernel

end PhysicalCardinal.Rank192Site30
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
