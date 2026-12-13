import RiemannResearch.RH.PhysicalCardinalRank192Site32Data
import RiemannResearch.RH.RoundedResidueTrialEnergy

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal.Rank192Site32
open ResidueCeiling

set_option maxRecDepth 300000 in
set_option maxHeartbeats 150000000 in
theorem site32_block11 :
    roundedBlock 10000 (errorNumerator 100000000 coefficients32) 55000 5000 =
      3537839 := by decide +kernel

end PhysicalCardinal.Rank192Site32
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
