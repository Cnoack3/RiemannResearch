import RiemannResearch.RH.PhysicalCardinalResidueTrialFiftyData

/-!
# Data for a rank-120 reflected residue certificate

Source: constrained rational residue search requested by Christian Noack,
December 2026. Floating-point optimization was used only to locate the integer
vector. The application modules check every arithmetic claim exactly.
-/

noncomputable section
namespace RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
namespace PhysicalCardinal

open CoefficientStabilization RamanujanCanonicalOptimizer PacketGramBoundary ResidueCeiling

def hundredTwentyCoefficients : List ℤ :=
  [47457, 31063, 2215, 16573, -11120, 10293, 414, 94, -5947, 6002, -435,
    4299, -3437, -3778, -969, 3497, -580, 3054, -698, -3792, 21, 2033, 232,
    -12, -1224, 92, -106, 1227, 1415, 1211, 232, -1133, -1051, -888, 160,
    792, -860, -716, 159, 707, 1186, 656, -574, -79, -363, 487, 59, 27, -22,
    -516, -123, 387, 67, -419, -126, -456, -273, 310, 221, 267, -279, 208,
    63, -222, 34, 187, -55, -167, 211, 190, -53, 173, -99, 3, -62, -193,
    139, 223, 63, -30, -107, 161, 46, -206, -176, -131, -65, 129, 73, -110,
    -164, -199, -165, -159, -12, 129, 42, 31, 59, 122, 110, 132, 57, 150,
    -12, 57, -7, 60, -24, -58, 64, 131, 90, -30, -14, -35, -104, -129, -97,
    -117]

end PhysicalCardinal
end RiemannResearch.RH.Pareto.PrimePowerSchur.CenteredMeanSnake.DigammaSection
