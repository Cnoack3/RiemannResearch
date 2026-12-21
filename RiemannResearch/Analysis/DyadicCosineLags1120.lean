import RiemannResearch.Analysis.DyadicCosineScore
import RiemannResearch.Analysis.DyadicCosineVector
import Mathlib.Tactic

/-!
# Radius-two integer score for lags 1120 through 1399
-/

noncomputable section
namespace RiemannResearch.Analysis.CosineCertificate

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
-- The kernel evaluates 280 shifted dot products with a 1680-entry vector.
theorem lags1120 : sectionScore 96 (10^13) taps 1120 280 =
    -187858469034965680450 := by
  decide +kernel

end RiemannResearch.Analysis.CosineCertificate
