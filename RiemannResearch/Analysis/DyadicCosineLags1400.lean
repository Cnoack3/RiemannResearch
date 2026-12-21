import RiemannResearch.Analysis.DyadicCosineScore
import RiemannResearch.Analysis.DyadicCosineVector
import Mathlib.Tactic

/-!
# Radius-two integer score for lags 1400 through 1679
-/

noncomputable section
namespace RiemannResearch.Analysis.CosineCertificate

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
-- The kernel evaluates 280 shifted dot products with a 1680-entry vector.
theorem lags1400 : sectionScore 96 (10^13) taps 1400 280 =
    -38769904343264285688 := by
  decide +kernel

end RiemannResearch.Analysis.CosineCertificate
