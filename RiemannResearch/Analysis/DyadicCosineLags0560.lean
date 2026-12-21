import RiemannResearch.Analysis.DyadicCosineScore
import RiemannResearch.Analysis.DyadicCosineVector
import Mathlib.Tactic

/-!
# Radius-two integer score for lags 560 through 839
-/

noncomputable section
namespace RiemannResearch.Analysis.CosineCertificate

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
-- The kernel evaluates 280 shifted dot products with a 1680-entry vector.
theorem lags560 : sectionScore 96 (10^13) taps 560 280 =
    -272213865801985632810 := by
  decide +kernel

end RiemannResearch.Analysis.CosineCertificate
