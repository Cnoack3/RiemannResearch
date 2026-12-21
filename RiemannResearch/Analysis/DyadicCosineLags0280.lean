import RiemannResearch.Analysis.DyadicCosineScore
import RiemannResearch.Analysis.DyadicCosineVector
import Mathlib.Tactic

/-!
# Radius-two integer score for lags 280 through 559
-/

noncomputable section
namespace RiemannResearch.Analysis.CosineCertificate

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
-- The kernel evaluates 280 shifted dot products with a 1680-entry vector.
theorem lags280 : sectionScore 96 (10^13) taps 280 280 =
    -155174775981621744610 := by
  decide +kernel

end RiemannResearch.Analysis.CosineCertificate
