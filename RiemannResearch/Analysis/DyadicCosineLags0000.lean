import RiemannResearch.Analysis.DyadicCosineScore
import RiemannResearch.Analysis.DyadicCosineVector
import Mathlib.Tactic

/-!
# Radius-two integer score for lags 0 through 279
-/

noncomputable section
namespace RiemannResearch.Analysis.CosineCertificate

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
-- The kernel evaluates 280 shifted dot products with a 1680-entry vector.
theorem lags0 : sectionScore 96 (10^13) taps 0 280 =
    1460832650813576147766548601103 := by
  decide +kernel

end RiemannResearch.Analysis.CosineCertificate
