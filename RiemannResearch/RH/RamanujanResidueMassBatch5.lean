import RiemannResearch.RH.RamanujanResidueMassBase

namespace RiemannResearch.RH.RamanujanResidueMass.Certificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem headBatch_5 : headBatch 5 = 1929282 := by decide +kernel

end RiemannResearch.RH.RamanujanResidueMass.Certificate
