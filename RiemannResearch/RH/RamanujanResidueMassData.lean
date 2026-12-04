import RiemannResearch.RH.RamanujanResidueMassBatch0
import RiemannResearch.RH.RamanujanResidueMassBatch1
import RiemannResearch.RH.RamanujanResidueMassBatch2
import RiemannResearch.RH.RamanujanResidueMassBatch3
import RiemannResearch.RH.RamanujanResidueMassBatch4
import RiemannResearch.RH.RamanujanResidueMassBatch5
import RiemannResearch.RH.RamanujanResidueMassBatch6
import RiemannResearch.RH.RamanujanResidueMassBatch7

/-!
# Integer head certificate for the conductor-124 Pareto trial

Each imported batch checks 4096 sites in its own Lean compilation. The
assembly uses the batch equalities to recover the full 32768-site sum.
-/

namespace RiemannResearch.RH.RamanujanResidueMass.Certificate

private theorem splitBatches (n : ℕ) :
    (∑ j ∈ Finset.range (n * 32), block j) =
      ∑ j ∈ Finset.range n, headBatch j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ headBatch n]
    simp only [headBatch]

private theorem sum_eight_batches (b : ℕ → ℕ)
    (h0 : b 0 = 10759694669)
    (h1 : b 1 = 28843217)
    (h2 : b 2 = 9754212)
    (h3 : b 3 = 4756283)
    (h4 : b 4 = 2913023)
    (h5 : b 5 = 1929282)
    (h6 : b 6 = 1370148)
    (h7 : b 7 = 1030538) :
    (∑ j ∈ Finset.range 8, b j) = 10810291372 := by
  rw [Finset.sum_range_succ b 7, h7, Finset.sum_range_succ b 6, h6,
    Finset.sum_range_succ b 5, h5, Finset.sum_range_succ b 4, h4,
    Finset.sum_range_succ b 3, h3, Finset.sum_range_succ b 2, h2,
    Finset.sum_range_succ b 1, h1, Finset.sum_range_succ b 0, h0,
    Finset.sum_range_zero] <;> decide

theorem head_units_total :
    (∑ j ∈ Finset.range 256, block j) = 10810291372 :=
  (splitBatches 8).trans (sum_eight_batches headBatch
    headBatch_0 headBatch_1 headBatch_2 headBatch_3 headBatch_4 headBatch_5
    headBatch_6 headBatch_7)

end RiemannResearch.RH.RamanujanResidueMass.Certificate
