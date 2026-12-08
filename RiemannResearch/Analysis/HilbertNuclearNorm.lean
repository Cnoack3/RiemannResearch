import RiemannResearch.Analysis.NuclearSynthesis
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Nuclear norm on a complex Hilbert space

We take the infimum over summable rank-one representations in operator norm,
with value infinity when there is none. On Hilbert space this is the trace
norm. See C. Kubrusly, *Trace-Class and Nuclear Operators*, Theorem 6.1,
https://doi.org/10.1515/conop-2022-0127, for the equivalence with singular
values. The operator-norm bound follows directly from the definition.
-/

noncomputable section
open Filter
open scoped Topology ENNReal BigOperators
namespace RiemannResearch.Analysis.HilbertNuclear
open SquareSummableSynthesis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The extended nuclear norm includes all absolutely summable rank-one representations. -/
def traceNorm (D : H →L[ℂ] H) : ℝ≥0∞ :=
  iInf fun a : ℕ → H => iInf fun b : ℕ → H =>
    iInf fun _ : Summable (fun j => ‖a j‖ * ‖b j‖) =>
      iInf fun _ : HasSum (fun j => rankOne (a j) (b j)) D =>
        ENNReal.ofReal (∑' j, ‖a j‖ * ‖b j‖)

theorem opNorm_le_traceNorm (D : H →L[ℂ] H) : ENNReal.ofReal ‖D‖ ≤ traceNorm D := by
  unfold traceNorm
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hs => le_iInf fun rep => ?_
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto_of_tendsto' ((continuous_norm.tendsto D).comp rep) hs.hasSum
  intro s
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => rankOne_norm_le (a j) (b j))

end RiemannResearch.Analysis.HilbertNuclear
