import RiemannResearch.Analysis.SparsePrimeOriginBrownian

/-! Axiom checks for the separate weak-limit and Brownian-mean implications.
The core RH tests do not import these transfer results. -/

open RiemannResearch.Analysis.PrimePhasePassage.SharedArray

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.modified_three_tendsto_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SparseCells.modified_three_tendsto_diagonal

/-- info: 'RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.centeredOrigin_limit_iff_RH_of_brownian_mean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SparseCells.centeredOrigin_limit_iff_RH_of_brownian_mean
