# Prime-power tests for excess multiplicity, 2026-12-21

Module [Analysis/PrimePowerTrace.lean](Analysis/PrimePowerTrace.lean) in
`RiemannResearch.Analysis.PrimePowerTrace`. See
[the derivation and limits](PRIME_POWER_TRACE.md).

| Declarations | Content and hypotheses |
| --- | --- |
| `copy_mass`, `copy_energy`, `copy_excess` | One copy, an ordered pair, or an ordered pair of different copies, summed at a fixed zero. No restriction on the multiplicity. |
| `frequency_replace`, `triple_collision` | A constant change to a numerator preserves limiting frequency when the denominator diverges. Three simple weights can be merged into a triple of equal total mass with positive excess. The comparison does not assert a triple zero of zeta. |
| `parseval`, `overlap_nonneg`, `overlap_zero`, `overlap_le` | Finite prime-power phase overlap as a sum of squares in the unit interval, equal to one at zero. |
| `product`, `smoothed`, `peak_sum`, `mixed_sum` | The linear identity `Explicit` yields the baseline and both smoothed expansions. |
| `peak_diagonal`, `mixed_diagonal` | Lower bounds at any nonzero step using `Explicit`. |
| `peak_upper`, `coarse_trace` | Coarse upper bounds from `Explicit`, the latter for steps at least 1/2 given the baseline is at most 1/20. |
| `finite_energy_le`, `simple_of_trace`, `simple_of_peak`, `vanishing` | With `Explicit`, the trace bound controls every finite energy sum. With RH, either arithmetic bound at arbitrarily small steps implies simplicity and zero total excess. |

**Open.** Prove `TraceCap` or `PeakCap` independently. The linear explicit
formula is derived on paper and is a hypothesis in Lean. No ERH, simplicity
assumption, mean-square identity or pair correlation input occurs in the
two simplicity implications.
