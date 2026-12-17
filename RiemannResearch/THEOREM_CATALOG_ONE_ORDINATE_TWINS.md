# One-ordinate tests for infinitely many twin primes

[OneOrdinateTwinCriterion.lean](Analysis/OneOrdinateTwinCriterion.lean) uses
`RiemannResearch.Analysis.OneOrdinate`. The block counts the first member
in $(x,2x]$ even when its partner lies beyond the right edge.

## Finite identity

For readings whose sites lie in the window, `moment_balance` gives
$M(x)-B(x)=E_+(x)-E_-(x)$. Here $M$ is the raw cosine moment and $B$
is the actual twin count. The sums `rowExcess` and `rowDeficit` take the
positive and negative parts of each prime row's error after summing
over labels. Missing partners remain in that error.

## Conditional research reductions

| Declaration | Sufficient input or equivalence |
|---|---|
| `unbounded_twins_of_margin` | An upper bound on the signed overcount and a strict crossing of that bound on the same arbitrarily large blocks suffice. |
| `unbounded_twins_of_row_surplus` | With sites in the window, $M(x)>E_+(x)$ on arbitrarily large blocks suffices. This allows a shrinking surplus and requires no zero-lag estimate. |
| `twins_iff_dyadic_threshold` | With sites in the window and $c_j-1<E_+-E_-\le c_j$ eventually at $x=2^j$, infinitely many twins are equivalent to $M(2^j)>c_j$ for arbitrarily large $j$. For $c_j=E_+$ the error condition reduces to $E_-<1$. |
| `unbounded_twins` | The normalized version uses both fields of `Estimates` and a fixed positive excursion of `scaledCos`. It applies the one-sided margin with half that gain times `scale`. |

**Open.** For the actual readings, prove an independent bound and a
strict crossing on arbitrarily large common blocks. The row error
contains the partner's prime indicator, so the identity alone gives
no frequency estimate. The two analytic limits in `Estimates` remain
hypotheses for the normalized criterion.
