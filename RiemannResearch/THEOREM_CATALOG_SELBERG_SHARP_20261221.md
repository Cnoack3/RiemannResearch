# Prime-pair and Selberg tests for the sharp Cramér bound

See [the paper argument](SELBERG_SHARP.md) and
[the source](Analysis/SelbergSharp.lean). The namespace is
`RiemannResearch.Analysis.SelbergSharp`. The source adapts the user's earlier
`SharpUpper_Direct.lean` to the square-corrected prime-counting function.

## Established finite and abstract results

* `two_scale` eliminates the constant term of the quadratic main term exactly.
* `uniform_return` gives a bounded simultaneous return time for all vectors on
  each fixed finite torus, without independence.
* `cap_transfer` and `upper_iff_mass` identify the upper threshold given a
  nonnegative summable cosine expansion with uniform tail approximation.
* `Rare.dilation` proves the finite union bound from zero lower density of
  exceptional indices to control on arbitrarily long rows of multiples.

## Conditional research reductions

* `simple_iff_sharp` and `repeated_zero_cost` concern actual analytic orders
  and the actual integral with theta, under RH and the two analytic identities.
* `sharp_transfer`, `simple_iff_selberg`, `simple_iff_dilations`, and
  `simple_of_rare` use the Selberg coefficient expansion.
* `pair_threshold`, `sharp_iff_pairs`, `simple_iff_pairs`,
  `sharp_iff_pair_dilations` and `sharp_of_rare_pairs` use the expansion
  for distinct prime pairs. The transfer from the pair estimate to
  `SharpUpper` needs the mean-square and pair-expansion inputs alone.

## Open obligations

* Open in Lean: RH is assumed. `ProductIdentity` and `CramerIdentity`
  use the completed product and the published Parseval theorem on paper.
* Open in Lean: `SelbergExpansion` and `PairExpansion` are derived by
  Mellin inversion in the note.
* Open mathematically: establish `DilationCap statistic 0` independently,
  or `DilationCap pairStatistic baseline`. Either corresponding `Rare`
  estimate suffices. The results here establish neither estimate.
