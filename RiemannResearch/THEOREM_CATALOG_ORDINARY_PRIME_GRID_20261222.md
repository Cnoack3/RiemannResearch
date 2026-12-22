# Sampling the ordinary-prime simplicity test

[Proofs and outstanding inequalities](ORDINARY_PRIME_GRID.md). Main namespace
`RiemannResearch.Analysis.PrimeMultiplicity`. Arithmetic tests are evaluated
on deterministic meshes with the end nodes included.

## Established bounds under RH

[PrimeGridMass.lean](Analysis/PrimeGridMass.lean) proves `mesh_cover`,
`grid_mass`, `row_exceptions_bound` and `mesh_floor`. For a fixed height
range the number of prime-series nodes at or above 3/2 is bounded
independently of the resolution. No simplicity or separation premise is
used. The bound still permits a positive count. `exceptions_bound` and
`repeated_hit` give the effect of a specified uniform approximation error.

## Conditional research reductions

[OrdinaryPrimeGrid.lean](Analysis/OrdinaryPrimeGrid.lean) defines the
finite ordinary-prime observation, `ordinary`, by linear divided differences
of the exponentially weighted sums. Given `OrdinaryTransfer` and RH,
`ordinary_count` bounds the exceptional count. `ordinary_energy` also
requires the open upper inequality. `overOne_bound` and
`simple_of_overOne` give an alternative sum of positive parts.

[PrimeGridTwoScale.lean](Analysis/PrimeGridTwoScale.lean) uses the namespace
`PrimeMultiplicity.TwoScale`. `signed_identity`, `loss_identity` and
`loss_floor` are finite. `statistic_limit` and `signed_iff` use the two
explicit limits in `Sampling`. The signed statistic combines a cubic
and a quadratic sum over the same mesh.

## Open obligations

* Open in Lean. Supply `OrdinaryTransfer` from the archimedean estimate
  and the prime-square and higher-power analysis in PRIME_MULTIPLICITY.md.
* Open in Lean. Supply both limits in `TwoScale.Sampling` from the
  Guinand–Weil formula and periodization. See Section 3 of the note.
* Open analytically. Derive the 3/2 upper test on arbitrarily late whole
  meshes for each fixed height, or the signed bound (7) independently.
  The count estimate alone does not do this.
* Sections 2 and 5 of the note are paper arguments. The character
  perturbation illustrates the limitations of error bounds and changes
  the prime weights.
