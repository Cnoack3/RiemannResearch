# Prime sums and Gaussian excess at time one

See [the argument and normalization](PRIME_MULTIPLICITY.md).
Namespace `RiemannResearch.Analysis.PrimeMultiplicity`.

## Established identities and bounds

[PrimeMultiplicity.lean](Analysis/PrimeMultiplicity.lean) uses the repository's
real logarithmic derivative formula and Mathlib's von Mangoldt series.
`prime_summable` proves convergence in the region used.
Under RH, `prime_sum` and `row_sum` evaluate the actual prime-power series
and its divided differences over the actual zeros. `mult_le_row` and
`nearby_floor` retain the full multiplicity at a center and a lower bound
near a multiple zero. `row_limit` recovers the mass of a single ordinate.

[PrimeGaussianExcess.lean](Analysis/PrimeGaussianExcess.lean) defines the
positive-height energy without a factor of two. `energy_summable` proves
summability under RH. `prime_bound` gives the upper bound from a finite
simple range, and `cover_bound` replaces that premise by prime-series
inequalities covering the range. The specialization with H = 0, n = 0,
b = 2 uses no finite simple-zero input.

## Conditional research reduction

Under RH, `below_two_iff`, `energy_iff` and `prime_iff_energy` identify
global simplicity, a prime-side upper test at each real height, and
nonpositive Gaussian excess. ERH is not required for these implications.

## Open obligations and external inputs

* **Open.** For each real y exhibit some n for which the prime row
  at y is strictly below two. An alternative is the compact mesh
  inequality in Section 4 of the note for unbounded height cutoffs.
* The external Platt–Trudgian finite verification and the numerical estimate
  using it in Section 2 are paper inputs. No tabulated zeros enter Lean.
* The ordinary-prime truncation, prime-square correction, and compact mesh
  equivalence in Sections 3–4 are on paper. Section 5 gives a separate paper derivation
  of the exact double-pole residual and fixed-window criterion. The formal
  cover estimate uses the absolutely convergent von Mangoldt series.
