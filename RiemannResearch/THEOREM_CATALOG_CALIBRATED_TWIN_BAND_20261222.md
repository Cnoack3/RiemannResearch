# Calibrated prime minors, summatory jumps and twin windows

[CalibratedMultiplicity](Analysis/CalibratedMultiplicity.lean) and
[CalibratedTwins](Analysis/CalibratedTwins.lean) formalize reductions from
the user-provided *Prime Bands and Zeta Multiplicity*, pp. 2–4, with the
two-prime test from [PrimeParetoInversion](Analysis/PrimeParetoInversion.lean).

- Established identities and equivalences. Under RH, `psi_minor_sum` writes the
  logarithmic-derivative explicit formula at width a > 1/2 using jumps of the
  summatory function. `row_minor_sum` is the product version. On actual zero
  occurrences, `energy_limit` takes the scale to zero at fixed height. By
  `cofinal_iff`, a strict bound below N(T)+2 cofinally is equivalent to RH
  and global simplicity. Under RH, `row_iff_energy` equates this test with the
  pointwise von Mangoldt row bound.
- Established finite identities. `tested_eq` isolates a summatory jump by
  logarithmic interpolation. `signed_error` keeps both linear errors and the
  mixed product. `mixed_split` partitions the signed band sum by the calibrated
  loss. `mixed_limit` recovers the score at fixed window. `power_bound` and
  `finite_test` give a finite certificate with an explicit variation cost.
  `ordinary_primes` needs no hypothesis.
- Conditional research reductions. `band_iff` and `mixed_iff` require
  `Covers` and `BandControl`. The former retains every twin start in the
  dyadic interval and excludes small starts. The latter requires the tested
  identity and quantitative control of the omitted terms. `common_iff`
  compares two cofinal threshold tests under RH.
- The actual sieved starts satisfy `sites_covers` and `sites_card`. The
  reduction `sites_iff` needs only `JumpEstimate`, a uniform 1/(8X) bound
  after division by log n. Under RH and eventual positive heights,
  `joint_iff` combines that reduction with the pointwise simplicity test
  and a finite-degree signed certificate. Open in Lean for the paper’s transform and
  height. Justify the tested explicit formula and bound
  the omitted frequencies and background. The logarithmic-derivative formula
  in `psi_minor_sum` does not by itself justify this band truncation.
- Open. Obtain the strict cofinal lower bound for the signed twin score
  independently of twins, and the sharp upper bound for all multiplicities
  independently of simplicity. No implication from GRH or ERH to either
  inequality is asserted.
