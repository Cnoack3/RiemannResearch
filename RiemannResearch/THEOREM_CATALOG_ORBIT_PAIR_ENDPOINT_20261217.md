# Compact Orbit · Global pairs and empirical discrepancy

[OrbitPairFourierEndpoint](Analysis/OrbitPairFourierEndpoint.lean) defines
the centered, ordered, distinct-copy reading at all real frequencies.
`orbitPair_eq` subtracts the diagonal explicitly. `orbitPair_limit` and
`finite_orbit_pairs` are unconditional. `orbitPair_norm` and
`square_weight_tail` supply the majorant and tail change of variables
in `orbit_pairs_of_square_tail`. That series theorem uses the proved slope-one Selberg theorem and
a lower separation condition at nonzero active frequencies. It is a
global Fourier statement, with no microscopic PCC conclusion.
`pairCoefficient_even`, `pairCoefficient_multiple`, `pairCoefficient_miss`
and `flat_pair_polynomial` identify the Poisson coefficients and flat case.

[FZPrimeMomentConstants](Analysis/FZPrimeMomentConstants.lean) evaluates
the two moments in `resonant_moments` and derives
`simultaneous_prime_discrepancy` for all three strict lower bounds past
one height threshold. These are unconditional. A strict lower envelope
does not provide a quantitative convergence rate.
