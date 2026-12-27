# Signed Gauss energy and the corrected level-72 test

[Derivations and scope](Analysis/DirichletTernaryTest.md) · TP-02 and TP-06

## Established finite and analytic statements

* [GaussSignedProjection](Analysis/GaussSignedProjection.lean) proves the cubic identity from the square-zero partial isometry equations, idempotence and mutual annihilation of the two projections, their orthogonality and the energy identity under symmetry.
* [TernarySignedEnergy](Analysis/TernarySignedEnergy.lean) proves the signed and polarized squares, their sharp floor, the exact identities for the project window in `window_gap` and `window_pair`, and weighted lower bounds. The `Window` type is a finite set without repeats. The arbitrary packet version accepts summed multiplicities.
* [TernaryPairReadout](Analysis/TernaryPairReadout.lean) proves the character inversion and phase cancellation in `exact_pair`. [TernaryTwinCriterion](Analysis/TernaryTwinCriterion.lean) sums over eligible sites with endpoints through 2X+2.
* [DirichletContourReadout](Analysis/DirichletContourReadout.lean) proves `exact_contour`, `sharp_succ` and `all_sites`. Under full Dirichlet GRH the signed contour differences recover the twisted von Mangoldt weights. The cumulative readings include the vertical integral, principal pole and all zeros in the supplied exhaustion with analytic multiplicity.
* [DirichletTernaryTest](Analysis/DirichletTernaryTest.lean) proves `clean_eq`, `exact_total`, `signed_nonneg`, `strict_iff` and `level72`. The last identity holds for every integer X ≥ 72 under Dirichlet GRH using the triple 1,25,49 and the stated perfect-power filter. `finite_limit` and `half_test` give convergence and the eventual threshold 1/2 at each fixed X for the finite rectangles with vertical correction. There is no extra signed hypothesis in these identities.
* [SignedWheelEnergy](Analysis/SignedWheelEnergy.lean) proves the finite sum over units, including translation cancellation at square levels, `square_energy`, `square_positive` and `square_excess`. A positive weight at frequencies ±1 gives a strictly positive score even without a pair of larger frequencies at distance two.
* [PolynomialWheelTest](Analysis/PolynomialWheelTest.lean) proves `energy` for h = (12X)² from equations on active even characters only. It proves `contour_energy` under full Dirichlet GRH at every integer X ≥ 12 for the sum of the corrected readings. Both scores equal the number of twin starts in (X, 2X].

## Conditional research reduction

`DirichletTernaryTest.cofinal` requires strict positivity on arbitrarily large blocks. **Open.** Supply this strict inequality independently. The original fixed-height one-sided correlation also remains open. Neither a lower bound of zero nor the energy of the trivial-zero term discharges it.

The analytic zero-only applications in §§3–4 are paper proofs. The smooth weight in §4 cancels the trivial-zero integral before summing. The individual dyadic projection norms are evaluated on paper. The finite operator lemmas do not formalize the CRT multiplicities, the entire explicit formula after shifting left of every trivial zero, or the uniform truncation estimates.
