# Fixed-width Poisson tests

[Lean source](Analysis/FixedWidthPoisson.lean) in
`RiemannResearch.Analysis.UnitProbe`. Boundary lemmas sit in `Weighted`
and the approximation and limit theorems sit in `FixedWidth`. The kernel is
$K_a(t)=a/(a^2+t^2)$. The coordinate at a rational $0<q<1$ is
$U_q=\exp(-\eta(K_1(q-\cdot))/\pi)$.

## Unconditional results

* `Weighted.den_shift` and `Weighted.boundary_shift` translate the compact
  chart to any real anchor $b$. The scaled limit is
  $(1+(b-u)^2)\nu(\{u\})$. `Weighted.boundary_multiplicity` identifies it
  with the sum of the masses of all labels at $u$, allowing escaped mass.
* `summable_from_anchor` transfers a finite anchor sum to every positive-width
  probe. `uniform_polynomial` gives one real multivariate polynomial for all
  countable configurations with masses at least one and finite anchor sum
  at $1/2$. The common error bound is strictly less than the tolerance.
* `polynomialMean_eq` expands the average over the finite support of the
  polynomial. Each exponent vector gives one integer-weighted joint test.
  `finite_transfer` bounds the difference between two Laplace functionals
  by twice the tolerance plus the sum of the absolute coefficient times
  the corresponding absolute difference of tests. `limit_of_moments` then
  transfers convergence from all these integer tests to every probe for
  arbitrary families of clouds with eventually finite probe sums.
* `product_recovers` realizes every product on a finite set of distinct
  rational centers as one Poisson probe, including the empty product.

## Conditional research reductions

* `unit_iff_joint` identifies the unit and full joint limits under RH for
  any reference probability law with almost surely finite probe sums.
* `reciprocal_uniform` supplies a single cutoff under RH for every finite
  index set, center map and nonnegative weight function. The index type
  may vary as well. This compares the two transforms at the same height.
* `reciprocal_iff_joint` specializes the equivalence to reciprocal readings
  and the ordinary sine law. `fixed_width_sine_palm` gives the full joint
  limit, rational finite-union avoidance, the first right Palm gap law
  and its survival probabilities for every threshold $s\ge 0$.

**Open inputs.** RH is a hypothesis of the arithmetic reductions. To infer
the sine and Palm conclusions one still needs convergence of the actual
height transforms for every fixed finite set to the ordinary sine target.
The two equivalent forms of this input are `UnitLimit ordinarySine` and
`ReciprocalUnitLimit ordinarySine`. The uniform comparison by itself gives
no convergence to that target.

## One-sided dyadic blocks and the arithmetic sum on page 12

The namespace is `RiemannResearch.Analysis.UnitProbe.TwoPrime`. The source
for (A), (D) and (14)–(17) is *Fixed-width Poisson tests at the zeta zeros*,
1 January 2027. For a finite nonempty set of centers, the law is the law of
the product of the unit readings. The phase is $v(x)=\log((3/2)(1+x/16))$.

* [TwoPrimeArithmetic](Analysis/TwoPrimeArithmetic.lean) defines the ordered
  pair sum, the small fractional powers, the binomial and Chebyshev coefficients,
  the two prime-power moduli and the sine correction. `pairSum_sieve` is exact.
* [TwoPrimeMellinLaw](Analysis/TwoPrimeMellinLaw.lean) proves separation
  of probability laws for this phase. Under RH, `vSmall` shows that
  exponentially small samples of a nonzero law difference have density zero.
* [TwoPrimeMellinGaussian](Analysis/TwoPrimeMellinGaussian.lean) proves
  `vSigned` under RH. This is uniform signed Gaussian cancellation.
* [TwoPrimeMellinBlocks](Analysis/TwoPrimeMellinBlocks.lean) transfers
  estimates on $[R,2R]$ to a Gaussian centered at $3R/2$. In `positiveSum`
  the height limsup precedes taking the positive part and summing labels.
* [TwoPrimeUnitLimit](Analysis/TwoPrimeUnitLimit.lean) proves
  `ordinate_iff_unit` under RH alone for the actual cosine samples.
  `block_alternative` gives a fixed set of centers witnessing failure on
  all sufficiently large blocks at each exponential rate if the limit fails.
  `Page12D` uses the arithmetic sum, with both orders of each distinct pair.

### Conditional research reduction

`page12_reduction` proves the equivalence with `UnitLimit ordinarySine`
given RH and the following three estimates. `approximation_of_three`
combines them with the explicit coefficient loss to give the comparison
used in `page12_iff_unit` and `page12_joint`.

* **Open in Lean** — `UnrestrictedLimit` for the signed unrestricted sum (14).
* **Open in Lean** — `ExpansionBound` for the explicit finite approximants (15).
* **Open in Lean** — `DiscardBound` for the two discarded congruence classes (16).
* **Open on paper and in Lean** — `Page12D` itself under RH and Dirichlet GRH.
  Signed cancellation alone gives no bound of the required kind on positive parts.
