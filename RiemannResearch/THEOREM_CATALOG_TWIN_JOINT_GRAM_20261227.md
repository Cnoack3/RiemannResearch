# Joint Gram test for twin primes

[Lean declarations](Analysis/TwinJointGram.lean) · Mixed TP-06 paper-4325

## Established finite results

In `RiemannResearch.Analysis.TwinJointGram`, `joint_identity` gives the exact
sum-of-squares remainder for an arbitrary real column on $(X,2X]$.
The diagonal energies and the mixed inner products with that column give
a lower bound for twice the off-diagonal entry by `entry_pos`.
The bound is attained at the sum of the two masks by `optimal`.
For prime indicators at shifts 0 and 2, `prime_entry_iff` identifies positive
overlap with a prime start in this block whose translate by two is prime.
The translate may exceed the upper endpoint.

## Conditional research reduction

`cofinal` accepts a family of real columns indexed by any type. These may be
the real and imaginary parts of Dirichlet-zero readings. A finite linear
combination with strictly positive surplus on arbitrarily large blocks
implies unbounded twin starts.

**Open.** Supply this strict estimate for the actual zero family under RH and
Dirichlet GRH. Even exact reconstruction only gives zero surplus when the
masks have disjoint support. The theorem assumes no conjecture about zeros
and proves no such estimate.
