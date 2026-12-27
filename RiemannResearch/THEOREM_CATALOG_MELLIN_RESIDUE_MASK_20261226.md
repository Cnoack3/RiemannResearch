# Three box moments for a residue mask

The file `RiemannResearch/Analysis/MellinResidueMask.lean` uses the namespace
`RiemannResearch.Analysis.TwinMellinWindow.ResidueMask`.

For the primes in the full window [X,9X/8], retain q congruent to p+2 modulo m.
Rescale the kernel in each row by its value at p+2 with a floor of 1/2.
This normalization uses no primality test at p+2.

* `true_value` and `false_value` give 1 on a twin and a number in [0,δ] elsewhere,
  where δ = 2/m⁴ and m ≥ 6.
* `three_moments` synthesizes Q = Σ z(4z−3δ)² from box integrals of orders
  4, 8 and 12. The value on each twin is H = (4−3δ)². With N the square
  of the number of primes in the window, set B = Nδ³.
* `cubic_optimal` proves the uniform false-value bound is sharp among
  nonnegative cubic filters of equal height on the same scalar interval.
* `endpoints` gives (Q−B)/(H−δ³) ≤ T ≤ Q/H for the actual twin count T.
  `tight_midpoint` clips the lower endpoint at zero. If X > 2 and m³ ≥ 4X the
  resulting midpoint differs from T by at most 1/(144X²).
* `energy_bounds` and `energy_midpoint` concern the original majority energy.
  The omitted energy is nonnegative and strictly below 1/X² under the
  explicit logarithm and degree hypotheses of the inverse-square budget.
* `tp01_window`, `tp01_iff` and `tp06_iff` give precise reductions to Q > B.
  A proof of this strict inequality on unbounded windows remains open.
* `band_exclusion` removes a central divisor interval from the separated
  companion support. `signed_middle` records the exact distance of the
  signed discrepancy to the center of its two mass bounds.

These are unconditional estimates and equivalences. No asymptotic
distribution hypothesis or prime-pair lower bound is asserted.
