# FMZ prime blocks and the wider signed filter

Namespace `RiemannResearch.Analysis.FMZPrimeBlocks`. The window for the Fourier polynomial is
$(X,2X+2]$. For $h\ge2$, both endpoints in this window force the start into $(X,2X]$.

## Established

* [FMZPrimeBlocks](Analysis/FMZPrimeBlocks.lean) proves **segment_limit** from
  **chebyshev_asymptotic_pnt** by removing the logarithmic weight. **fixed_AP_test**
  uses partial summation and dominated convergence. **full_wave_limit** and
  **root_phase** give the local prime polynomial with phase $\zeta^p e^{isp/X}$,
  $\zeta^q=1$, at a fixed denominator. **fixed_arc_limit** integrates its
  squared norm against a bounded continuous translated test on a fixed
  rescaled interval. The variable $s$ is measured in radians. **finite_arc_limit**
  sums finitely many local integrals. **slow_exhaustion** gives a diagonal
  cutoff with no prescribed rate.
* **covariance**, **score_variance**, **sieve_upper**, **large_sieve_set**,
  **sparse_pairs** give $B_h(X)\log X/X\to0$ at every fixed positive shift,
  by a second-moment sieve over primes larger than the shift. **sieve_linear**
  is a finite linear upper bound with identical weights on the two endpoint
  discrepancies. No estimate for those discrepancies is implicit.
* [FMZPrimeFilter](Analysis/FMZPrimeFilter.lean) proves **sparse_filter** for
  the full competing sum on this same scale. **euler_limit** proves convergence
  of normalized local products over odd primes up to $2k+1$ inside the infinite
  filter sum. **d_sum**, **cost_summable** and **tail_cost** supply the limiting
  penalty, finite support, and the large-shift bound.
* [FMZArcBalance](Analysis/FMZArcBalance.lean) proves **energy_eq**,
  **energy_coeff**, **lag_balance** and **signed_balance**. The test is defined
  coefficientwise by real parts of Fourier coefficients of the restricted
  energy. This is the positive-lag convention, counting each pair once. **signed_integral_eq** identifies it with the
  integral of the continuous real filter against the squared prime sum.
  **rational_arc** specializes the fixed arc to that exact test.

* [FMZArcProfile](Analysis/FMZArcProfile.lean) proves **translates** by
  Parseval on $[1,2]$. Summing adjacent translates and applying dominated
  convergence yields **envelope_mass**. The limiting integral of the squared
  profile over angular frequency is $2\pi$. **pieces_limit** treats all reduced
  rational centers with denominator at most a fixed $m$ and angular radius
  $2\pi m/X$. **slow_pieces** gives the comparison for some diverging cutoff.

## Conditional research reduction

**major_limit** separates two hypotheses. **Open** — compare the finite
rational sum divided by $S$ with the odd-prime Euler model. **Open** —
control the difference between the rescaled local integrals and this
finite rational model times its profile mass at the prescribed cutoff.
**slow_major** needs only the arithmetic comparison if the cutoff may grow
sufficiently slowly. **floor_from_pieces** also needs the geometric identity
between the pieces and the integral on their union, as well as the sieve inputs.


**actual_minor_floor** gives the eventual lower bound $-0.89304$ on the
complement of measurable sets $E_X$ for a positive normalization $S$.
The relevant application is $S=\mathfrak S(2)$.

* **Open** — compare the major integral with the normalized Euler model
  at a diverging cutoff. In particular, fixed moduli give no logarithmic
  rate. The Fourier-to-Euler comparison, uniform progression estimates and
  growing-arc error terms remain to be formalized.
* **Open** — **LinearInput** for every competing shift. Supply upper weights,
  main term at factor $24/7$ and vanishing normalized signed discrepancies at
  both endpoints as in [the dyadic argument](Analysis/FMZDyadicArcCost.md).
* **Open** — **SmallShiftInput** uniformly for $n+1<(\log X)^2$ at factor 5.
  Outside this range the majorant follows from the prime number theorem.
* **Open** — the independent signed lower bound $-0.7365$. It is not a
  consequence of the conditional floor.

None of the fixed-arc or sparsity results requires RH. The atlas uses RH
for comparison with zero-ordinate readings.
