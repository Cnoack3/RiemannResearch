# A finite spectrum for the consecutive prime test

This note records the intermediate Lean results behind [PrimeRuns.md](PrimeRuns.md). Use the namespace `RiemannResearch.Analysis.PrimeRuns`. A long run means an interval of consecutive **indices**, without sorting the centers. Lean permits the index zero. Removing that one index changes neither long runs nor the sparse criterion.

**Completed transfer.** [`fixedContour`](Analysis/RunContourAssembly.lean) now supplies the contour limit isolated at the end of this note. See [the prime theorem and cost criteria](PRIME_RUNS_FIXED_CONTOUR.md) and [the finite-height input](PRIME_RUNS_VERIFIED_HEIGHT.md).

## Why fixed slopes suffice

For each integer $j\ge4$, take the positive ordinates through $2j$ with analytic multiplicity $m_\rho$. Set
$$
 r_j(\rho)=\beta-\tfrac12+\frac{\beta^2-\gamma^2-1/4}{4j},
 \qquad f_j(\rho)=\gamma(1+\beta/(2j)).
$$
The finite trace $Z_j(t)$ is the sum of $2m_\rho e^{t r_j(\rho)}\cos(t f_j(\rho))$. Let $R_j(t)=e^{t/2+t/(16j)}$ and use $B_j(t)=(E-P)/R_j(t)$ with the finite prime sum of the paper at $H=t,W=t/j$.

1. [RunProgressions](Analysis/RunProgressions.lean) fixes the slope on each valuation class. For any length $L$, arbitrarily late runs of length $L$ have all slopes at most $L+4$. Thus finitely many eventual bounds, with separate starting points, suffice.
2. [RunSpectrum](Analysis/RunSpectrum.lean) selects a positive leading rate whenever an off-line zero exists. More precisely, every nonnegative $b$ strictly below the maximal displacement can be beaten at some fixed slope. Distinct leaders have distinct positive frequencies. Multiplicity stays in the coefficient.
3. [RunResonance](Analysis/RunResonance.lean) uses the irrational shift to avoid finitely many collisions between phases, inverse phases and 1. [RunPhaseSigns](Analysis/RunPhaseSigns.lean) projects onto one coefficient with a finite geometric sum. This gives a uniform absolute mass in every sufficiently long block. The small mean then forces both signs. [RunWave](Analysis/RunWave.lean) applies this on one progression.
4. [RunBlocks](Analysis/RunBlocks.lean) counts disjoint blocks. A bounded gap between violations forces a positive lower fraction in **every** sufficiently long interval. Conversely arbitrarily long clean runs give cofinal intervals of zero cost.

The unconditional `longRuns_correctedTrace_iff_RH` in [RunTransfer](Analysis/RunTransfer.lean) applies to $1/2+Z$. The transfer for primes uses `FixedComparison runReading`, the assertion $B_j(t)-Z_j(t)\to1/2$ separately for each fixed $j$. This bypasses an infinite zero sum and any estimate uniform in $j$.

## Arithmetic bookkeeping

[RunPrimeReading](Analysis/RunPrimeReading.lean) proves the right-line inversion and bounds the primes beyond the cutoff. [RunSquare](Analysis/RunSquare.lean) uses the identical transform at $(j',t')=(2j,t/2)$. The pole there gives $1/2$ here. The analytic comparison at $2j$ absorbs all of the square error.

[RunOddSupport](Analysis/RunOddSupport.lean) removes the whole square series, including fourth and higher even powers. [RunOddSummable](Analysis/RunOddSummable.lean) bounds the remaining coefficients by the sum of $\Lambda(n)n^{-2/5}$ restricted to nonprime nonsquares. Each nonzero term is indexed by $p^{k+3}$, so the total is bounded by the convergent von Mangoldt series at $6/5$ times a geometric series with ratio $2^{-2/5}$. In [RunOddLimit](Analysis/RunOddLimit.lean), completing the square gives an error bounded by that constant divided by $\sqrt{\pi W}$. It tends to zero for moving slopes too, provided $W\to\infty$.

At this stage `fixedComparison_of_contour` reduces the prime transfer to just `FixedContour`. This means $(E-\text{right integral})/R_j(t)-Z_j(t)\to0$ for each fixed slope. It does not assume the sign of the finite prime sum. The sign on arbitrarily long runs is the RH-level question.
