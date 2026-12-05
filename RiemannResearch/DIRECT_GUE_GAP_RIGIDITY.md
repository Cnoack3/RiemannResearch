# Direct GUE statistics of zeta zeros and the pointwise RH question

The most useful outstanding estimate is the signed dyadic pair comparison below. It is a single statistic of the actual ordinates with frequencies up to $2N(2T)^{1/3}$ in cycles per unfolded unit. The bound $11/6$ on this statistic at arbitrarily large $T$ suffices for RH and simplicity. The implication is a theorem. The estimate is open.

Ordinary GUE spacings already imply density one of simple critical zeros. There is an issue of scale in drawing a conclusion about every zero. Changing the first ordinate of a point sequence to equal the second changes a fixed bounded chronological block average by $O(1/N)$. A fixed compact window translated by a uniformly sampled high point eventually misses the change entirely. An empirical sine limit, including its stationarity, therefore does not by itself detect a specified early tie in a general sequence. For the zeta zeros the functional equation turns each off-line zero into an exact tie. We use the entire prefix to retain this information at every later cutoff.

## The target using only the ordinates

Write $N(t)=N(0,t)$, counting positive ordinates through $t$ with analytic multiplicity. In increasing order, set $x_j=\theta(\gamma_j)/\pi$, using the exact gamma primitive. Take $R=N(2T)^{1/3}\ge1$, held constant while $t$ is uniform in $(T,2T)$. Put $S(v)=\sin(\pi v)/(\pi v)$, with $S(0)=1$, and

$$
m(R)=\frac{1}{6R^3}-\frac{1}{20R^4}.
$$

Define the signed error

$$
E(T)=\frac1T\int_T^{2T}\left[
 \sum_{\substack{i,j\le N(t)\\i\ne j}} S(R(x_i-x_j))^4-N(t)m(R)
 \right]dt .
$$

The indices here start at 1. The pairs are ordered and different labels at one height are included. The only randomization is the physical cutoff. The zeros retain their chronological order. This uniform cutoff is used with a full prefix. The local statistic of [Arias de Reyna and Rodgers, Theorem 2(i)](https://arxiv.org/html/2311.13441v2#S5.SS3) samples a translated fixed window.

**The finite implication** is that $E(T)\le 11/6$ certifies simplicity and criticality through $T$. Indeed, a collision at a positive height through $T$ contributes both ordered pairs at every sampled cutoff. Every other term is nonnegative. Since $N(t)m(R)\le N(2T)m(R)=1/6-1/(20R)$, a collision forces

$$
E(T)\ \ge\ \frac{11}{6}+\frac{1}{20R}.
$$

This strict margin is finite and explicit. A bound $E(T)\le 11/6$ on an unbounded sequence therefore yields global RH and simplicity. The Lean declaration is `GUECubicFormFactor.rh_and_simple_of_dyadic_ordinate_error`. It takes the scalar estimate as its sole hypothesis. An error of $o(N)$ in the unnormalized pair sum would be inadequate. A liminf strictly below $11/6$ suffices. A liminf equal to $11/6$ need not give the required cofinal inequality.

For **RH allowing analytic multiplicities**, subtract $\sum_\rho m_\rho(m_\rho-1)$ inside the brackets, where $\rho$ runs through distinct complex zeros in the sampled prefix. The remaining ties come from distinct complex roots. Each reflected pair for an off-line zero still contributes at least two. The exact decomposition and the dyadic implication are `pairError_split` and `rh_of_dyadic_cubic_formFactor_error`. A single-height comparison at $R^3=N(T)$ also suffices along cofinal heights.

## Why the reference is a direct GUE prediction

The unit-density sine process has distinct-pair intensity $1-S(u)^2$ at separation $u$. The bulk reference per occurrence is

$$
m(R)=\int_{\mathbb R} S(Ru)^4 (1-S(u)^2)\,du .
$$

This is an infinite-volume pair intensity. We use $N(t)m(R)$ as a comparison for a finite prefix. It is not asserted to equal the finite-$N$ GUE expectation. The $N^{-1/3}$ scale in unfolded spacing is also the bulk scale suggested by the [GUE extreme-gap theorem of Ben Arous and Bourgade](https://arxiv.org/abs/1010.1294) after unfolding. That theorem applies to matrices.

Here is an elementary Fourier calculation of the reference. Put $B(y)=3(1-(\sin y/y)^2)/y^2$, extended by $B(0)=1$. Then

$$
 B(y)=4\int_0^1(1-v)^3\cos(2yv)\,dv,\qquad
 4B(2y)-B(y)=3(\sin y/y)^4 .
$$

With cyclic frequency $\xi$, the first identity expresses $B(\pi R u)$ as the inverse transform of $b_R(\xi)=2(1-|\xi|/R)_+^3/R$. Both functions are integrable, so Fourier inversion gives $\int B(\pi R u)\,du=b_R(0)$. Also $S(u)^2$ is the inverse transform of $(1-|\xi|)_+$, by convolution of two interval indicators. Fubini now gives, for $R\ge1$,

$$
U(R)=\int B(\pi R u)(1-S(u)^2)\,du
=\frac{2}{R}-\frac{4}{R}\int_0^1(1-v/R)^3(1-v)\,dv
=\frac{2}{R^2}-\frac{1}{R^3}+\frac{1}{5R^4}.
$$

Then $m(R)=(4U(2R)-U(R))/3$. Lean defines the reference by the finite triangle integral and verifies its polynomial evaluation, the two kernel identities, and the entire implication for the resulting scalar. The Fourier inversion argument identifying the spatial integral is supplied here.

## A form factor to estimate on the arithmetic side

Let $F_t(\xi)=|\sum_{j\le N(t)}e^{2\pi i\xi x_j}|^2$ and $H_t(r)=4\int_0^1(1-v)^3 F_t(rv)\,dv$. The exact integrand of $E(T)$ is

$$
\frac{4 H_t(2R)-H_t(R)}{3}-N(t)(1+m(R)).
$$

This retains the full diagonal and the signed cancellation between bandwidths. An equivalent arithmetic target is

$$
\frac1T\int_T^{2T} [4W_t(2R)-W_t(R)]\,dt\le 11/2,\qquad
W_t(r)=H_t(r)-N(t)(1+U(r)).
$$

Any contribution $a(t)/r^2$ to $W_t(r)$ cancels exactly between the two radii, even for a large unknown coefficient. Estimate the combined signed expression before taking absolute values. The count, theta phase, and endpoints all matter at additive order one. The Fourier range is $|\xi|\le2R$. This upper estimate has no proof here, and the usual fixed-test GUE conjecture supplies no uniform rate in this frequency range. The criterion does not require the full hierarchy of GUE laws if the scalar estimate can be proved directly.

For finite sums the dyadic average is computable by assigning each pair the weight $[2-\max(\gamma_i,\gamma_j)/T]_{[0,1]}$, where the subscript clips to $[0,1]$. Each label in the subtracted model has the analogous one-point weight. This follows by integrating the inclusion indicators. Early pairs have weight one.

## What the chronological first gap gives independently

[Arias de Reyna and Rodgers, Theorem 2(iv)](https://arxiv.org/abs/2311.13441) concerns forward spacings of consecutive occurrence labels. In Lean, `GUESpacings P` includes the sine–Palm model and the convergence of each fixed forward block. Let $G$ be its first positive point and $g_j=x_{j+1}-x_j$. The first-gap distribution is distinct from the pair intensity used above. The Janossy series gives $\Pr(G\le q)\le(\pi^2/3+e)q^3$ for $0<q\le1$. For fixed $k$, the empirical average of $k/(1+kg_j^2)$ converges to $m_k=\mathbb E[k/(1+kG^2)]$, and $\sup_k m_k<\infty$. Ties have density zero. Reflection and the exact multiplicity count yield `simple_critical_density_of_gue`.

For the $n=N(t)-1$ interior gaps put $V_n=\sum_{j\le n}(1+n g_j^2)^{-1}$. Each physical tie contributes one. After deleting ties, the fixed-$k$ mean still tends to $m_k$. Its monotonicity in $k$ gives the lower bound $V_n-m_n\ge \#\{\text{physical ties}\}-o(1)$. An upper bound by a fixed $b<1$ along cofinal cutoffs, in addition to the spacing law, implies RH and simplicity. Subtracting the repeated copies of each individual complex root yields the RH-only version. The compact cosine comparison replaces the rational weight by $B(\sqrt{3n}g_j)$. It dominates the rational weight and has the same limiting model mass. The exact angular frequency range is $[0,\sqrt{12n}]$. The cofinal upper bound remains open in this formulation too.

## The subsequent Airy question

`GUEGapAiry.airy_tilted_by_gap` shows how the same gap statistic affects a chronological field. Assume the existing sine realization, forward GUE, the strong approximation of prime rows and the Brownian passage limit to a specified sheet law. Assume also $V_n\to\sup_k m_k$ at the field's valid prefix lengths. Reweight each field label by $1/(1+n g_j^2)$ and normalize by $V_n$. Every bounded continuous field observable then has the same limiting expectation as under the original sheet law. The proof uses the fixed-weight product limit and bounds the truncation error by the missing total weight. The matching of total mass is stronger than the RH criterion. The theorem preserves the specified target conditionally. Establishing KPZ scaling or the Airy-sheet limit for the prime rows is a separate problem.

## Reproducible finite checks

The [numerical appendix](DIRECT_GUE_NUMERICAL_CHECK.md) contains the complete Python calculation and instructions. The endpoint $2T$ is the midpoint of the $n$th and $(n+1)$st ordinates returned by `mpmath.zetazero`. The calculation uses 24-digit ordinates and double-precision pair sums. The inclusion weights and direct integration of the prefix step function agree to $10^{-12}$ in all seven samples. In the last column the first ordinate is replaced by the second in an artificial sequence of distinct labels. The strict threshold is $11/6=1.83333\ldots$.

| $N(2T)$ | $T$ | Ordered pair mean | Reference mean | $E(T)$ | $E(T)$ with one artificial tie |
|---:|---:|---:|---:|---:|---:|
| 32 | 53.153809 | 0.00322727 | 0.09745049 | −0.09422322 | 1.90599987 |
| 128 | 142.011787 | 0.00223903 | 0.10661505 | −0.10437602 | 1.89561489 |
| 512 | 413.811496 | 0.00344735 | 0.11206570 | −0.10861836 | 1.89139070 |

The script separately estimates the first-gap Palm reference by a bordered [Nyström determinant](https://arxiv.org/abs/0804.2543) of the reduced kernel on $(0,q)$. It checks total mass and mean gap. Changing the inner and outer quadrature orders and the endpoint together changes the reported reference means by at most $3.0\times10^{-14}$ in this run. At 512 adjacent gaps the compact-band sum is $1.68594629$ and its reference is $2.43359621$. The available ordinates are used as single occurrences. These are floating-point diagnostics, with no independent count of all zeros or certified interval bounds. None of the samples establishes a cofinal estimate.

## Declarations

| Subject | Source |
|---|---|
| Two radii, pair trace, exact collision decomposition, dyadic RH and simplicity criteria | [GUECubicFormFactor](Analysis/GUECubicFormFactor.lean) |
| Fixed and moving first-gap tests, density and pointwise thresholds | [GapResolvent](Analysis/GapResolvent.lean), [GUEGapRigidity](Analysis/GUEGapRigidity.lean) |
| Cubic estimate for the sine–Palm first-gap distribution | [SinePalmGapResolvent](Analysis/SinePalmGapResolvent.lean) |
| Compact first-gap window and signed cosine comparison | [SineGapResolventBand](Analysis/SineGapResolventBand.lean), [GUEGapCosine](Analysis/GUEGapCosine.lean) |
| Conditional Airy marginal after weighting by the forward gap | [GUEGapAiry](Analysis/GUEGapAiry.lean) |
