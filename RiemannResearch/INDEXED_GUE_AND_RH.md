# Indexed GUE spacings, density one and pointwise RH

The first marginal of the conjectured sine Palm spacing law for zeta zeros implies that the proportion of zero occurrences that are both simple and on the critical line tends to one. The law also permits finitely many repeated ordinates. This note identifies what additional information would make the conclusion pointwise.

## Which sequence is sampled

List every positive nontrivial zero $\rho_n=\beta_n+i\gamma_n$ in nondecreasing order of ordinate, with its analytic multiplicity. Write $u_n=\vartheta(\gamma_n)/\pi$. For an index $n$ uniform on $\{1,\ldots,N\}$, [Arias de Reyna and Rodgers, Theorem 2(iv) and §5.2](https://arxiv.org/html/2311.13441v2#S5.SS2) ask for weak convergence of $(u_{n+j}-u_n)_{j=1}^K$ to the first $K$ forward positions of the sine Palm process, for every fixed $K$. Their theorem proves equivalence with their GUE hypothesis. It leaves open whether this limit holds for zeta.

The GUE formulation with a uniform height in $[T,2T]$ is a different sampling experiment in the same theorem. Its order-two correlation density is $1-S(x-y)^2$, where $S(t)=\sin(\pi t)/(\pi t)$ and $S(0)=1$. This follows by evaluating the two-by-two sine-kernel determinant. Pair correlation counts all pairs of distinct labels, including nonconsecutive ones. The computation for the model needs an arithmetic convergence theorem to apply to the zeros. [Goldston, Lee, Schettler and Suriajaya, Part I, Theorems 1 and 2](https://arxiv.org/html/2503.15449v4) prove that positive-gap PCC implies the horizontal multiplicity hypothesis and hence joint density one, without an RH assumption. In Lean, [`positiveGapPCC_of_sineWindowMoment`](Analysis/MontgomeryWindowPairCorrelation.lean) gives PCC from the actual sine window second-moment comparison. [`glss_counts_of_positiveGapPCC`](Analysis/GLSSZeroCounts.lean) then gives the count asymptotics with the Fujii increment bound explicit. The first-gap proof below bypasses these inputs.

## Direct proof from the first gap

Let $N(T)$ count occurrences through height $T$, let $Z(T)$ count tied *interior* adjacent gaps, and let $N_0^s(T)$ count occurrences that are simple and critical. At an ordinate with $m\ge2$ occurrences there are exactly $m-1$ tied edges. An off-line zero has the same ordinate as $1-\overline\rho$. An analytically multiple zero has a second copy at that ordinate. Thus every exceptional occurrence belongs to a block with $m\ge2$, and
\[
  0\le N(T)-N_0^s(T)\le 2 Z(T).
\]
The first sine Palm gap has zero mass at zero. Portmanteau therefore gives asymptotically zero mass to $\{0\}$ in the indexed empirical first-gap law. An actual tie remains a tie after unfolding. When the index is sampled uniformly through $N(T)$, its last successor may exceed the height cutoff. The identity in `indexed_firstGap_mass` keeps that boundary term. It follows that $Z(T)/N(T)\to0$, so $N_0^s(T)/N(T)\to1$.

## Why stationarity leaves a pointwise question

For any ordinate sequence, prepend a second copy of its first entry. After shifting the new root index by one, all its finite forward blocks agree exactly with the original blocks. Uniform root sampling absorbs that fixed shift as $N$ grows. Hence every proposed fixed-block weak limit is preserved, even though the new first gap is zero. For a symmetric example, replace an initially simple critical zero at one height by the pair $\tfrac12\pm a+i\gamma$, $0<a<\tfrac12$, and do the conjugate replacement below the real axis. At the first positive height this gives the same duplicated-ordinate example. This is a comparison of configurations. It makes no claim that the replacement is a zero of the Riemann zeta function.

[Proposition 21](https://arxiv.org/html/2311.13441v2#S4.SS1) proves index stationarity of the gaps in the Palm version of a stationary simple point process. A fixed exceptional zero of zeta need never be seen by the random root in the limit. Two precise possible ways to settle the pointwise question are as follows.

- For the combined conclusion of RH and analytic simplicity, [`rh_and_simple_iff_cofinal_zeroGapCount`](Analysis/ActualFirstGapMarginal.lean) gives an exact criterion. For every $H$ there must be a $T\ge H$ with $Z(T)=0$. Even $Z(T)=1$ eventually would be invisible to density one.
- For a stationary marked law, identify a point of its support whose labels read the exceptional indicator of every actual zero. The mark functions must be integrable and nonnegative almost everywhere, have stationary coordinate means and closed zero sets, and their zeroth mean must equal the limiting empirical exceptional fraction. Density one makes this mean zero. Each zero set then contains the support, so each actual mark vanishes. Existence of this support point with all its stated properties is a separate arithmetic obligation.

The [Lean source](Analysis/AriasRodgersFirstGapDensity.lean) includes the finite boundary identity, the density implication, the duplicate insertion theorem and the supported-mark conditional implication. Neither the indexed convergence for zeta nor the support identification is proved here.

## What the prime readings resolve

At height $t>0$, put $J_k=J_k(t)$ for the real demodulated jump of the complete signed Mellin contour at frequency $k\log 2$. Its exact identity is
\[
 J_k=\sum_{\Im\rho=t}m_\rho x_\rho^k,\qquad x_\rho=2^{\Re\rho-1/2},\qquad D=J_0.
\]
The contour uses the von Mangoldt series and the left and horizontal boundary terms. A raw phase $2^{i\gamma}$ alone contains no horizontal displacement.

For any proposed real part $b$, set $y=2^{b-1/2}$. Test every real polynomial $P$ of degree at most $D$ with $P(y)=1$. Its squared norm is computed entirely from the readings by $\sum_{k=0}^{2D}[X^k]P^2\,J_k$. Each queried atom contributes its full multiplicity to every admissible norm. A Lagrange polynomial on the distinct fiber marks together with $y$ attains this lower bound. The resulting minimum is positive exactly when there is a zero at $b+it$, and there it gives the analytic multiplicity. Complex conjugation gives the same readout at negative height. [Finite mark decoder](Analysis/PrimeMellinMarkReadout.lean)

Summing $J_1-J_0$ once per occupied height gives the multiplicity-weighted sum of $\cosh((\log 2)(\beta-1/2))-1$. The occurrence-normalized sum tends to zero by the zeta horizontal-energy estimate. A fixed off-line zero would contribute a strictly positive summand to all sufficiently high cutoffs. Coverage of every actual displacement in a zero-displacement root law would force $J_1(t)=J_0(t)$ at every height, a pointwise criterion equivalent to RH.

## Which Fourier limit remains

The zero-frequency signed count is integer-valued, includes analytic multiplicity and has a right-continuous convention. Two endpoint approximations within half an occurrence can certify a bracket for any rank. Applying the Riemann–Siegel unfolding to all inverse-count ranks gives the exact joint characteristic-function formulation of condition (iv). Certified approximations of the unfolded ranks within a uniformly vanishing error give the same weak convergence test. [Inverse-rank and Fourier criteria](Analysis/AriasRodgersPrimeRanks.lean)

For raw prime-gap words with a fixed prime $p$, total integer order $o(\log T)$ makes their averages converge to $1$. For the sine Palm first gap, some characteristic-function value differs from $1$. The [prime phases and Airy sheet site](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/proof.html#forward-spacings) gives the critical-order two-energy criterion. Its [dyadic Airy estimate](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/dyadic-airy.html) controls fixed-site prime modes at one sampled ordinate through orders of size $(\log\log T)^{4/5}$. The desired fixed-frequency gap tests use adjacent ordinates with powers of order $\log T$.

For the physical cutoff unfolding, use a fixed number $d$ of gaps and keep the original valid-start denominator. A single exterior occurrence can affect at most $d+1$ starts. The [Ingham band estimate](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/#sine-rh) bounds the exterior occurrence count by $CTe^{-g}$ in the wider band. The forward-span estimate gives an asymptotic upper tail bound $d/R$ for every fixed $R>0$. Consequently, after discarding starts touching the exterior or having forward span greater than $R(T)\to\infty$, every bounded block average changes by $o(1)$. This holds for the rounded critical prime characters. It reduces their evaluation to short blocks inside the band. The limiting arithmetic values on those blocks remain open. The physical cutoff formulation uses successive gaps scaled by $\log T/(2\pi)$. The inverse-rank formulation above uses the exact theta unfolding and cumulative forward positions. [Joint localization](Analysis/PrimeGapBandLocalization.lean)

## Three readings, two gaps, and equicontinuity

For a fixed prime $p$, frequency $u=h\log p>0$, and reads at three consecutive labels, the two endpoint chords $c_i$ obey $c_i/u\le g_i\le \pi c_i/(2u)$ whenever each $ug_i\le\pi$. Adding $2\pi/u$ to an unrestricted gap gives the same phase. Balanced exponents $(-a,a-b,b)$ across the three labels give the joint character $\exp(i\log p(ag_1+bg_2))$. [Three consecutive prime-power readings](Analysis/PrimeReadingTripletGapBounds.lean)

Observing the independent prime ratios from 2, 3 and 5 at **each** of three endpoints allows exact recovery of both gaps and of the two cumulative forward positions after exact theta unfolding. For gap values in a fixed compact set the inverse on realizable readings has a uniform modulus of continuity. The result supplies no global inverse modulus on unbounded gaps. [Three-prime decoder](Analysis/ThreePrimeGapPairReadout.lean)

For a chronological block of $d$ adjacent physical gaps unfolded by $\lambda_T=\log T/(2\pi)$, the characteristic functions under a uniform valid start are globally Lipschitz in the sum of coordinate frequency differences, with coefficient $\lambda_T T/(N(T)-d)\to1$. A continuous candidate limit is determined by convergence of the arithmetic tests on a dense set. The rounded prime readings satisfy the same modulus with vanishing additive error. This controls nearby **frequencies**. It does not establish an arithmetic limit at any prescribed nonzero frequency or see an individual root in a normalized average. [Dense-frequency transfer](Analysis/GapBlockEquicontinuity.lean) and [rounded characters](Analysis/RoundedGapBlockEquicontinuity.lean)
