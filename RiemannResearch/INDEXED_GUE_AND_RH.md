# Indexed GUE spacings, density one and pointwise RH

## The angle from two consecutive ordinates

Write $x=\gamma_j$, $y=\gamma_{j+1}$, and $\theta=x\log p+y\log q\pmod{2\pi}$. The energy $|1-e^{i\theta}|^2$ is the squared chord $4\sin^2(\theta/2)$. At fixed primes, including $p=q$, the angle has the circular Haar limit. For each nonzero integer $k$ the mean of $e^{ik\theta}$ over genuine consecutive pairs and divided by $N(T)$ tends to zero. The empirical energy therefore tends in law to $4\sin^2(U/2)$ with $U$ uniform in angle, with mean 2 and density $1/(\pi\sqrt{t(4-t)})$ on $0<t<4$. The [Lean module](Analysis/ConsecutivePositivePrimeEnergy.lean) proves each Fourier limit, the energy mean, and its dyadic version.

At finite height, replacing $y$ with $x$ changes the mean energy by at most $2\log(q)T/N(T)$. The identity $e^{i\theta}=(pq)^{ix}q^{i(y-x)}$ removes the base angle exactly. The first factor accounts for the uniform angle. At fixed $q$ the second factor tends to 1 in mean absolute difference. Taking the nearest integer to $\xi\log T/(2\pi\log q)$ as the exponent of this second factor probes a characteristic function at the mean gap scale. [Rounded prime orders](Analysis/ActualPrimeGapBlocks.lean) preserve the limiting value when it exists. Its value for the actual zeros is open.

Here Haar is a probability measure on the countable product of prime circles. Distinct prime coordinates are independent; the two consecutive ordinate vectors converge jointly to the diagonal of this product. Full support and dense visits give information about neighborhoods of raw phases. They do not identify a stationary law of the unfolded gaps or the marks of an individual zero.

The complex covariance uses conjugation. With the same genuine-pair sample for both marginals, the centered Hermitian product tends to one for the same prime and zero for distinct primes. The centered product without conjugation tends to zero for every pair of positive prime frequencies. At a single prime the conjugated product reads the residual gap angle directly.

## One function of infinitely many variables in the dyadic height window

Take the full multiplicity-weighted count $M_T=N(2T)-N(T)$ and choose a root uniformly among its $M_T$ labels. Its forward ordinates extend in their original order past the end of the window. For a bounded continuous function $F$ of an infinite path of prime-phase vectors, the mean over all roots tends to $\int F(U,U,\ldots)\,dH(U)$. The last $k$ starting labels may have a successor outside the window; restoring them changes a bounded first-$k+1$ test by a vanishing amount. The proof then passes from open cylinders to weak convergence of the full path.

Alternatively, at rank offset $r$, read the $r$th prime in increasing order, $p_r$. One bounded continuous function $F$ of the entire scalar sequence $(p_r^{i\gamma_{j+r}})_{r\ge0}$ has the countably infinite product-Haar integral as its limit. Distinct prime coordinates give independence. Reusing a prime at neighboring ranks gives the same Haar coordinate. [Infinite dyadic prime paths](Analysis/InfiniteDyadicPrimePath.lean) proves both claims without RH or GUE. Fixed-frequency phase limits do not establish sine-Palm limits at frequencies of order $\log T$.

The [FMZ inputs](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/#ledger/Z07), [dense character span](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/#orbit/joint-characters), and [chronological Haar law](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/current-proofs.html#chronological-haar) locate this argument on the Compact Orbit site. The [dense actual ratio phases theorem](Analysis/ConsecutiveRatioCofinalOrbit.lean) concerns all sampled heights above any cutoff. Density of the phase orbit does not imply that every horizontal or multiplicity mark occurs in the support of a limiting marked Palm law.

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

## Microscopic stop-gap tests

For actual zero labels put $N=N(T)$. Write $P_T(q)$ for the normalized sum of $(q-d)_+$ over all unordered pairs of distinct labels, with the physical unfolded ordinate distance $d$, and $P_T^{+}(q)$ for the contribution from strictly positive distances. At every positive strike,
\[
 \frac{N}{q}\bigl(P_T(q)-P_T^{+}(q)\bigr)
 =\sum_t {D_t\choose 2}
 =\sum_{j=0}^{N-1}\bigl(N(\gamma_j)-j-1\bigr).
\]
Here $D_t$ is the occurrence multiplicity at one height. The last sum uses the zero-based inverse ranks of the complete signed prime prefix and its inclusive count at each recovered rank. It detects a single tied pair at every later cutoff. An off-line zero has a distinct reflected zero at the same height, and a multiple zero has at least two occurrence labels there. Complex conjugation covers negative heights.

The sine model has pair put at most $\pi^2q^4/36$. If the inclusive arithmetic put is at most the model plus $\varepsilon_T$, the actual tied-pair count is at most $N\pi^2q^3/36+N\varepsilon_T/q$. For $q=cN^{-1/3}$ with $\pi^2c^3/36<1$, a one-sided error $o(N^{-4/3})$ along unbounded cutoffs suffices. The comparison at these shrinking strikes remains open. [Single-pair count and root-mark support](Analysis/MicroscopicStopLossReadout.lean)

For the indexed spacing law use the bounded spread of two puts
\[
 r_{q,h}(x)=\frac{(q+h-x)_+-(q-x)_+}{h},\qquad h>0.
\]
The product of these spreads over the forward positions of the **same root** lies between two joint lower-orthant indicators. Means of products at fixed strikes and widths therefore recover the CDF at continuity points if the mean comparison with the model is proved. Condition (iv) supplies those means when assumed. Removing starts touching the Ingham exterior or exceeding a diverging span changes bounded spread means by $o(1)$, even for widths depending on height. This deletion bound alone gives no one-pair error estimate. [Joint spread tests](Analysis/JointStopLossRamps.lean)

## Fujii's bound at the same scales

The [unconditional count bound of Fujii, as stated in §5.3, Corollary 35](https://arxiv.org/html/2311.13441v2#S5.SS3), controls each fixed moment of the number of zeros in a fixed-width microscopic window averaged over its translated origin. For the indexed gaps, [Fujii's earlier unconditional moment estimates, recalled at the start of his 1990 gap paper](https://doi.org/10.3792/pjaa.66.97), control the large-gap tail. His [1990 refined variance identity](https://doi.org/10.3792/pjaa.66.75) assumes RH and is unused here.

The [Lean transfer from a fixed third count moment](Analysis/FujiiMicroscopicPairStopLoss.lean) gives one constant $C$ with $P_T(q)\le Cq$ eventually and simultaneously for every $0<q\le 1$. The translated count moment is an explicit analytic input in the Lean declaration. This supplies no quartic comparison. Even one tied pair costs only $q/N(T)$ in this normalization.

## Baluyot's Fourier band

[Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh, §3, equation (3.2)](https://arxiv.org/html/2501.14545v3#S3) gives a corrected unconditional dyadic estimate for a weighted **all-pairs** sum. It includes the full complex differences $\rho-\rho'$ and applies to $x=T^\alpha$ on the unit frequency band. A further comparison is required to remove the horizontal weights and separate consecutive ranks. Even for an isolated tied pair, the put payoff is $q$ and integrating its Fourier transform on $[-B,B]$ yields at most $2Bq^2$. Retaining a fixed fraction $\eta>0$ of that payoff requires $B\ge\eta/(2q)$. This explains the high-frequency input needed for direct inversion of a shrinking put. [Fourier bound](Analysis/MicroscopicPutFourierBand.lean)

For density one it suffices to count each **adjacent** tie once. At the zero-based inverse count rank $j$, rank $j+1$ ties with it exactly when the inclusive prime prefix there exceeds $j+1$. Their count divided by $N(T)$ tends to zero if and only if the simple critical-line proportion tends to one. The equivalence requires neither a second moment of the multiplicity nor a conjecture about the full spacing law. The convergence to zero remains open.

[Goldston, Lee, Schettler and Suriajaya, Theorem 1](https://arxiv.org/html/2503.15449v4) proves that vertical PCC for the positive ordinate differences of all zeros implies density one for simple critical-line zeros. No RH or HMH premise is needed in this implication. The repository's proof names Fujii's unconditional analytic estimate explicitly. Applied to the inclusive prime prefix it gives the vanishing adjacent-tie fraction above. No proof of the PCC premise is supplied.

## The density-one result supplied by zero-density estimates

At $g=0$, the wide Ingham band has half-width $(9/4)\log\log T/\log T$, and its occurrence fraction tends to one. Let $B_T$ count original adjacent tied edges with both endpoints in the band. If $E_T$ is the number of exterior occurrences, deleting their incident edges loses at most $2E_T$. Thus $N_0^s(T)/N(T)\to1$ if and only if $B_T/N(T)\to0$. [Actual in-band ties](Analysis/InghamBandTieDensity.lean)

[Baluyot’s Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320) gives $N(\sigma,T)\ll_\theta T^{1+\theta(1-2\sigma)}\log T$ for $0<\theta<4/7$. At $\sigma=1/2+b/\log T$ the normalized exterior is $O_\theta(e^{-2\theta b})$, also on the left by reflection. For example $b=\log\log T$ tends to infinity while $b/\log T$ tends to zero. Fujii's row moments control the contribution of exterior labels even to the weighted all-pairs tie count. The [repository's central-strip result](Analysis/PrimeWindowCollisionStrip.lean) states the two external analytic estimates as explicit inputs. Neither bound counts the adjacent ties remaining in the strip.

## Equicontinuity for the paper's exact unfolding

For each fixed block dimension the coordinatewise absolute first moments of the exact theta-unfolded cumulative forward positions have a uniform upper bound at large index cutoffs. The proof bounds the absolute derivative of the unfolding on the interval up to the furthest successor and telescopes the physical spans. This retains every true successor and permits ties. The corresponding empirical joint characteristic functions have an eventual uniform Lipschitz bound in frequency. Equicontinuity extends values known on a dense grid and supplies no arithmetic identification of those values. [Exact indexed characteristic functions](Analysis/ExactThetaGapEquicontinuity.lean)

For the microscopic limit, let $A_T(q)$ be the original in-band adjacent put mean with denominator $N(T)$ and the common-height unfolding. Every retained adjacent tie supplies $q/N(T)$. At each fixed height the right slope $\lim_{q\downarrow0} A_T(q)/q$ equals $B_T/N(T)$. To conclude density one in the large-height limit it suffices to show that for every $\varepsilon>0$ some fixed $q>0$ satisfies $A_T(q)\le\varepsilon q$ for all sufficiently large $T$. In particular $\lim_{q\downarrow0}\limsup_{T\to\infty}A_T(q)/q=0$ suffices. Taking the right derivative at each finite height does not justify interchanging these limits. Fujii's uniform $O(q)$ upper bound supplies boundedness of this quotient. Its decay at the origin is a separate arithmetic obligation.

## A certified fixed window

For $|\Im\rho|\le 1007/50=20.14$, [the explicit prime-grid result](Analysis/XiEvenGridZeroWindow.lean) certifies that every nontrivial zero is simple and on the critical line. Consequently the consecutive-tie count is zero through every cutoff in this region. At each fixed $1<T\le20.14$ the retained adjacent put divided by the strike is exactly zero for sufficiently small strikes. [Finite certificate and iterated limits](Analysis/InghamBandShortfallLimits.lean)

A finite window can be excluded by an explicit exceptional count strictly below one. A shrinking relative upper bound of the form $o(N(T))$ by itself allows finitely many or sparsely many exceptional zeros. [The joint stop-gap reformulation](Analysis/IndexedStopGapCondition.lean) uses every fixed finite block, strike vector and positive spread width; its model comparisons are explicit arithmetic obligations.

With the ordered sine–Palm target law, the joint prime stop-gap comparison is equivalent to the paper's spacing hypothesis. This hypothesis implies simple critical-line density one. The finite certificate through 20.14 concerns a fixed prefix. Omitting every root up to any fixed height, including this prefix, preserves the same limiting indexed spacing hypothesis. This identifies the exact additional information needed from higher roots.


The zeros indexed in condition (iv) are **all nontrivial zeros of positive height**, ordered by imaginary part with multiplicities. See the definition preceding Theorem 1 and [§5.2 of Arias de Reyna and Rodgers](https://arxiv.org/html/2311.13441v2#S5.SS2). Reflection of an off-line zero produces two labels at the same height. The real-valued Palm positions describe the limiting distribution of unfolded heights. They do not specify the real part of each individual zeta zero.
