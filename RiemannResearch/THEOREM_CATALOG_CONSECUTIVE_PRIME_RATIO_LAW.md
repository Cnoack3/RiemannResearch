# Consecutive prime ratios, Haar independence and exact gap recovery

Enumerate the primes as $p_0=2,p_1=3,\ldots$. Set $X_k(t)=e^{it\log p_k}$ and $Y_k(x)=x_k/x_{k+1}$ for $x\in\mathbb T^{\mathbb N}$. A gap is a signed difference of two consecutive real ordinates. Repeated ordinates are retained as separate occurrences with a gap of zero.

## The infinite diagonal and the Jacobian

Starting with the prime Haar probability $H$ and its diagonal image $\Delta_*H$, map $(x,x)$ to $(Y_k(x))_{k\ge0}$. Lean proves the exact identity
$$
Y_*(\Delta_*H)=\bigotimes_{k\ge0}m_{\mathbb T}.
$$
Every coordinate is uniform and the entire indexed family is independent. The two ratios $x_p/x_q$ and $x_q/x_r$ therefore have product Haar law even though they share $x_q$. Two successive triple observations $(Y_k,Y_{k+1})$ and $(Y_{k+1},Y_{k+2})$ share the same random coordinate.

Two phase chains have the same ratios exactly when one is a common circle multiple of the other. Retaining $x_0$ makes the map bijective, with the inverse $x_{k+1}=x_k/Y_k$. For a prefix of $m$ ratios write $\delta_i=\theta_i-\theta_{i+1}$. The inverse in lifted angular coordinates is
$$
\theta_k=\theta_0-\sum_{j<k}\delta_j,\qquad
\det J_m=\det J_m^{-1}=(-1)^m,\qquad |\det J_m^{-1}|=1 .
$$
The finite matrices compose to the identity over the integers. The countable pushforward follows from uniqueness of normalized Haar probability for a continuous surjective group homomorphism. Each finite Jacobian has unit modulus. A phase multiplier acts separately on the Fourier coefficients.

The normalized empirical laws obtained by evaluating the ratios at actual positive zeta-zero occurrences converge weakly to the countable product. For every nonempty open window $U$, the lower limit of its empirical probability is at least its positive Haar mass. The actual ratio phases are dense beyond every prescribed height $B$. To remove zeros up to $B$, delete the closed cylinder above their finitely many first-coordinate phases. This cylinder has product Haar probability zero, so the remaining open set still contains a genuine occurrence. This is the backward-ratio form of the individual-orbit density claim in *Joint Prime Phases and Orbit Approximation*. This is the prime flow with real height as its parameter and the product topology on phase sequences. FMZ on Compact Orbit refers to Ford, Meng and Zaharescu.

There are also two different assertions along the prime index. For product Haar almost every sequence has a dense coordinate-shift orbit. Blocks of each fixed positive length have independent product law, so an open block with probability $p>0$ is missed in the first $k$ disjoint trials with probability at most $(1-p)^k$. A countable topological basis suffices. At each fixed real height $t$, the prime number theorem gives $p_{j+1}/p_j\to1$, and consequently $Y_j(X(t))\to1$. The shift orbit of that particular sequence converges to the constant-one configuration and cannot be dense.

[RatioChainHaar](Analysis/RatioChainHaar.lean) · [ConsecutiveRatioOrbitLaw](Analysis/ConsecutiveRatioOrbitLaw.lean) · [ConsecutiveRatioCofinalOrbit](Analysis/ConsecutiveRatioCofinalOrbit.lean) · [ConsecutiveRatioShift](Analysis/ConsecutiveRatioShift.lean) · [Compact Orbit](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/current-proofs.html#three-prime-gap-tests) · [Ford, Meng and Zaharescu](https://arxiv.org/abs/1511.06814)

## Exact observations and the law of successive gaps

For a triple $p<q<r$ of consecutive primes put $a=\log(q/p)$, $b=\log(r/q)$ and
$$
E(t)=(e^{-iat},e^{-ibt}).
$$
The frequencies in $a\mathbb Z+b\mathbb Z$ are dense by prime factorization. If $E(t)=E(s)$, the characters $\omega\mapsto e^{i\omega t}$ and $\omega\mapsto e^{i\omega s}$ agree on that dense group and hence on all of $\mathbb R$. Taking $\omega=\pi/(t-s)$ proves $t=s$.

Between observations at heights $u,v$, coordinatewise division gives $E(v-u)$. Thus the measurements recover each labeled consecutive gap including ties. The proof applies to every consecutive triple and permits an independently specified triple index for each gap. For the corresponding map $\mathbf E:\mathbb R^{\mathbb N}\to(\mathbb T^2)^{\mathbb N}$, Lean proves it is a Borel embedding and
$$
\mathbf E_*\mu=\mathbf E_*\nu\quad\Longleftrightarrow\quad\mu=\nu
$$
for arbitrary Borel measures on labeled real sequences.

For one triple, the image $E(\mathbb R)$ is dense, Borel, and has product Haar measure zero. To see the last assertion, fix the first angle $z$. Its possible preimages are $-(\arg z+2\pi k)/a$, $k\in\mathbb Z$. The second coordinates above $z$ are countable and have circle Haar measure zero. Fubini proves the claim. The pushforward of any real gap law is consequently singular to product Haar. Empirical one-height angle laws can converge weakly to Haar while each actual observation retains an exact displacement. Replacing labeled observations by their static limiting law discards that information.

[ConsecutiveRatioGapDecoder](Analysis/ConsecutiveRatioGapDecoder.lean) · [ConsecutiveRatioGapLaw](Analysis/ConsecutiveRatioGapLaw.lean)

## The first unfolded gap under GUE

Write $x_j=\vartheta(\gamma_j)/\pi$ and $F(v)=((2/3)^{iv},(5/3)^{iv})$. The inclusive signed Landau prefix counts every positive zero occurrence at or below its query height. Its inverse gives each $\gamma_j$ exactly. Taking the coordinatewise quotient $F(x_{j+1})/F(x_j)$ therefore gives $F(x_{j+1}-x_j)$ at finite sample size. A tie gives $(1,1)$. Both endpoint phases use the unfolded coordinate.

Choose a label uniformly among the first $n$ positive occurrences and retain its actual successor, including for the last label. In the cumulative-spacing formulation of full GUE, Theorem 2(iv) of Arias de Reyna and Rodgers gives $x_{J+1}-x_J\Rightarrow G_+$ for $K=1$. Here $G_+$ is the first point strictly to the right of the Palm origin. The Lean theorem `actual_encoded235_tendsto` specializes this formulation and pushes it through the continuous $F$. The theorem `contour235_tendsto` gives the same weak law for the signed-contour observations. The limit is $F_*\mathcal L(G_+)$. The equivalence with GUE at a uniformly sampled height is the published Theorem 2. The contour uses the full signed prime-power expression and the remaining sides of the rectangle.

[ActualSinePalmThreePrimeFirstGap](Analysis/ActualSinePalmThreePrimeFirstGap.lean) · [Arias de Reyna and Rodgers, Theorem 2 and §5.2](https://arxiv.org/html/2311.13441v2#S5.SS2)

## Unconditional tails for forward spacings

Choose a starting rank uniformly among the $N(T)-k$ ranks whose $k$th successor lies below or at $T$. With $L_T=\log T/(2\pi)$, `forwardSpacingTailCount_mul_le` bounds $R$ times the number of starts with $L_T(\gamma_{j+k}-\gamma_j)>R$ by $kT L_T$. The lag sum counts each adjacent gap at most $k$ times and retains ties. For every fixed $k$ and $R>0$, `eventually_forwardSpacingTailFraction_lt` gives
$$
\limsup_{T\to\infty}\mathbb P_T\{L_T(\gamma_{J+k}-\gamma_J)>R\}\le k/R.
$$
The terminal displacement bounds all coordinates of the cumulative forward block, giving tightness for each fixed length. Identifying its limits with the sine–Palm distribution remains open. [Forward-spacing estimates](Analysis/CriticalPrimeGapEnergy.lean)

## Infinite gap patches under GUE

For one uniformly selected occurrence $J$, set $g_{J+k}=x_{J+k+1}-x_{J+k}$. Write $X_0=0$ for the sine-Palm origin, $X_k$ for its ordered neighbors, and $G_k=X_{k+1}-X_k$. In the product topology the entire forward gap sequence $(g_{J+k})_{k\geq0}$ converges in law to $(G_k)_{k\geq0}$. Lean exhausts each open set of real sequences by increasing open cylinders, applies the finite-prefix GUE law, and differences the successive positions continuously. Applying $F$ coordinatewise gives the full joint law of the signed-contour observations. Every coordinate uses the same occurrence $J$.

For a patch indexed by all $k\in\mathbb Z$, the published reanchoring argument gives centered finite position laws from Theorem 2(iv) and Palm point-shift stationarity. The centered Lean theorem takes those finite laws as input and derives weak convergence of the complete two-sided patch. A fixed finite window is affected by the lower boundary convention at only finitely many anchor labels. For any fixed base prime $q$, the continuous map $g\mapsto((p/q)^{i g_k})_{k,p}$ also gives a joint limit over gap labels and primes. With $q=3$, the columns $p=2,5$ recover the original observations.

[ActualInfiniteConsecutiveGapPatch](Analysis/ActualInfiniteConsecutiveGapPatch.lean) · [ActualCenteredConsecutiveGapPatch](Analysis/ActualCenteredConsecutiveGapPatch.lean) · [Arias de Reyna and Rodgers, Theorem 26 and (30)](https://arxiv.org/html/2311.13441v2#S4.SS2)

## Covariance, gauge and a uniform error estimate

Write $\chi_m(y)=\prod_j y_j^{m_j}$ for a finitely supported integer word. Its pullback has exponent $m_j-m_{j-1}$ at $p_j$, with $m_{-1}=0$. Literal word presentations with the same net exponents represent the same Fourier coefficient. With $\operatorname{Cov}(F,G)=\mathbb E[F\overline G]-\mathbb E[F]\overline{\mathbb E[G]}$, the exact Haar identity is
$$
\operatorname{Cov}(\chi_m,\chi_n)
=\mathbf1_{m=n}-\mathbf1_{m=0}\mathbf1_{n=0}.
$$
For grouped square-summable coefficients, real $c$ and arbitrary unit phases $g_m$, Parseval gives
$$
\left\|\sum_{m\ne0} c\,g_m a_m\chi_m\right\|_2^2
=c^2\sum_{m\ne0}|a_m|^2 .
$$

For each index $i$, choose its own consecutive triple and test frequencies $(\xi_i,\eta_i)$. Let $E_{T,i}$ be the error of its rounded three-prime sample relative to the actual two-adjacent-gap Fourier transform at microscopic scale $\log T/(2\pi)$. Let $w_i$ be the net word from the corresponding rounded orders. For distinct resulting net words, $T\ge0$, and phases $|g_i|=1$, the bound is
$$
\left\|\sum_{i:\,w_i\ne0} g_i a_i E_{T,i}\chi_{w_i}\right\|_2^2
=\sum_{i:\,w_i\ne0}|a_i E_{T,i}|^2
\le \left(\frac{(\log 2)T}{N(0,T]}\right)^2\sum_i |a_i|^2 .
$$
Lean uses totalized real division when $N(0,T]=0$. The prefactor tends to zero at increasing height. The bound allows the triple and the rounded Fourier word to vary with the test and the height, provided the net words used at each height are distinct. The coefficients must be combined within a Fourier mode before Parseval is applied.

[ConsecutiveRatioCovariance](Analysis/ConsecutiveRatioCovariance.lean) · [ConsecutiveRatioGapEnergy](Analysis/ConsecutiveRatioGapEnergy.lean)

## Relation to the sine kernel and the physical pairs

For the prime probe the existing bulk calculation gives the limiting two-point determinant $1-\operatorname{sinc}^2(\pi h)$. A gauge $K(x,y)\mapsto g(x)K(x,y)g(y)^{-1}$ preserves each finite determinant. Wolfram independently gives $uz-vw$ for the gauged matrix with rows $(u,v)$ and $(w,z)$. The angular Jacobian above controls a different change of variables.

The dense prime-orbit section also gives a bound for all ordered zero pairs. Write $Q_T(u)=|\sum_\gamma e^{iu\gamma}|^2$ and let $A_{T,J}(u)$ be the corrected Landau amplitude retaining the signed horizontal moments to order $2J$. For $|u_b|\le(4/3)\log T$ and the truncation orders in that theorem, the weighted error after division by $N_T$ is at most $(C/T)\sum_b|c_b|$. This bounds the cost of removing horizontal weights. Evaluating the resulting signed amplitudes at the microscopic pair scale remains an arithmetic input. [Landau and dense prime orbits](PCC_REMAINING_PROOF.md#what-the-landau-and-dense-prime-orbit-results-supply)

For the legal Pareto inverse-Gram model, write $Z(t)=\zeta(1/2+it)/(1/2+it)$ and let $A$ be the finite kernel core. The two-point determinant carries the factor $|Z(t)Z(u)|^2$ multiplying $A(t,t)A(u,u)-|A(t,u)|^2$. Identifying a local limiting law needs estimates on this core and its normalization. The repository's Hilbert–Pólya implication additionally requires a symmetric operator with spectral parameters covering every nontrivial zero. Matching each analytic order with an eigenspace of dimension one also gives simplicity. An idempotent Pareto projection has only $0$ and $1$ as possible eigenvalues.

Obtaining physical PCC still requires the normalized actual positive-gap counts to approach the integrated determinant at every fixed positive rational endpoint. For RH with all nontrivial zeros simple, the existing absolute collision criterion requires $\sum_y m_T(y)^2-N_T<2$ at arbitrarily large heights. One-height Haar convergence and the coefficient reconstruction bound here supply neither physical estimate.

[Prime and Mellin sine-kernel transfer](THEOREM_CATALOG_PRIME_BULK_KERNEL_TRANSFER.md) · [Compact FMZ tests and physical collision certificates](THEOREM_CATALOG_COMPACT_FMZ_FOURIER.md)

## Two gaps around a uniformly sampled zero

Work with the chronological occurrence labels in $(0,T]$ and scale gaps by
$\lambda_T=\log T/(2\pi)$. For label $j$, count earlier labels within
$a/\lambda_T$ and later labels within $b/\lambda_T$, with inclusive height
tests. Their sum $C_j$ excludes only the chosen label. A tie at the anchor
counts once for every other occurrence at that height.

**Established.** The signed prime prefix recovers $C_j$ exactly. At an
interior label, $C_j=0$ gives precisely the strict joint survival event.
The count of all empty rooted windows equals the interior survival count
plus the qualifying endpoint count, at most two. The full finite binomial
expansion retains every sign. The unfolded distributions are tight by the
telescoping bound on the sum of the two flanks. At symmetric positive
widths, matching the first rooted binomial moment for every width is
equivalent to positive-gap PCC together with vanishing normalized tie
excess. At second order the mixed summand is the product of the left and
right label counts. Two simple nine-point arrays have identical signed
pair differences and single-gap multisets but distinct joint survival
counts at $(2,2)$.

**Conditional research reduction.** At any fixed $a,b\geq 0$, convergence of
each signed-contour binomial moment to the reduced-sine determinant integral
of that order implies convergence of joint survival to the Palm Fredholm
series. The model bound is $(a+b)^k/k!$, so the proof takes the height
limit before the order limit.

**Open.** Prove those arithmetic moment limits, or directly identify the
limiting empty rooted-window probabilities on a determining set of
rectangles. The first all-width comparison already requires the pair and
tie estimates above. The mixed second-order comparison concerns triples
with an independently prescribed threshold on each side.

[Signed prime windows and the two-gap Palm criterion](Analysis/SignedPrimeTwoGapPalm.lean) · [Finite two-gap obstruction](Analysis/HomometricConsecutiveGaps.lean)

## Direct test for two empty flanks

Let $N=N(T)$ count occurrences in $(0,T]$ with analytic multiplicity and
let $s=\log T/(2\pi)$. For each ordinary height $t$, query the clipped
signed prime prefix on $(t,t+h/s]$ and $(t-a/s,t+(h+b)/s]$. Let
$J_T(a,b;h)$ be the Lebesgue measure of starts for which both counts
equal one, divided by $Nh/s$. A start qualifies precisely when the sole
occurrence in the outer window lies in the central slit.

**Established.** The starts split into disjoint half-open intervals, one
per qualifying label. Their lengths give an exact positive-part sum.
For $0<h\leq\min(a,b)$ the interior two-gap survival satisfies
$J_T(a,b;h)-2/N\leq S_T(a,b)\leq J_T(a-h,b-h;h)$.
The sharper finite formula retains the qualifying boundary labels.
On every fixed bulk range the bounded test is eventually exactly two
half-integer tests on centered signed-contour increments. The finite
right-edge prime cutoff can be fixed at $X=2$ while the other contour
terms are evaluated in full.

**Sine model.** For nested windows the change of the reduced-sine
Fredholm series is bounded in absolute value by the change of the
exponential of the window length. This estimate holds for the
determinant series independently of a zeta-zero comparison.

**Conditional.** Write $D(a,b)$ for that series. Along the slit mesh
$h_n=\min(a,b)/(n+1)$ it suffices, for each sufficiently large fixed
$n$, to prove
$\liminf_T J_T(a,b;h_n)\geq D(a+h_n,b+h_n)$ and
$\limsup_T J_T(a-h_n,b-h_n;h_n)\leq D(a-h_n,b-h_n)$.
At $(1,1)$ the two enclosing widths are $2+h_n$ and $2-h_n$.
Each positive rational pair has a rational slit mesh of its own.

**Open.** Establish these bounded arithmetic comparisons for the unit
flanks and for the other rational flanks. The finite contour identities
and the uniform estimate for the smooth count term leave the joint
frequencies of the two centered increments undetermined.

[Direct two-flank contour tests](Analysis/SignedPrimeMarkedSlit.lean) · [Window modulus of the Palm Fredholm series](Analysis/SinePalmWindowModulus.lean)
