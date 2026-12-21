# Quantitative FMZ and product-test cancellation: theorem catalog supplement

## Moving vertical edge of the Landau rectangle

For positive frequencies the good horizontal segments ending at any $-1\le c\le2$ satisfy the exact exponential-weight bound
\[
C\log^2(j+10)\,\frac{e^{u(c-1/2)}-e^{-3u/2}}{u}.
\]
The right edge $c=1+1/u$ for $u\ge1$ gives $Ce\,e^{u/2}\log^2(j+10)/u$. Both statements use the same actual good heights at both signs and cover every frequency in their stated ranges. They control the horizontal contour integrals; a complete Landau estimate also needs the vertical sides and the passage to arbitrary heights.

[Exact exponential integration and moving-right-edge corollary](Analysis/ActualZetaGoodLandauHorizontals.lean)

## Uniform actual angular intervals at count normalization

For every fixed nonzero α, `tendsto_scaledAngularLaw_haar` at scale 2πα gives the unconditional Haar law of the true positive zero copies. The proof uses the proved relative second displacement moment and the fixed-frequency Landau theorem.

`eventually_uniform_fractional_zero_count` gives simultaneous count-normalized convergence on all anchored half-open intervals [0,u), including height-dependent endpoints. The quantitative finite-mesh bound `angularCDF_mesh_bound` costs exactly one extra mesh cell beyond the largest grid-point discrepancy. `eventually_uniform_angular_intervals` covers both moving endpoints of any non-wrapping half-open interval. These conclusions are at N(T) normalization; the finer signed interval asymptotic at scale T remains open.

[Actual scaled angular intervals](Analysis/ActualScaledAngularIntervals.lean)

## A single test for the joint gap law

Write $P_T$ for the probability law of the two consecutive unfolded gaps on the $N(T)-2$ valid starts. Before applying a probability limit, `unfoldedAdjacentGapTransform_charFun` keeps the exact factor $(N(T)-2)/N(T)$ when $N(T)>2$. Write $C_T$ for the rounded three-prime sample, with the original count denominator. For any probability law $\mu$ on the gap plane and any eventually consecutive prime schedule, [`threePrime_gap_weak_iff_gaussian`](Analysis/ThreePrimeGapConvergence.lean) proves

$$
 P_T\Rightarrow\mu
 \quad\Longleftrightarrow\quad
 \int_{\mathbb R^2} e^{-\|t\|^2}
     |C_T(t)-\varphi_\mu(t)|^2\,dt\longrightarrow0 .
$$

More generally, `gap_pair_weak_iff_weighted` allows any integrable, almost everywhere positive weight for a measure positive on every nonempty open set. It accepts any measurable reconstruction with vanishing uniform error. The proof uses tightness of $P_T$. Along a subsequence converging to $\nu$, `gap_pair_weighted_limit` identifies the limit of the error with the weighted energy between the two characteristic functions. Zero energy forces equality everywhere by continuity, and hence $\nu=\mu$.

[`threePrime_gap_weak_iff_probe`](Analysis/ThreePrimeGapProbe.lean) gives the physical version. Choose one $G\in L^2$ nonzero almost everywhere and a homeomorphism $L$ of the frequency plane. The inverse Fourier transform of $G(t)(C_T(Lt)-\varphi_\mu(Lt))$ tends to zero in $L^2$ exactly when $P_T\Rightarrow\mu$. For the conventional Fourier kernel take $L(t)=-2\pi t$. No hypothesis on simplicity, RH or pair correlation is used. **Open** is showing the error vanishes for a specified target such as the sine-Palm gap law.

### One-sided tests against the sine-Palm gap law

Let $\mu$ be the law of $(-z_{-1},z_1)$ for a two-sided sine-Palm model, and write

$$
 L_P(i,j)=\mathbb E_P e^{-iX-jY},\qquad
 M_P(i,j)=L_P(i,j)-L_P(i+1,j)-L_P(i,j+1)+L_P(i+1,j+1)
$$

for nonnegative integer orders $i,j$ and nonnegative gaps. Each sample contributes the product $e^{-iX}(1-e^{-X})e^{-jY}(1-e^{-Y})$. For a positive gap these factors are geometric probabilities indexed by the order. A zero gap contributes zero.

[The Gaussian limit](Analysis/SinePalmLaplaceTest.lean) is equivalent to
$\liminf_{T\to\infty} M_{P_T}(i,j)\ge M_\mu(i,j)$ for every fixed pair.
The sine-Palm assumption specifies the target alone. The proof applies a
[discrete maximum principle](Analysis/GapLaplaceOrder.lean) to each subsequential limit,
then [Stone-Weierstrass](Analysis/GapLaplaceDetermination.lean) on the closed unit square.
Strict positivity is required only of the reference law. No spacing convergence assumption on the zeros enters the proof.

For $m,n\le K$, [finite truncation](Analysis/GapLaplaceTruncation.lean) gives

$$
 |L_{P_T}(m,n)-L_\mu(m,n)|\le
 \sum_{i,j<K}[M_\mu(i,j)-M_{P_T}(i,j)]_+
 + L_\mu(K,0)+L_\mu(0,K)-L_\mu(K,K).
$$

[The actual finite-height estimate](Analysis/ActualGapLaplaceBound.lean) is
$L_{P_T}(i,j)\ge\exp(-(i+j)c_T)$ for $T\ge1$ with $N(T)>2$,
where $c_T=T\log T/(2\pi(N(T)-2))\to1$.
[The corner estimate](Analysis/SinePalmLaplaceTail.lean) bounds the sum of positive shortfalls
over every finite rectangle starting at $(k,k)$ by $C/k^8$ for $k\ge1$, uniformly in height.
It follows from eighth-order repulsion of the model and nonnegativity of the actual tests.

[A lower bound for each mixed difference](Analysis/ModerateGapLaplaceTest.lean) follows
from the count of pairs with $X,Y\ge c>0$. If that count divided by $N(T)$ has lower
limit at least $q>0$, then

$$
 \liminf_T M_{P_T}(i,j)\ \ge\ q(1-e^{-c})^2\exp(-(i+j)/q).
$$

The finite estimate uses only the observed count and $c_T$. The density input
$\text{ModerateDensity}(c,q)$ is explicit in the Lean corollary. For example,
[Angón, Ross, Tang and Zhao, Theorem 1](https://arxiv.org/abs/2610.22927)
report a bound allowing $c=1/4$ and $q=0.345$. Their density proof is external to this development.

The [two marginal bounds](Analysis/SinePalmLaplaceMarginal.lean) and
[full exterior estimate](Analysis/GapLaplaceCertificate.lean) give, for $K\ge1$,

$$
\sum_{\max(i,j)\ge K}[M_\mu(i,j)-\mathrm{gapTest}_T(i,j)]_+
\le L_\mu(K,0)+L_\mu(0,K)-L_\mu(K,K)
\le \frac{4\pi^2}{3K^3}-L_\mu(K,K).
$$

The finite quantity $E_K=1-\sum_{i,j<K}\min(M_\mu,M_{P_T})$ equals the interior
shortfall plus this exact model exterior. It decreases with $K$ and bounds
the Laplace error at **all** integer orders by enlarging the truncation square.
[Tensor Bernstein approximation](Analysis/GapBernsteinTransfer.lean) and
[bounded Lipschitz tests](Analysis/GapBoundedLipschitz.lean) bound the gap-law
distance by $A+B$, where
$A=9^dE_K+2(1-\mathrm{jointGapCDF}(R,R)+2c_T/R)$ and $B=2e^R/\sqrt d$.
Here $d\ge1$, $R>0$, $T\ge1$ and $N(T)>2$.
[Fourier transfer](Analysis/GapGaussianCertificate.lean) gives the
[finite Gaussian estimate](Analysis/GapTableConvergence.lean)
$2\pi(A+B+(\log 2)T/N(T)+2/N(T))^2$ for the rounded sample.
For any $K(T)\to\infty$, vanishing of $E_{K(T)}$ is equivalent to the
one-sided tests and hence to vanishing of that integrated discrepancy.
[Details and additional paper estimates](GAP_LAPLACE_CERTIFICATE.md) include
an alternative bound without a physical cutoff.

**Open.** The remaining arithmetic obligation is the fixed-order lower
comparison for each mixed test on actual consecutive gaps, including the
low orders. Lower bounds for the four individual transforms do not control
their signed mixed difference. RH, GRH, ERH and simplicity are insufficient
for the arguments here to discharge this obligation.

## Finer reconstruction from the same three primes

For the original rounded sample let $d,e$ denote the signed displacements in the two ordinate frequencies. With zero-based indexing, [`roundedThreePrimeSample_signed_cost`](Analysis/AdjacentGapRoundingCost.lean) bounds the error by

$$
 \frac1N\sum_{0\le j<N-2}\min(2,|d g_j+e g_{j+1}|)
 \le \frac{\log(r/p)}{2}\frac{T-\gamma_0}{N}.
$$

This retains cancellation between the displacements. At $N=0$ the formal expressions use total division and the cutoff ordinate convention.

For any **fixed** $p<q<r$ and $\varepsilon>0$, [`exists_independent_gap_mesh`](Analysis/ThreePrimeGapMesh.lean) finds two integer combinations of the log ratios with $0<h_2<h_1<\varepsilon$ and no integer relation. Choose $h_1<\log(q/p)$ by density, then take the remainder of $\log(q/p)$ modulo $h_1$ as $h_2$. In the first word the second coefficient is nonzero, which gives independence. The words work at all heights. `gapMeshSample_eq` identifies the literal three-ordinate sample, and `exists_gap_mesh_uniform_error` bounds its rounded error by $\varepsilon T/N$. This changes the two words. There is no uniform bound on the integer exponents. `standard_gap_mesh` and `roundedGapMesh_standard` recover the original coordinates.

For $B=(h_1+h_2)(T-\gamma_0)/(2N)$, [`IndependentGapMesh.haar_energy` and `IndependentGapMesh.physical_energy`](Analysis/ThreePrimeGapMeshEnergy.lean) prove the two identities below. With $E$ the multiplier error and $m$ the rounded cell, assume each absolute cell mass is finite and these masses are square summable. In the second identity take any $f\in L^2$ and any measurable pair of frequency coordinates.

$$
 \|\mathrm{Haar\ error}\|_2^2
 =\sum_z\left|\sum_{m(i)=z}a_iE_i\right|^2
 \le B^2\sum_z\left(\sum_{m(i)=z}|a_i|\right)^2,\qquad
 \|\mathcal F^{-1}(\widehat f E)\|_2^2
 =\int|\widehat f|^2|E|^2\le B^2\|f\|_2^2 .
$$

## Parseval for two adjacent unfolded gaps

For a consecutive prime triple, put \(U=z_q/z_p\) and \(V=z_r/z_q\). The outer prime exponents of \(U^kV^\ell\) are \(-k\) and \(\ell\). Distinct pairs give orthogonal Haar characters. All mixed Haar moments vanish except at \((0,0)\). A common translation of the three chronological ordinates leaves each resonant mode unchanged.

- `threePrime_gap_parseval` constructs the countable Haar series with square-summable coefficients and computes its squared norm. `threePrime_gap_reconstruction_L2` bounds the squared mean error by \(((\log 2)T/N(T))^2\sum_i |a_i|^2\) for distinct rounded integer order pairs. Repeated pairs must be grouped before orthogonality can be applied.
- `threePrime_gap_physical_plancherel` proves the physical-space smoothing estimate on every finite-dimensional real Euclidean space. For the empirical measure of neighboring unfolded gaps, use test frequencies \((-2\pi t_1,-2\pi t_2)\). The inverse Fourier transform of the multiplier error times the Fourier transform of a smoothing function \(f\) has norm at most \((\log 2)T\|f\|_2/N(T)\). All frequency pairs are admitted.
- `unfoldedAdjacentGapTransform_lipschitz` gives the actual characteristic function a Lipschitz constant \(T\log T/(2\pi N(T))\) in the sum of the two frequency displacements. This tends to one. To identify a proposed continuous characteristic function, it suffices to determine the rounded arithmetic limits on rational frequency pairs for one fixed consecutive prime triple, for instance \(2,3,5\). The empirical mass is \((N(T)-2)_+/N(T)\to1\).
- **Written consequence for simplicity.** If the first gap marginal has a weak limit with no atom at zero, the fraction of exact zero gaps tends to zero by the closed-set upper bound. At a repeated height with \(m\ge2\) copies, \(m\le2(m-1)\), and \(m-1\) internal gaps vanish. Every exceptional copy (off-line or multiple) has a companion at its height by `exceptional_has_companion`. Deleting the last internal gap in the two-gap sample costs at most one occurrence. The proportion of simple critical-line zeros therefore tends to one.

A finite-height example shows what the fixed-word Haar limits can determine. Take the arithmetic grid \(\gamma_j=2\pi j/\log T\) up to \(T\). For each fixed nonzero word frequency \(\lambda\), the normalized geometric sum is \(O_\lambda(T^{-1})\), so the one-point prime phases have the same Haar limit. At any fixed index lag the two phases approach the common diagonal. Every unfolded gap on this grid equals one. This example concerns leading fixed-word equidistribution. Zeta-specific moving estimates carry additional arithmetic information.

**Open.** The moving-order arithmetic correlation at the actual zero occurrences has to be evaluated. The neighboring gaps seen from a typical point of the sine process and its factorial pair density are distinct statistics. Full ordinary positive-gap PCC requires control of all ranks with sufficient tail control.

[Three-prime gap Parseval and Plancherel](Analysis/ThreePrimeGapParseval.lean) · [Actual rounded correlation](Analysis/ActualThreePrimeAdjacentGaps.lean) · [Companion of every exceptional zero copy](Analysis/ActualZeroCollisionDensity.lean)

## Three consecutive primes and two neighboring zero gaps

For actual chronological zero copies \(\gamma_j\), put \(g_j=\gamma_{j+1}-\gamma_j\), \(X_j=(\log T)g_j/(2\pi)\), and \(N=N(T)\). All sums use \(j<N-2\) and normalization \(1/N\), so the two terminal incomplete triples are omitted.

For any ordered primes \(p<q<r\), the fixed off-diagonal sample \(p^{i\gamma_j}q^{-2i\gamma_{j+1}}r^{i\gamma_{j+2}}\) averages to zero at count normalization. Its total frequency is \(\log(pr/q^2)\). At height normalization the same conclusion follows from `VanishingCutoffGapEnergy`. Fujii's unconditional second-moment bound gives this input in ordinary mathematics. **Open in Lean** is its analytic provider.

The resonant prime character with orders \(k,l\) is exactly \(\exp(i k\log(q/p)g_j+i l\log(r/q)g_{j+1})\). Fixed orders have limiting average one. For a prescribed unfolded frequency pair \((\xi,\eta)\), take \(k,l\) to be the nearest integers to \(\xi\log T/(2\pi\log(q/p))\) and \(\eta\log T/(2\pi\log(r/q))\). The prime average differs from \(N^{-1}\sum_{j<N-2}e^{i(\xi X_j+\eta X_{j+1})}\) by at most \(T\log(r/p)/(2N)\). Bertrand's theorem bounds this by \((\log 2)T/N\) uniformly in the consecutive triple, including primes and frequencies moving with height. Finite trigonometric tests inherit the bound times the sum of the absolute coefficients. The limiting microscopic values of these moving three-prime correlations are open.

[Three-prime reconstruction](Analysis/ActualThreePrimeAdjacentGaps.lean) · [Fujii's consecutive-gap moments](https://www.jstage.jst.go.jp/article/pjab1945/51/10/51_10_741/_pdf)

## Actual chronological prime pairs and countable diagonal Haar Parseval

Let \(z(t)=(p^{it})_{p\ {\rm prime}}\), let \(H\) be normalized Haar on the full product of prime circles, and let \(\Delta(z)=(z,z)\). `primeHaar_translation` identifies translation invariance of the one-point limit. `tendsto_chronologicalPairAverage` gives, for every continuous \(F\) and nonnegative integer lag \(k=o(\log T)\),
\[
  \frac1{N(T)}\sum_{j<N(T)-k}F(z(\gamma_j),z(\gamma_{j+k}))
    \longrightarrow \int F\,d(\Delta_*H).
\]
Indices start at zero. The finite range contains genuine pairs, repeats each ordinate according to its zero occurrences, and omits terminal pairs. The average of the unscaled height differences is at most \(kT/N(T)\).

For a uniformly sampled valid start $K$ and an independent uniform occurrence $J$, `tendsto_chronologicalIndependentLaw` gives $(\beta_K,Z_K,Z_{K+k},Z_J)\Rightarrow(1/2,U,U,V)$ for $k=o(\log T)$. The start probability uses $1/(N(T)-k)$, and the independent label uses $1/N(T)$. Both retain analytic multiplicity. The variables $U,V$ are independent Haar points of the entire countable prime torus. [Four-coordinate law](Analysis/ActualPrimeChronologicalJointLaw.lean)

[`tendsto_adaptiveRankLaw_sparse`](Analysis/SparseChronologicalHaar.lean) gives the marked Haar limit for countably many start-dependent offsets bounded by $k=o(\log T)$ except on a vanishing fraction of the $N(T)-k$ starts. The exceptional offsets can be arbitrary. When they go beyond the list the cutoff convention returns $T$. The finite estimate `rankLaw_sparse_error` charges at most twice the exceptional fraction times the uniform test norm.

On the diagonal, two prime words concatenate into one. Frequencies are indexed after this restriction, so equal restricted characters are grouped. `diagonalHaar_parseval` constructs the unconditionally convergent \(L^2(\Delta_*H)\) sum from square-summable coefficients and identifies its squared norm. `diagonal_centered_sample` connects its multiplier to the actual signed zero sample. `eventually_diagonal_fmz_fractional` transfers the uniform fractional FMZ rates to square sums with unrestricted prime supports.

For a fixed prime $p$, `tendsto_consecutive_primePower_parseval` averages the squared modulus of a finite polynomial in the phases at successive zero occurrences over the $N(T)-1$ valid starts. Its limit is $\sum_d |\sum_{a-b=d}c_{a,b}|^2$, including negative differences and the constant mode. Each zero contributes its analytic multiplicity. [Consecutive prime-power Parseval identity](Analysis/ConsecutivePrimePowerParseval.lean)

`moving_primePower_parseval_error` bounds the difference between actual lag energy and its full grouped empirical expansion by the chronological error and the terminal fraction. `eventually_grouped_fmz_loglog` gives the signed prime-power bias and an unconditional quadratic logarithmic weight. `tendsto_moving_primePower_parseval_loglog` allows grouped bandwidth $H=o(\log T/\log\log T)$ for bounded coefficient mass, vanishing terminal fraction, and lag-weighted second-slot moment $o(\log T)$. `tendsto_moving_primePower_parseval_of_selberg` extends the bandwidth to $H=o(\log T)$ under `UniformSelbergDensity a` for any positive `a`. The slope-one provider is now available in [ActualSelbergOne](Analysis/ActualSelbergOne.lean). `unfoldedBlockLaw_iff_critical_energies` identifies weak convergence to a specified probability law with the two rounded energy limits for every frequency. Convergence to the sine-Palm gap transforms remains open. [Proof and bandwidth ranges](Analysis/MovingPrimePowerParseval.md) · [Finite-energy estimates](Analysis/MovingPrimePowerParseval.lean) · [Grouped FMZ bounds](Analysis/GroupedPrimePowerFMZ.lean) · [Block energies and Lévy criterion](Analysis/CriticalPrimeGapEnergy.lean)

For reduced word ratios put $W=1+\log n+\log m$. The pure square weight $W^2$ is unconditional by [`uniformSelbergDensity_one`](Analysis/ActualSelbergOne.lean) and [`tendsto_diagonal_fmz_pure`](Analysis/DiagonalFMZSquareTail.lean). The same module gives the weaker fixed-test tail condition $x\sum_{W_i^2>x}|a_i|^2\to0$ with square summability.

### Moving words, collisions and a truncated tail

[`diagonalHaar_summable_iff`](Analysis/DiagonalFMZMoving.lean) proves that unconditional summability in $L^2$ for distinct diagonal frequencies is equivalent to square summability of the coefficients. For repeated modes, `diagonalHaar_multiplier_exact` retains the signed total $b_i=\sum_{m(j)=i}a_j$ inside each mode. With bounded multiplier $D$ the squared norm is exactly $\sum_i |b_i|^2|D_i|^2$. Absolute cell masses must be finite and square summable at each sufficiently large height to apply this ungrouped series result.

Both mode assignment and words may change with height. Write $J=(\log T)^2$. Choose $0\le r_T\le J$. The theorems `tendsto_diagonal_fmz_moving` and `tendsto_diagonal_fmz_colliding` give strong convergence of the translated remainder to zero if

$$
 \frac{r_T^2}{J}\sum_i |b_{T,i}|^2\to0,\qquad
 x\sum_{W_{T,i}^2>x}|b_{T,i}|^2\le A_T
 \quad(r_T\le x\le J),\qquad A_T\to0 .
$$

Only the signed mode totals enter these limits. The capped second-moment estimate bounds the squared error by $16K^2$ times the sum of the first budget and $A_T$, with the uniform multiplier constant $K$. For example, bounded coefficient energy and support in $W\le H_T=o(\sqrt{\log T})$ suffice by taking $r_T=H_T^2$ and $A_T=0$.

[Infinite diagonal Fourier estimates](Analysis/InfiniteDiagonalFMZ.lean) · [Chronological prime pairs](Analysis/ActualPrimeChronologicalHaar.lean) · [Ford, Meng and Zaharescu](https://arxiv.org/abs/1511.06814) · [Baluyot, Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320)

## Haar mean-square error for translated FMZ tests

For a finite prime set $P$, let $r_T(k)$ be the actual character sampling error after subtracting the Haar term at count normalization and the signed prime-density term at height normalization. For distinct restricted modes $k_i|_P$, translating a Fourier polynomial by $z$ multiplies its $i$-th coefficient by $\chi_{k_i}(z)$. Its exact Haar mean-square error is $\sum_i |a_i|^2|r_T(k_i)|^2$. For $0\le s\le2$ the unconditional bound is

$
K^2\left(\frac{(\log\log T)^s}{(\log T)^{s-1}}\right)^2
\sum_i |a_i|^2 W_P(k_i)^{2s},
\qquad
W_P(k)=1+\sum_{p\in P}|k_p|\log p.
$

One constant and one eventual height work for all finite prime sets, mode families and $s$. For $s>1$, moving families have vanishing mean-square error whenever the displayed rate squared times the weighted coefficient square sum tends to zero. Haar averaging over the prime torus and averaging the center of unfolded zero counts are different operations. [Lean proof](Analysis/ActualPrimeTorusFMZTranslation.lean) · [Ford, Meng and Zaharescu](https://doi.org/10.1112/blms.12001)

## Microscopic sampling of Fourier modes and increment characters

[ActualZeroMicroscopicFMZ](Analysis/ActualZeroMicroscopicFMZ.lean) proves the
scaled clipped increment limit for every fixed rational logarithmic ordinate
frequency. The finite Fourier bound quantifies the first absolute frequency
moment needed for a nonvanishing sampled increment.

[MontgomerySampledModularTrace](Analysis/MontgomerySampledModularTrace.lean)
proves mean concentration of each discrepancy character at the character of
the negative width. The same module proves that one sine harmonic of the
forward integer count at modulus `(Ncount 0 T + 1)^2` recovers the ordinary
positive-gap mass to within `(2π)^2/(6D)`, uniformly over positive widths.
The sine-kernel limit of this harmonic is open. The error for subunit physical
widths when the upper clipping is removed is bounded in
[MontgomerySampledArgumentError](Analysis/MontgomerySampledArgumentError.lean).
The [signed-probe note](RIEMANN_SIGNED_PRIME_PROBE_CESARO_20261125.md#microscopic-fourier-characters-and-a-modular-count-criterion)
gives the slowly growing modulus refinement using the published third row moment.

## Circle transport from the centered counting primitive

[OrdinateCircleTransport](Analysis/OrdinateCircleTransport.lean) keeps the exact signed interval count for arcs that cross the origin and for repeated fractional parts. The integration identity `signed_lipschitz_primitive` holds for every Lipschitz real representative with equal endpoint values. Any real centering constant disappears. Thus `actual_ordinate_lipschitz_test` bounds the count-normalized test error at every real slope by the absolute integral of the centered primitive divided by the actual zero count.

**Conditional research reduction.** If the unnormalized centered primitive has an eventual first absolute moment at most a fixed multiple of the height, `actual_ordinate_transport_rate_of_primitive` and `actual_dyadic_ordinate_transport_rate_of_primitive` give a common reciprocal-logarithm bound for every periodic one-Lipschitz potential, at cumulative and dyadic heights. Both include the actual Riemann–von Mangoldt count denominator. The arithmetic moment premise is explicit. The integration identity itself has no zero-density or RH hypothesis.

A further finite criterion in [OrdinateCircleTransport](Analysis/OrdinateCircleTransport.lean) recovers the unsmoothed signed primitive from two translated box means and upper excess on short positive arcs. At a prescribed endpoint only the adjoining right and left increments enter. With excess at most `e` and box errors at most `δ`, the pointwise error is at most `e + δ` and the signed error on every half-open arc is at most `2 * (e + δ)`. Conversely a uniform primitive error `r` and a target increment modulus `η` imply an excess at most `2 * r + η`. The required upper excess for zeta-zero arcs remains an arithmetic premise.

## Sharp dyadic Wasserstein bounds from first moments (25 November 2026)

[DyadicZeroWasserstein.lean](Analysis/DyadicZeroWasserstein.lean) uses the
sum of the two real distances and the unit-period circle distances.

- **Established.** `eventually_horizontal_add_height_lower` gives the full
  empirical mean horizontal displacement plus c/log U for every
  c < 3/4 − log 2, with no analytic premise. The height-only consequence
  follows for every fixed finite P, including the empty set.
- **Established prime-dependent lower bounds.** The first cosine and finite
  Fejér witnesses give `primeCosine_le_liminf_scaled_wasserstein` and
  `primeTent_le_liminf_scaled_wasserstein` for the Lipschitz-dual distance.
  The tent coefficient sums its positive odd harmonics. Theorem
  `isGreatest_prime_marginal_pairing` computes the corresponding signed
  marginal norm. The prime-cutoff asymptotic in
  `primeTentConstant_realCutoff_asymptotic` has leading coefficient 4/π²
  on the square-root scale. The height, degree and prime-cutoff limits are
  taken in that order. These declarations concern one zero occurrence.
- **Conditional research reduction.** `sharp_wasserstein_of_firstMoments`
  uses the actual dyadic first absolute horizontal moment, the first
  absolute short-prime residual moment, and a trace approximation only
  for the selected P. The transport variant adds eventual duality for the
  actual two measures. The older entry points specialize these declarations.
- **Open in Lean.** Construct the two first-moment providers and fixed-P
  Jackson traces. For the coupling form, formalize compact duality or
  provide the actual-pair equality. The classical proofs, the independent
  rational Landau route, the explicit prime-dependent lower constant, and
  the exact empty-P centered limit are in the
  [Wasserstein proof](WASSERSTEIN_DYADIC_FIRST_MOMENTS_20261125.md).

## Unconditional logarithmic Wiener endpoint and global pair differences

In `Analysis/ActualPrimeTorusFMZInterpolation.lean`, `eventually_centeredRationalOrdinate_logWeight` bounds every signed rational-mode remainder by a single height-independent multiple of `w(1 + log w)`. Here `w = 1 + |log n + log m|`. The proof combines the linear and quadratic interpolated estimates. `tendsto_rational_fourier_series_of_logWeight` and `tendsto_centered_fourierSeries_div_poisson_of_logWeight` give unconditional signed FMZ convergence under this weighted first moment. On the finite prime torus the height is exactly `1 + Σ |k_p| log p`. On one prime, coefficients `2^(-j)/j^3` at frequencies `2^j` satisfy the new summability test and fail every previously stated `1+ε` moment.

In `Analysis/ActualZeroLoglogRate.lean`, `distinctCopyDifferenceMode_eq` exactly factors the sum over different zero occurrences into the squared one-point mode minus the count. Equal ordinates of different occurrences remain. `tendsto_distinctCopyDifferenceMode_rational` evaluates every nonconstant rational logarithmic difference mode at scale `T²`. Its coefficient is `|rationalFMZMain|²`. `tendsto_distinctCopyDifferenceMode_nonresonant` gives zero for each positive frequency outside the logarithms of the natural numbers. `distinctCopyDifferenceMode_error_bound` bounds the normalized pair error by `E(2|z| + E) + N(T)/T²`, with one-point error `E` about coefficient `z`. These are global fixed-frequency limits. The signed microscopic argument increments in `MontgomerySampledArgumentError.lean` remain open.

The published Selberg density estimate in [Ford–Zaharescu, Lemma 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf), supplies the paper-level input for a pure first Wiener moment. The Lean declaration with that moment uses `UniformSelbergDensity a` at any positive slope. For general exponentially separated active frequencies, the accompanying Compact Orbit analysis gives the sufficient Fourier-tail tests `F(J) = o(1/J)` for the signed zero statistic and `F(J) = o(1/J²)` for global pair differences, where `F(J) = Σ_{‖k‖∞>J} |a_k|`. Those two general-vector tail arguments are literature-based and have no Lean declaration in this checkpoint.

## Unconditional finite prime-torus sampling (19 November 2026)

The actual character, polynomial, and Poisson-density limits now follow from `tendsto_centeredRationalOrdinate_div` for positive numerator and denominator. The homogeneous Gram and degree-zero polynomial limits inherit this proof. The signed finite Fourier coefficients and multiplicities are retained. The corrected and uncorrected energy bounds are recorded in the [Plancherel catalog](THEOREM_CATALOG_PLANCHEREL_20261028.md).

## Growing primorial characters (19 November 2026)

For primes up to `X` with exponents of absolute value at most `B`, `primeModeWeight_le_chebyshev` gives the weight `1 + B θ(X)` as an upper bound. The all-ones character attains `1 + θ(X)`. The unconditional `eventually_primeCharacterRemainder_chebyshev` and `tendsto_moving_primeCharacterRemainder_chebyshev` allow the cutoff, subset and exponent budget to vary together. At `X = (log T)^(1/3)`, `eventually_primorial_boundedMode_FMZ` and `primorialCharacter_sample_div_isBigO` give error `O((log log T)^2 / (log T)^(1/3))`. These declarations are in `Analysis/ActualPrimeTorusFMZPrimorial.lean`.

## Dyadic joint zero-coordinate Wasserstein rate (19 November 2026)

The sampling window is `(U,2U]` with analytic multiplicity. The sum metric combines the real part, relative height and the prime angles. The target is the product of the critical-line point mass, uniform relative height and product Haar. The rate is a **conditional research reduction** in `Analysis/DyadicZeroWasserstein.lean`.

- `sharp_wasserstein_product` and `sharp_wasserstein_nu` give the same two-sided order, including the empty prime set. `sharp_transport_product` specializes the same result to the infimum over couplings using compact-support Kantorovich–Rubinstein duality.
- `height_bias` gives the signed height numerator with main term `U * (3/4 - log 2) / (2*pi)` and logarithmic error. `height_mean_limit` gives the normalized coefficient `3/4 - log 2`.
- `horizontal_sum` uses the existing first-displacement-moment theorem. `prime_polynomial_bound` bounds the whole short prime polynomial uniformly using integer-log separation for outside primes.
- **Open Lean providers.** Classical cumulative Riemann–von Mangoldt, Selberg's uniform one-quarter density and short-prime approximation, and the positive finite-torus Jackson approximation at arbitrary degree. The coupling formulation additionally takes classical compact-support Kantorovich–Rubinstein duality. `tensorJackson_of_degree` verifies the logarithmic bandwidth choice. `shortPrimePrimitive_of_sixteenth` converts the published sixteenth moment and cumulative count estimate into the dyadic primitive bound. The sources and exact hypotheses are recorded beside the declarations.

For exact Haar Plancherel, the A2 algebra, actual-zero Gram identities, and uniform
energy sampling, see [the Plancherel supplement](THEOREM_CATALOG_PLANCHEREL_20261028.md).

For the Pareto/von Mangoldt equations, ordinate RH criteria, the conductor-124
error bound and the mixed projection of the packet at two, see [the normal-equations catalog](THEOREM_CATALOG_PARETO_ORDINATE_NORMAL_20261118.md).

## Ramanujan sums sampled at actual zeta ordinates (17 November 2026)

All height cutoffs use the analytic multiplicities of the positive-height
nontrivial zeros of the actual Riemann zeta function.

| Lean declaration | Mathematical status and scope |
| --- | --- |
| `tendsto_landau_div_of_nonresonance`, `tendsto_primeRoot_landau` | Proved without a density hypothesis. The centered Landau sum at frequency `(n/d) log p` has its explicit signed prime-power coefficient, including zero when `d ∤ n`. |
| `ramanujanSum_eq_reduced_phases` | Proved for every positive conductor. The existing divisor formula equals the sum of primitive additive characters, including conductor one. |
| `tendsto_angularLaw_haar`, `exists_ordinate_sequence_all_harmonics` | `fixedStripConcentration_of_sublinearHorizontalEnergy sublinearHorizontalEnergy` supplies `FixedStripConcentration`. Haar convergence yields actual ordinates of unbounded height approaching each angle, simultaneously for every integer harmonic. |
| `exists_ordinate_ramanujan_P_and_Q` | Under the same hypothesis, one family of zero sequences converges to the Ramanujan profile in the full squared norms of both physical probability weights. |
| `exists_common_ordinate_ramanujan_of_dvd` | Under fixed-strip concentration, one actual ordinate sequence at the angle `2π/L` handles all `q ∣ L`, residues, harmonics, and summable physical weights through the integer multiplier `(L/q)an`. |
| `tendsto_ordinateDivisorProbe`, `tendsto_ramanujanSum_ordinateProbes`, `tendsto_ramanujanPacket_ordinateProbes` | `sublinearHorizontalEnergy` supplies the required energy limit. The height-normalized ordinate modes recover divisibility, the Möbius sum, and its signed physical prefix. The full-sum formula is for each fixed index. |

The first-order hypothesis says the fraction of zeros outside any fixed strip
about the critical line tends to zero. The order-`T` hypothesis says the
multiplicity-weighted sum of squared horizontal displacements is `o(T)`.
The second implies the first by `fixedStripConcentration_of_sublinearHorizontalEnergy`.
`sublinearHorizontalEnergy_of_inghamDensityBound` supplies both from Ingham's
inclusive estimate with its fifth logarithmic power. The existing
`sublinearHorizontalEnergy_of_uniformSelberg` supplies them from a uniform
Selberg estimate at any positive exponent. Hlawka and Ford–Zaharescu
establish the respective ordinate conclusions in the literature.

The unconditional theorem `ActualZeroOrdinate.sublinearHorizontalEnergy`
now supplies the height-normalized energy limit. Its proof uses
`uniformLogLossDensity_quarter_four`, which gives, uniformly for
$1/2\leq\sigma\leq1$ and all sufficiently large $T$,
$$
N(\sigma,T)\ll T(\log T)^4\exp[-(\sigma-1/2)\log T/4].
$$
The four-sided Cauchy identity for the Möbius mollifier error, the actual
critical-line mixed moment, and the local zero-count bound supply this estimate.
The actual Ingham theorem also supplies the away-line density input. The
uniform single-logarithm Selberg estimate still requires near-line control.
[Ingham density theorem](THEOREM_CATALOG_INGHAM_DENSITY_20261117.md) ·
[Contour identity](Analysis/ActualZeroDensityCauchyDetector.lean) ·
[Estimate at a zero](Analysis/ActualZeroDensityCauchyObservation.lean) ·
[Density and energy theorems](Analysis/ActualZeroCauchyDensity.lean)

[Fixed real frequencies](Analysis/ActualFixedFrequencyLandau.lean) ·
[Angular sampling](Analysis/ActualOrdinateAngularLaw.lean) ·
[Ramanujan phase limits](RH/RamanujanOrdinatePhases.lean) ·
[Prime-root Fourier coefficients](RH/RamanujanOrdinateFMZ.lean)

## Unconditional rates and one-period reconstruction

Write $L=\log T$, $\ell=\log L$, and $r(T)=\ell^2/L$. Combining the total
zero count near the central line with the Cauchy density bound farther out
gives a right-tail estimate $\ll TL\exp(-Lt/(8\ell))$. Integrating the tail
gives $E(T)/T\ll r(T)$. The reflected ordinate-to-Landau error divided by
$T$ is $O(u^2r(T))$ uniformly for $|u|\le L/(16\ell)$. In particular it tends
to zero for every moving frequency satisfying $u(T)^2r(T)\to0$.
For fixed positive $u$, the centered contour contributes
$O_u(\log^2(T+3)/T)$ after subtracting its identified main term.

| Lean declaration | Scope |
| --- | --- |
| `eventually_ordinate_landau_loglog_band`, `tendsto_ordinate_landau_of_moving_loglog` | Uniform transfer of actual ordinates, with multiplicity, over the growing band. |
| `eventually_rational_ordinate_loglog_band` | Uniform arithmetic remainder $O(1/L+u^2r(T))$ for $u=\log(n/m)$, $1\le m<n$, $\log n\le L/8$ and $u\le L/(16\ell)$. |
| `eventually_centeredRationalOrdinate_remainder_loglog` | Unconditional signed FMZ remainder bounded by $Cr(T)$ times squared logarithmic height, uniformly over all positive numerator and denominator pairs. The diagonal vanishes exactly. |
| `eventually_fourierSeries_remainder_loglog`, `tendsto_moving_fourierSeries_remainder_loglog` | One unconditional bound for every finite prime set and every absolutely summable squared-height Fourier test. Moving tests converge when their squared-height Wiener mass times $r(T)$ tends to zero. |
| `ramanujanOrdinateApprox_sub_eq`, `ramanujanOrdinateApprox_error_isBigO` | Exact signed divisor-probe error identity and an unconditional $O_{p,q,n}(r(T))$ rate for the original height-normalized sum. |
| `ramanujanPacket_ordinate_error_isBigO` | Same-height signed prefix at any fixed cutoff. |
| `periodicOrdinatePacket_error_le_one_period`, `eventually_periodicOrdinatePacket_uniform` | One period reconstructed from harmonics $1,\ldots,q-1$ controls all physical coordinates and all successive differences with an $O_{p,q}(r(T))$ error. |
| `eventually_periodicOrdinatePacket_weighted_sq` | For every nonnegative summable weight, the full squared error is at most $(\sum_k w_k) C_{p,q}^2r(T)^2$ with a common height threshold. |
| `eventually_round_periodicOrdinatePacket` | For every sufficiently large $T$, rounding real parts recovers every integer packet value and every positive harmonic Ramanujan sum simultaneously. |
| `exists_cofinal_round_periodicOrdinatePacket` | One increasing sequence of height thresholds works at stage $N$ for all primes and conductors up to $N$ and every coordinate. |

The uniform reconstruction fixes $p$ and $q>1$ and reduces the physical
coordinate modulo $q$ before taking the prefix. The raw divisor probe has a
fixed-harmonic estimate. The rounding threshold is existential.
[Horizontal concentration and transfer](Analysis/ActualZeroLoglogRate.lean) ·
[Quantitative reconstruction](RH/RamanujanOrdinateRate.lean)

### Sharper energy and signed horizontal harmonics (18 November 2026)

| Lean declaration | Status and scope |
| --- | --- |
| `eventually_horizontalEnergy_ratio_le_ingham` | Unconditional. Writing $r(T)=(\log\log T)^2/\log T$, the upper limit of $E(T)/(Tr(T))$ is at most $9/(8\pi)$. |
| `eventually_horizontalHarmonic_loglog_bounds` | Unconditional. One height threshold and common prefactor control every even horizontal moment and every signed Taylor remainder. After keeping the quadratic moment, the normalized remainder is $O(u^4(\log\log T)^4/(\log T)^3)$ in the stated band. |
| `ConreyBaluyotDensityHypothesis.horizontalTaylorBand` | Conditional on the uniform density family proved in Baluyot's thesis. Every fixed band $|u|\le b\log T$ with $b<8/7$ admits the full signed Taylor expansion with a geometric remainder in the order. |

The multiplicity-weighted phase moments remain in the exact expansion
`horizontalTaylorPolynomial_eq_moments`. The magnitude bound applies to
the complete signed remainder.
[Ingham energy estimate](Analysis/ActualZeroInghamHorizontalEnergy.lean) ·
[Harmonic rates](Analysis/ActualZeroHorizontalHarmonicRate.lean) ·
[Baluyot, Theorem 1.2.1](https://hdl.handle.net/1802/32855)

## Uniform recovery in the prime-two band

Set $a=\log 2$ and fold the harmonic $n$ for a divisor $d$ to frequency
$a(1-(n\bmod d)/(2d))$. This is the original prime-root orbit with
denominator $2d$ and harmonic $2d-(n\bmod d)$.
The positive-height zero sum uses analytic multiplicity throughout.

| Lean declaration | Scope |
| --- | --- |
| `landauSum_add_primeTwoLandauKernel_eq_complete` | Exact signed contour identity at an arbitrary cutoff, retaining the full moving prime-two kernel and both endpoint corrections. |
| `eventually_primeTwoOrdinateProbe_profile_bound` | On $a/2\le u\le a$, the normalized probe has the main term $e^{2u}K_{0,T}(u-a)/(4T)$ and a uniform error of order $r(T)+\log^2(T+3)/T$. |
| `tendsto_primeTwoOrdinateProbe_scaled` | At $u=a-x/T$ for $x\ge0$, the limit is $K_{0,1}(-x)$, including its value one at $x=0$. |
| `eventually_single_folded_ordinate_ramanujan` | A single rounded probe per divisor suffices for all $q\le aT/16$ and every harmonic. |
| `eventually_dyadic_ordinate_ramanujan_reconstruction` | One existential height threshold works for every conductor and harmonic. Each divisor uses at most $1+\lfloor\log_2 d\rfloor$ probes. Rounded divisor indicators give exact signed sums and all integrated packet coordinates. |
| `eventually_dyadic_normal_equations_eq`, `eventually_dyadic_ordinate_mass_criterion` | At any height above a common threshold, the complete Pareto Gram, von Mangoldt source, optimizer, and captured mass are exact at every stage. Saturation at this fixed height implies RH. The reverse implication uses the open `RiemannHypothesis → BaezDuarte.NaturalApproximation` provider. |

Testing the fixed multipliers $1,2,4,\ldots$ sends every nonzero residue
into the upper half of its period at least once. The corresponding
frequency lies at least $a/4$ below resonance. The eventual analytic
cutoff is common to all queries.
[Moving prime-two contour and profile](Analysis/ActualPrimeTwoLandauBand.lean) ·
[Folded and dyadic reconstruction](RH/RamanujanFoldedOrdinateRecovery.lean) ·
[Pareto normal equations](RH/RamanujanOrdinateNormalEquations.lean)

28 October 2026. This supplement records the strengthening of the current
prime-phase results, rather than the older saved audit.

## Status and comparison

The actual rational Landau provider is already proved in
`ActualUniformRationalLandau.lean`. The actual-zero results below are
**conditional research reductions**: their one open analytic obligation is
`ActualZeroOrdinate.UniformSelbergDensity a` with `0 < a`. No RH assumption is added.

The earlier fixed continuous-test theorem already permits Fourier decay
B > card(P) + 1. That theorem and its weaker regularity requirement are
retained. The added quantitative theorem uses B > card(P) + 2 and proves an
O(T / log T) remainder after subtracting both FMZ main terms, strengthening
the o(T) conclusion at this smoother threshold.

Source for the comparison target: Ford--Meng--Zaharescu, Theorem 1 and
Corollary 1.1, https://arxiv.org/abs/1511.06814, as cited in the user's selected
statement and in `ActualRationalFMZDomination.lean`. The quantitative estimates
are assembled from the project's proved rational Landau bound and its
conditional Selberg comparison; no novelty claim is made.

## Positive density slopes and the joint rational band

**Conditional research reductions.** The signed equality
`rational_ordinate_remainder_eq` separates the horizontal and contour
terms. In [ActualRationalFMZDomination](Analysis/ActualRationalFMZDomination.lean),
`eventually_rational_ordinate_joint_band` retains the denominator
$(a\log T)^2-u^2$, where $u=\log(n/m)>0$ and $|u|<a\log T$.
For $\log n+3u/2\le\theta\log T$ with fixed $\theta<1$ the contour
cost is $L/(\log T)^q$ for any fixed natural $q$.
`eventually_rational_ordinate_band_width` gives the horizontal cost
$2C u^2/((a^2-b^2)\log T)$ for $0\le b<a$ and $|u|\le b\log T$.

`eventually_rational_ordinate_remainder_rate_of_width` gives the global
coefficient $\max(2C/(a^2-b^2)+L,N/b^2+1/b)$ for any
$0<b<\min(a,2/5)$, with $N$ the normalized count constant. The fixed,
moving, horizontal Taylor, Plancherel, diagonal and prime-power results
carry positive slope explicitly. `rationalTaylorWidth` uses
$\min(a/2,1/8)$ for the higher horizontal corrections.

[ActualSelbergDetectorFMZ](Analysis/ActualSelbergDetectorFMZ.lean) gives
`rational_FMZ_eight_fifths` and `rational_FMZ_density_two` on the
joint band. At $b=2/5$ their respective multipliers of $u^2/\log T$ are
$5C_{8/5}/6$ and $25C_2/48$. The density constants can differ.
**Open** are the compact detector and one-log Ingham at exact contact,
or the alternative strict-overlap detector. The full endpoint requires
a separate right-strip input. See the [Selberg catalog](THEOREM_CATALOG_SELBERG_20261028.md).

## Relative error on the joint band from width 3/7

**Conditional.** `moving_fmz_3_7` in
[ActualMovingDetectorFMZ](Analysis/ActualMovingDetectorFMZ.lean)
assumes `MovingSlopeTwoExcess (3 / 7)`. It gives full-strip slope
$2/5$ and the following improvement in the width required for a
quadratic estimate. Let $L=\log T$, $u=\log(n/m)$ with $1\le m<n$.
For $\log n+3u/2\le\theta L$, fixed $0\le\theta<1$, and any fixed
natural $q$, the normalized rational error is at most
\[
 \left(\frac{2C}{4-(2\theta/5)^2}
   +D_\theta L^{-3(1-\theta)/7}\right)\frac{u^2}{L}
   +O_{\theta,q}(L^{-q}).
\]
Here $C$ witnesses the inner slope-two count and $D_\theta$ is
independent of $q$. Both exponential tails keep the factor $u^2/L$.
The outer one uses $a=(1+\theta)/5>2\theta/5$, freezes through
$d=15/7$, and saves $r=3(1-\theta)/7$. The correction decays for
each fixed $\theta<1$. Its rate deteriorates as $\theta$ approaches one.
For any $\delta>0$ chosen before $\theta$ and $q$,
`rational_FMZ_three_sevenths` absorbs that correction by replacing
$C$ with $C+\delta$. The wider criteria below avoid this allowance.
[The clipped energy corollary](Analysis/ActualMovingAnalyticComparison.lean)
`rational_FMZ_of_moving_energy` takes `MovingEnergyUpper (3 / 7)`
as an explicit sufficient hypothesis.

## Shorter FMZ detector by monotonicity

**Conditional.** In [ActualMovingDetectorFMZ](Analysis/ActualMovingDetectorFMZ.lean),
`rational_FMZ_with_overlap` reduces the required width for inverse
log power $q$ to $B=(5q+8)/7$. The proof uses the [overlap estimate](Analysis/ActualMovingDetectorOverlap.lean)
at $a=2/5$, $r=q+1$ and $d=15(q+3)/14$.
The count at the edge of the shrinking strip is held constant up to $d\log L$.
The remaining error is $O_\theta(L^{-q})$ on the joint band. The density
witness multiplying the quadratic term may depend on $B$.

| Open moving excess width | Joint FMZ declaration | Inverse log power | Global slope |
| --- | --- | --- | --- |
| $75/14$ | `moving_fmz_75_14` | 5 | $100/89$ |
| $13/7$ | `moving_fmz_13_7` | 1 | $13/15$ |

Both widths also give the unrestricted moving-test convergence with
the original Fourier mass assumptions. See the two `_of_short_detector`
declarations in [ActualMovingDetectorDensity](Analysis/ActualMovingDetectorDensity.lean).
The earlier wider sufficient criterion follows below.

## Shrinking detector for the leading FMZ coefficient

**Conditional research reduction.** Let $L=\log T$, let $q$ be a
nonnegative integer, and put $B_q=15(q+4)/14$.
[ActualMovingSlopeTwoDetector](Analysis/ActualMovingSlopeTwoDetector.lean)
asks for the same dyadic slope-two excess as the compact detector,
including the additive cap error, only for
\[
  A/L\le v-1/2\le \min(1/4,B_q\log L/L).
\]
`MovingSlopeTwoExcess.count` gives the cumulative count on the
corresponding strip down to the line. The proof freezes the height at
$T$ and exploits that the width at earlier large heights is greater.
Every fixed compact detector through $b>1/2$ supplies this hypothesis.

**Proved without the detector.** In
[ActualMovingDetectorFMZ](Analysis/ActualMovingDetectorFMZ.lean),
`eventually_fmz_outer_tail` uses the proved sharp Ingham profile with
logarithmic power at most four. At displacement $t\ge B_q\log L/L$,
the exponent gap $4/3-2/5=14/15$ saves $q+4$ logarithms, giving
$2FT L^{-q}\exp(-(2/5)Lt)$ for the two-sided strict tail.

**Open input.** Only `MovingSlopeTwoExcess (fmzDetectorWidth q)` remains in
`rational_FMZ_moving_detector`. For every fixed $0\le\theta<1$, on
$\log n + 3u/2\le\theta L$, $u=\log(n/m)>0$, it gives the multiplier
$2C/(4-(2\theta/5)^2)$ of $u^2/L$ and a remainder $O_\theta(L^{-q})$.
The count witness $C$ precedes the choice of $\theta$. The implied
constant may deteriorate as $\theta$ tends to one. For $q=1$ the width
parameter is $75/14$. This inference concerns the FMZ observable and
does not establish the full-strip slope-two estimate.

The same $q=1$ input gives a global one-log count at slope $58/75$
in [ActualMovingDetectorDensity](Analysis/ActualMovingDetectorDensity.lean).
`tendsto_moving_rational_fourier_remainder_of_moving_detector` and
`tendsto_moving_fourierSeries_remainder_of_moving_detector` transfer
this to unrestricted moving Fourier tests. Their squared-height mass
must still be $o(\log T)$.

## Compact input for the leading slope-two FMZ coefficient

**Conditional research reduction.** In
[ActualCompactDetectorFMZ](Analysis/ActualCompactDetectorFMZ.lean),
`ordinate_landau_error_of_two_tails` integrates the sum of two
exponential bounds against the positive cosh derivative.
`SlopeTwoDetectorExcess.compact_horizontal` assumes only the **open**
`SlopeTwoDetectorExcess b` for a fixed $1/2<b<1$. It uses the
strict-overlap theorem at $a=(2b+3)/3$ and extracts a power saving
away from the line. For $|u|\le(2/5)\log T$ the multiplier of
$u^2/\log T$ is at most
\[
  \frac{25C}{48} + \frac{50F}{21} T^{-(b-1/2)/3}.
\]
Here $C$ bounds the compact cumulative count and $F$ is the subcritical
constant. At $b=7/10$ the correction decays as $T^{-1/15}$.
`rational_FMZ_compact_leading` absorbs this correction into the arbitrary
$L/(\log T)^q$ cost on the joint band, leaving exactly $25C/48$ in the
quadratic term. This estimate needs neither a one-log Ingham premise nor
a right-strip detector. It does not bound the full-strip count at slope two.

## Other positive-slope consumers

The uniform prime estimates, weighted rows, real-frequency synthesis,
critical estimates, and reflected cube estimates accept any positive
slope. The reflected exponential tilt ranges over $0\le b<a$.
[FMZReflectedCubeMass](Analysis/FMZReflectedCubeMass.lean) uses the effective
height $\log T/\max(1,1/a)$ when a fixed tilt would cross the density
exponent. The prime critical bound splits the height range again at a
slope-dependent frequency width. The sparse-cell, dyadic Wasserstein,
and sorted harmonic transfers retain the same analytic premise.
A published quarter-slope hypothesis remains a specialization.

## RiemannResearch/Analysis/ActualRationalFMZRate.lean

Let w(n,m) = 1 + |log n + log m| for positive natural n,m.

- `eventually_rational_landau_error_le_inv_log`: unconditional uniform
  normalized Landau error O(1/log T) when log n <= log T / 8 and 1 <= m < n.
- `eventually_rational_ordinate_remainder_rate`: conditional uniform
  ordinate remainder bounded by K(1+log n)^2/log T.
- `eventually_centeredRationalOrdinate_remainder_rate`: conditional global
  bound K w(n,m)^2/log T for all positive n,m, with exact diagonal centering
  and conjugate negative frequencies.
- `rationalFMZMain_norm_le_weight`: unconditional arithmetic correction
  bounded by w(n,m).
- `eventually_rational_fourier_remainder_bound`: conditional absolutely
  convergent synthesis with the full squared-height Wiener mass.
- `tendsto_moving_rational_fourier_remainder`: conditional moving-test
  convergence when the squared-height mass is o(log T); rational frequencies
  and coefficients may both depend on T.

The constants and eventual threshold in the uniform estimates precede the
choice of rational modes and Fourier coefficients.

## RiemannResearch/Analysis/ActualPrimeTorusFMZRate.lean

- `fourierSeries_remainder_eq_rationalPairing`: exact signed identity for
  the literal zero sum, Haar main term and prime-Poisson correction.
- `summable_norm_of_primeModeWeight_sq`: absolute convergence from the
  squared arithmetic norm.
- `eventually_fourierSeries_remainder_bound`: conditional quantitative
  prime-torus theorem with
  W2 = sum |a_k| (1 + sum_p |k_p| log p)^2 and corrected normalized
  error at most K W2/log T.
- `tendsto_moving_fourierSeries_remainder`: the prime set itself, its
  dimension, coefficients and frequencies may vary with T, subject to
  W2(T)/log T -> 0. Every individual prime set is finite.

The correction is the complete signed product-Haar pairing with the existing
`primeDensity`; no axis or mixed-frequency terms are discarded.

## RiemannResearch/Analysis/PrimeTorusFourierDecay.lean

- `summable_weighted_sq_of_fourierDecay`
- `summable_primeModeWeight_sq_of_fourierDecay`

These unconditional summability lemmas require B > dimension + 2.

## RiemannResearch/Analysis/PrimeTorusHaarSpecialization.lean

The following are unconditional finite-product integral identities for actual
continuous functions and normalized product Haar measure:

- `productTest`, `productTest_apply`
- `haarIntegral_productTest`
- `haarIntegral_productTest_centered`
- `haarIntegral_productTest_density`
- `haarIntegral_productTest_eq_zero`
- `haarIntegral_productTest_density_eq_zero_of_two_centered`

One zero coordinate mean kills the Haar term. Two distinct zero coordinate
means kill every term of the signed prime-Poisson correction. The full product
formula is proved first, without dividing by possibly zero coordinate means.

## Fractional FMZ estimates on prime-logarithm tori

Write L = log T, l = log L, and W(k) = 1 + ∑ₚ |kₚ| log p. In
`ActualPrimeTorusFMZInterpolation`, `eventually_fourierSeries_remainder_fractional`
bounds the FMZ remainder divided by T by
C l^s L^(1-s) ∑ₖ |aₖ| W(k)^s for every 0 ≤ s ≤ 2. The constant and
height threshold are uniform in s, the finite prime set, and the coefficients.
The leading signed prime-density integral is explicit. For 1 < s ≤ 2 the
displayed rate tends to zero.

For a fixed prime torus of dimension d, coefficient decay of order B > d+1
implies convergence without a density parameter. Choose
1 < s < min(2, B-d) and use
`summable_primeModeWeight_rpow_of_fourierDecay`. Ford, Meng and Zaharescu,
*Simultaneous distribution of the fractional parts of Riemann zeta zeros*,
Theorem 1 and Corollary 1.1, assume B > d+2 in the published formulation.
[Paper](https://doi.org/10.1112/blms.12001)

## RiemannResearch/Analysis/ActualPrimeTorusFMZContinuous.lean

- `eventually_continuous_remainder_bound_of_selberg`: conditional
  O(T/log T) corrected remainder at B > card(P) + 2.
- `tendsto_centered_continuous_div_poisson` gives the unconditional signed prime-density limit.
- `tendsto_productTest_div_zero_of_two_centered` gives an unconditional o(T)
  actual-zero sum at B > card(P) + 1 for a product with two centered factors.
- `eventually_productTest_div_bound_of_two_centered`: conditional
  O(T/log T) actual-zero sum at B > card(P) + 2.

## RiemannResearch/Analysis/GrowingFourierGramBounds.lean

These finite algebraic identities and estimates are unconditional under their
stated elementary hypotheses:

- `finiteGramErrorPairing_sub`
- `finiteFrequencyDispersion`
- `weighted_pairwise_frequency_sq_eq`
- `finiteFrequencyDispersion_nonneg`
- `finiteFrequencyDispersion_add_const`
- `weighted_frequency_majorant_sum`
- `finiteGramErrorPairing_norm_le_frequency_dispersion`

For an entrywise bound |R_ij| <= eta (ell_i-ell_j)^2 + delta, the complete
Gram remainder has norm at most
2 eta (W0 W2 - W1^2) + delta W0^2, where Wk are the coefficient-norm-weighted
frequency moments. The negative W1^2 term and common-translation invariance
are retained. This general estimate does not itself supply its analytic
entrywise hypothesis.

## Open obligations and limits

- **Open:** a checked provider of `UniformSelbergDensity a` at a positive slope.
- Sharp indicator boxes and shrinking boxes are not established by the
  continuous Fourier-series theorems without their required norm control.
- The moving-test conclusion gives no unrestricted dimension-growth law:
  the fractional and quadratic estimates apply under their respective mass bounds.
- These phase results do not control the real parts of the zeros or prove RH.
- The source checkpoint determines verification and publication acceptance.

## Horizontal moments and third coefficients (2026-10-28)

### RiemannResearch/Analysis/CoshTaylorRemainder.lean

Unconditional elementary real-series results:

- `coshTaylorRemainder_eq_tsum`: exact positive tail.
- `coshTaylorRemainder_frequency_le`: all-orders comparison-frequency bound.
- `coshTaylorHead_one`, `coshTaylorRemainder_one`: explicit quadratic head.

### RiemannResearch/Analysis/ActualZeroHorizontalRemainder.lean

- `evenHorizontalMoment`, `horizontalTaylorPolynomial`,
  `horizontalTaylorError`: actual multiplicity-weighted definitions.
- `horizontalTaylorPolynomial_eq_moments`,
  `horizontalTaylorError_eq_remainder`, `horizontalTaylorError_one`:
  unconditional exact signed identities.
- `horizontalTaylorError_of_expTail`: all-orders transfer with explicit
  strict-tail input.
- `normalized_horizontalTaylorError_of_selberg`: order J remainder
  O(T |u|^(2J+2)/(log T)^(2J+1)), uniformly on |u| <= a log T/2.
- `normalized_horizontalTaylorError_one_of_selberg`: exact quadratic
  correction and quartic remainder, with constant 32 C/(3 a^4).
- `finiteFourier_horizontalTaylorError_one_of_selberg`: signed finite
  Fourier synthesis with quartic frequency budget.

The last three are **conditional research reductions** with the explicit
actual Selberg density bound. They do not establish fixed limiting
higher-order coefficients.

### RiemannResearch/Analysis/LogarithmicRemainder.lean

- `log_mul_tendsto_zero_of_inv_log_cube`: elementary next-scale limit
  comparison from an explicit inverse-cubic-log remainder bound.

### RiemannResearch/Analysis/ActualRationalThirdCoefficient.lean

- `norm_evenHorizontalMoment_one_le`: unconditional horizontal-energy
  domination of the oscillatory second moment.
- `normalized_evenHorizontalMoment_one_le`: uniform bound 4 C/a^2 on
  log T times the height-normalized second moment, from Selberg.
- `eventually_rational_landau_error_le_inv_log_cube`: unconditional
  uniform rational Landau rate in log n <= log T/8.
- `tendsto_log_mul_horizontalTaylorError`: negligible next-scale
  horizontal remainder, from UniformSelbergDensity a.
- `tendsto_log_mul_rational_landau_error`: unconditional next-scale
  rational Landau limit.
- `tendsto_rational_thirdCoefficient_of_horizontalMoment`: conditional
  identification of the next coefficient with minus u^2/2 times the
  rescaled second-moment limit.
- `rational_thirdCoefficient_iff_horizontalMoment`: necessary-and-sufficient
  full-height convergence criterion for each rational q > 1.
- `exists_subseq_rational_thirdCoefficient`: for every divergent height
  sequence, a subsequence with moment and third-coefficient limits for a
  fixed rational mode, from UniformSelbergDensity a.

**Open:** a checked provider of a positive-slope uniform density estimate.
**Open:** convergence of the rescaled oscillatory second moment along all
heights; it is not assumed or proved by the subsequence theorem.
The simultaneous measure-level subsequence theorem, full weighted Fourier
synthesis, and sharper scalar integral bound have ordinary proofs in
`Analysis/HorizontalThirdCoefficient.md`; those extensions are not claimed
as newly kernel-checked declarations.
