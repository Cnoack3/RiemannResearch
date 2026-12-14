# Strict microscopic zero pairs, local unfolding and the Dyson covariance

Put \(L_T=\log T/(2\pi)\), \(D_T=T L_T\), and let \(A_T(w)\) count all ordered pairs of nontrivial zero occurrences with both ordinates in \((0,T]\) and \(0<\gamma'-\gamma\le w\). This includes all neighbor ranks. Strict positivity omits every equal-ordinate pair. Define \(P_T(q)=A_T(q/L_T)/D_T\).

## Separated windows at rational radii

[DyadicSeparatedWindows.lean](Analysis/DyadicSeparatedWindows.lean) uses the dyadic unfolding of [fixed-width variance](DYADIC_FIXED_WIDTH_VARIANCE.md) and the actual count $D=N(2T)-N(T)$. Write $F_T$ for the ordered factorial triangle and $F_*$ for its sine counterpart. Define $Cf(r)=f(3r)-2f(2r)+f(r)$. The exact identity `separatedContrast_eq_sum` gives
$$
 CF_T(r)=\frac1D\sum_{i\ne j}\bigl(r-\bigl||g_{ij}|-2r\bigr|\bigr)_+.
$$
A tie has zero weight. Both orientations are counted, so the expression is twice the per-occurrence product integral for two length-$r$ windows separated by $r$.

**Conditional research reduction.** Given `TriangleSqrtUpper`, the one-sided lower bound `SeparatedWindowLower` is equivalent to the rational variance law. The theorem `pcc_and_density_one_of_separated` yields strict positive-gap PCC and density one of simple critical-line occurrences for both prefixes and blocks. For $B=F_T-F_*$, the upper comparison at $q/2$ contracts a square-root bound by at most $99/100$. Once the upper limit is nonpositive the comparison at $q/3$ contracts the quartic lower error by $32/81$.

**Established transfer.** [DyadicFujiiTriangle](Analysis/DyadicFujiiTriangle.lean) proves `variance_sub_argumentSecond_tendsto` and `scaled_triangle_sub_argument_tendsto` unconditionally. They keep the observed mean, actual intensity and signed endpoints. The deterministic `TriangleLogUpper.sqrt_upper` uses one common constant, with a simultaneous linear estimate on $[0,1]$.

**Published analytic inputs, open in Lean.** See the [paper proof and input audit](DYADIC_FUJII_TRIANGLE.md). From `FujiiDyadicSecondMoment` (Arias de Reyna and Rodgers, Theorem 34 at $k=1$), `fujii_triangle_upper` gives $F_T(q)-F_*(q)\le C\log(3+2\pi q)-V_*(q)+\varepsilon$ eventually at every fixed real $q>0$. Theorems `triangleLogUpper_of_fujii` and `triangleSqrtUpper_of_fujii` give the common envelopes. Alternatively, [DyadicFujiiCalibration](Analysis/DyadicFujiiCalibration.lean) uses the existing uniform prefix premise `ActualZeroOrdinate.FujiiArgumentEstimate` (GLSS Proposition 2). With the unconditional `sineVariance_log_lower`, `triangle_sqrt_log_of_prefix` gives an upper error $O(\sqrt{\log(2+q)})$ for fixed $q\ge1$, with one absolute constant. Both routes are conditional formal deductions.

**Open research input.** Prove $\liminf_T CF_T(r)\ge CF_*(r)$ for every fixed positive rational $r$. Theorem `pcc_and_density_one_of_separated_fujii` takes the published dyadic moment bound and this lower comparison. No unconditional PCC or density-one claim follows yet.

## Pair counts at the mean-spacing scale

For \(s=3/2-2^{-1/2}\cot(2^{-1/2})\), the cumulative simple critical-line theorem supplies at least a proportion \(s\) in the liminf. Distinct simple critical-line occurrences have different ordinates. Packing them in an interval of length \(T\) gives \(\liminf P_T(q)\ge s-1/q\). The repository also has the higher-rank bound \(k s-k(k+1)/(2q)\) for each nonnegative integer \(k\). The new bound applies when \(T_i\to\infty\) and \(L_{T_i}w_i\to q>0\) on any filter. The alternating Taylor bounds through degrees seven and eight give the sharper exact certificate \(s>1345001/2000000=0.6725005\). Consequently \(P_T(2)>345001/2000000\) and \(P_T(3/2)>35003/6000000\) eventually. Compact Orbit already records the bound \(7/1200\) at width \(3/2\), even for strict first neighbors. The finite packing bound in a selected band uses only its own length and counts pairs inside it. A cumulative density theorem by itself does not give that density in each moving short band.

Fujii's microscopic moment estimate implies a first-moment bound for the Cauchy rows. At every finite cutoff, the raw count is bounded by the total Cauchy row mass times \(1+(w\log T)^2\). The first row moment therefore gives \(A_T(w)\ll_Q N(T)\) for \(0\le w\log T\le Q\). The formal upper-bound theorem takes the analytic input `FujiiMicroscopicRowMoments` explicitly. Together these estimates give \(A_T(w_T)\asymp_q T\log T\) whenever \(L_Tw_T\to q>1/s\). In particular \(q>2000000/1345001\) suffices. A positive lower bound on each cutoff count is compatible with many two-point laws.

[Alpöge and Furman, Theorem A, preprint](https://arxiv.org/html/2608.13637v2) · [Fujii's estimate and the Cauchy-row consequence, Lamzouri, Lemmas 2.2–2.3](https://arxiv.org/html/2611.14486v1)

## Triangular bounds for distinct ordinates

Let \(M_T\) count the distinct ordinates in \((0,T]\), and let \(P_T^*(q)\) count strict positive pairs from that set with the same normalization as \(P_T\). For \(T>1\), \(R\ge0\) and every nonnegative integer \(k\), the finite identity gives
\[
2\int_0^R P_T^*(u)\,du
=2kR\frac{M_T}{D_T}-k(k+1)\left(1+\frac{R}{D_T}\right)
  +\frac1T\int_0^{T+h}(X(x)-k)(X(x)-k-1)\,dx ,
\qquad h=R/L_T .
\]
Here \(X(x)\) counts the original distinct ordinates in \([x-h,x)\). Integrating over \((0,T+h]\) includes windows crossing either endpoint. The integer remainder is nonnegative. The general strict-gap layer-cake identity also gives the exact difference of the two primitives as the multiplicity-weighted off-diagonal triangle excess divided by \(2T\).

A cumulative lower proportion \(\kappa\) of distinct ordinates gives, for each \(c<\kappa\), each fixed bound \(B\), and all sufficiently large \(T\), the simultaneous floors \(2\int_0^R P_T^*(u)\,du\ge 2kRc-k(k+1)\) for \(0\le R\le B\). In particular \(\kappa>1345001/2000000\) yields \(\int_0^2P_T^*(u)\,du>345001/1000000\) eventually. The finite identity is unconditional. The Lean numerical corollary takes the census lower proportion explicitly. Lamzouri's and Ye's independent preprints obtain the requisite proportion from simple critical-line zeros.

[Strict-gap triangle integration](Analysis/MontgomeryPositiveGapDensity.lean) · [Finite distinct-ordinate identities and census floors](Analysis/DistinctGapPackingConsequences.lean) · [Lamzouri, Theorem 1.1](https://arxiv.org/abs/2609.02882) · [Ye, Theorem 1](https://arxiv.org/abs/2611.31915)

## Finite-window variance of an independently displaced sine process

In `Analysis/DisplacedSineVariance.lean`, independent fair half-unit displacements mix the sine pair density with its two unit translates. The resulting pair density is continuous and equals 1/2 at zero. Its count variance differs from the sine count variance by at most 1/2 at every window length, by `displaced_variance_difference` and `displaced_variance_distance`. The leading logarithmic count variance therefore admits both pair laws. The actual distinct-height law still requires its arithmetic comparison.

## Exact covariance criterion

Let \(C_T=\sum_y m_T(y)^2\), with all occurrences of ordinate \(y\) counted in \(m_T(y)\). Let \(V_T(q)\) be the repository's translated count variance, centered at the exact finite-height mean \(\mu_T(q)=qN(T)/D_T\). The sine kernel, after normalization to intensity one, gives the two-point density \(1-\operatorname{sinc}^2(\pi u)\), where \(\operatorname{sinc}(x)=\sin(x)/x\). Put
\[
K_T(q)=V_T(q)-q C_T/D_T,\qquad K_{\rm sine}(q)=-2\int_0^q(q-u)\operatorname{sinc}^2(\pi u)\,du .
\]
For each fixed positive width and all sufficiently large cutoffs,
\[
K_T(q)-K_{\rm sine}(q)=q^2-\mu_T(q)^2
+2\int_0^q\left[P_T(u)-\int_0^u(1-\operatorname{sinc}^2(\pi v))\,dv\right]du.
\]
Strict positive-gap PCC is equivalent to convergence of \(K_T(q)\) to \(K_{\rm sine}(q)\) for every positive rational \(q\). No separate estimate on \(C_T\) is needed in this equivalence. The analytic limit for the actual zeros is open here. Compact Orbit expresses the same open arithmetic transfer as the loss of mass from anchoring a translated window at an actual zero: the translated mass tends to \(q\) and the prime energy tends to the integrated sinc square. Its spectral rigidity result requires a determinantal spectral representation for the same subsequential pair law. The short-prime increment product in the microscopic Selberg trace note is asymptotic to \((q\eta)^2\) at fixed \(q\) and cutoff \(T^\eta\), with \(\eta\to0\) and \(\eta\log T\to\infty\). Its decay leaves the fixed-width covariance of the full count undetermined.

[Compact Orbit](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/current-proofs.html) · [Microscopic Selberg trace and prime covariance](RIEMANN_MICROSCOPIC_SELBERG_TRACE_20261125.md) · [Goldston, Lee, Schettler and Suriajaya](https://doi.org/10.1112/mtk.70127)

## If the zero count itself has the sine-process limit

Sample the starting height uniformly in $(0,T]$ and let $X_T(q)$ count all actual occurrences in a translated window of unfolded width $q$. The exact mean tends to $q$. The theorem `pcc_and_simple_density_of_weak_count_laws_of_shortUpper` takes the repository’s relative short-window second-moment upper bound and the weak count laws at every positive rational width, with the sine second moments. It implies strict positive-gap PCC and density one of simple critical-line zeros.

For $k$ disjoint width-$b$ windows inside a width $R$, `packed_window_square_tail` bounds $k$ times the truncated short-window second moment by four times the long-window variance whenever the truncation level is at least twice the exact mean. The bound retains tied ordinates and the finite cutoff. The single-width and cofinal relative second-moment hypotheses are equivalent by integer dilation. `vanishingTranslatedSquareTail_of_shortWindowUpper` then gives uniform integrability at every fixed width. For an unconditional paper source, Selberg’s unshifted $L^2$ approximation of the zeta argument and the prime mean-value theorem supply the required logarithmic variance bound. The weak limits at fixed microscopic widths and the convolution representation for every physical limit remain open.

[Lean packing and square-tail transfer](Analysis/MicroscopicWindowTailVariance.lean) · [Lean weak count-law theorem](Analysis/MontgomeryWindowCountLaw.lean) · [Spectral rigidity and Selberg’s input](CONTINUOUS_DPP_SPECTRAL_RIGIDITY.md) · [Arias de Reyna and Rodgers on GUE formulations](https://arxiv.org/abs/2311.13441)

The full Selberg sine polynomial on primes up to $2T$ has a normalized squared increment bounded by $C k^2$ at each fixed unfolded width $k^3$, $k\ge1$, for all sufficiently large heights. The absolute constant is uniform in $k$. The proof uses the first Mertens estimate and the finite prime-polynomial mean value. [Unconditional coefficient and increment estimates](Analysis/SelbergPrimeCubeIncrement.lean)

## Short-window second moment from one unshifted Selberg estimate

The physical triangle energy has the required cofinal one-sided bound, and hence satisfies `ShortWindowSecondMomentUpper`, under exactly the external `UnshiftedSelbergMeanSquare` input. This is Selberg’s unconditional cumulative mean-square approximation, written for the repository’s exact smooth-count discrepancy and the primes through \(2T\). The bounded additive normalization of the argument is absorbed in the error constant. See [Goldston, Theorem 8 (10.5)](https://arxiv.org/pdf/math/0412313#page=21).

Lean bounds the two translated error terms by the same untranslated integral on \([0,2T]\). The native finite-prime estimate supplies \(O(T k^2)\) on windows of unfolded width \(k^3\). This is sublinear relative to the width after division by height. For each relative error tolerance, fix a sufficiently large \(k\) first and then let \(T\) grow. The arithmetic statement follows unconditionally from the published Selberg input. An internal Lean proof of this unshifted input remains open.

[Interval transfer and short-window theorem](Analysis/SelbergShortWindowMeanSquare.lean) · [Finite prime increment](Analysis/SelbergPrimeCubeIncrement.lean)

## Moving heights and the Mellin comparison

For \(T_i\to\infty\), \(T_i\le c_i\le2T_i\), and \(Q_i\to q>0\), put \(w_i=2\pi Q_i/\log(c_i/(2\pi))\). Then \(L_{T_i}w_i\to q\), even if \(c_i/T_i\) oscillates. Subtracting the common center from both unfolded ordinates cancels exactly. Under PCC these physical widths give the stated sine integral for counts up to \(T_i\). The Mellin kernel's unitary coordinate change and phase gauge preserve the determinantal correlations of that model. Identifying the corrected covariance for zeta ordinates requires the arithmetic limit above. A density-one theorem on simple critical zeros still allows exceptions. The repository proves that adding a duplicate at one fixed actual ordinate is eventually invisible to every bounded strictly positive gap test. [Fixed-duplicate theorem](Analysis/MontgomeryFixedDuplicate.lean)

[Finite band packing](Analysis/MicroscopicOrdinatePacking.lean) · [Actual pair counts and Fujii comparison](Analysis/MontgomeryMicroscopicPacking.lean) · [Rational lower bounds](Analysis/MontgomeryTaylorMicroscopicDensity.lean) · [Covariance criterion](Analysis/MontgomeryMicroscopicCovariance.lean) · [Dyadic local unfolding](Analysis/MontgomeryLocalUnfolding.lean)
