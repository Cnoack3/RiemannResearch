# RiemannResearch continuation · 12 December 2026

**RH and GRH remain open.** The research directions here use actual zero occurrences, explicit contours, finite power sums and reflection. The formal results distinguish unconditional equivalences from transfers that require analytic estimates. The notes below use positive ordinates with multiplicity unless a signed multiset is specified.

## Start with the one-sign theorem

The [fixed-rectangle proof](PRIME_RUNS_FIXED_CONTOUR.md) makes [`prime_runs_iff_RH`](Analysis/RunPrimeCriterion.lean) a Lean theorem with **no analytic comparison hypothesis**. The earlier paper argument and the conditional determinant criteria remain useful but are no longer needed to pass from the one-reading test to RH. The route uses the logarithmic derivative, Gaussian inversion and a finite projection on an arithmetic progression.

**Next estimate.** Work directly with the primes. For $X_n=[(P_n-E_n)/R_n]_+$ and $R_n=\exp(H_n/2+W_n/16)$ in the notation below, try to show
$$
 \forall \varepsilon>0\ \forall A,K\ \exists a\ge A,\ L>K:\qquad
 \sum_{a\le n<a+L}\frac{\log(1+X_n)}{n+1}\le\varepsilon L.
$$
[`normalized_log_cost_iff_RH`](Analysis/RunNormalizedCost.lean) proves this condition is necessary and sufficient. A different sufficient estimate is a bounded selected average of any diverging penalty that vanishes at zero, by [`bounded_cost_iff_RH`](Analysis/RunLogCost.lean). Neither mean bound has been proved independently.

**Why finite verification stops short.** [Verified-height transfer](PRIME_RUNS_VERIFIED_HEIGHT.md) shows exactly which slopes pass eventually from a checked height. A remaining positive density bound, even one this small, is compatible with an obstruction on a single progression. Preserve the order of the quantifiers in [`TightAbove`](Analysis/RunTightness.lean).

## 1. Compare the single-frequency argument

Read [Direct contour](DIRECT_CONTOUR.md) and the proof of [`cofinal_tapered_rectangle_iff_RH`](Analysis/TaperedPrimeRectangle.lean). Write $u=(\log T)^2$. The integral uses the prefix rectangle at frequency $-u$, with the upward edge truncated at 4. Its weight is $[(v-T)e^{iuv}]'$. Each residue enters at $v=\gamma$, and the boundary factor there cancels its phase. Thus
$$
 F(T,u)+E_T(u)=\sum_{0<\gamma\le T}(T-\gamma)e^{u(1/2-\beta)},\qquad
 |E_T(u)|\le T R_2(1+uT).
$$
A single reflected off-line occurrence beats every polynomial in $T$. On the line the count and the error fit under $T^3$ eventually. **The missing estimate** is $F(T,(\log T)^2)\le T^3$ for arbitrarily high $T$. Keep the signed horizontal and left edges together. The other three edges remain in this contour criterion, so it is not a finite sum on primes alone.

[First exit](THEOREM_CATALOG_NEGATIVE_RECTANGLE_20261212.md) and the [contour and passage catalog](THEOREM_CATALOG_CONTOUR_PASSAGE_20261212.md) give the alternative local and short-list tests. All detect a fixed exception. A density-one theorem cannot replace this step.

### For a purely arithmetic target

The [single-reading test](PrimeRuns.md) reduces RH to one Gaussian prime sum on arbitrarily long runs of consecutive indices. For $v=v_2(n)$, take $j=4+v_2(v+1)$, $H=n(1+\sqrt2/(v+2))$ and $W=H/j$. The required inequality is
$$
 (\pi W)^{-1/2}\sum_{p\le e^{2H}}\log p\ e^{-(\log p-H)^2/W}\le e^{H+W/4}.
$$
The [finite-spectrum proof map](PRIME_RUNS_LEAN.md) links the arithmetic modules. It suffices to find growing intervals with a vanishing fraction of violations. Under failure of RH the leading frequencies on one arithmetic progression have oscillations of both signs with bounded gaps. The proof uses only geometric sums after the analytic comparison. The open prime inequality is the first target for a continuation.

The [two-limit argument](FourPrimeReadings.md) uses two real prime readings. Fix an integer $j\ge4$, let the integer $L$ tend to infinity, and only then let $j$ tend to infinity. Put $H=jL^2+L$, $W=L^2$. For $m=1,2$ set $n=mH$, $a=mW$ and
$$
 P_m=\frac1{\sqrt{\pi a}}\sum_{p\le e^{2n}}(\log p)e^{-(\log p-n)^2/a},\quad
 E_m=e^{n+a/4},\quad B_m=(E_m-P_m)e^{-n/2-a/16}.
$$
The target is
$$
 P_1^2+P_2\le 2E_1P_1\quad\Longleftrightarrow\quad B_1^2\le B_2
$$
for arbitrarily large $j$, and at each of those $j$ for arbitrarily large $L$. The small linear perturbation in the center breaks ties between different real parts with equal leading exponent. For a leading conjugate pair of multiplicity $M$ per root, the normalized defect is $2M[1+(2M-2)\cos^2\theta]$. Its uniform positive sign makes separation of the phases unnecessary. The proof of the equivalence is analytic. It gives no unconditional upper bound on the defect.

For the [single-limit experiment](TwoScalePrimeSign.md), take $H=k^4$, $W=k^2$ instead and compare $m$ to $2m$. The same algebra applies. The trace uses all positive-height copies through $2k$. A crucial contribution of $1/2$ comes from prime squares. Keep two proof tasks distinct.

1. Complete the formal Gaussian comparison. Begin with [`primeReading_heat_split`](Analysis/HeatPrimeInversion.lean), move the line past the pole and the zeros, bound the tails and retain the square term as in [the heat calculation](HeatPrimeTest.md). The current Lean prime transfers name their comparison hypotheses.
2. Prove the sign directly from prime information. On the single-limit schedule a weaker target is [the sum of positive excesses](Analysis/HeatDefectMass.lean), $\sum_{1\le 2m\le k^2}[B_m^2-B_{2m}]_+\le3k^2/2$ at arbitrarily large $k$. The equivalence in Lean is conditional on the comparison. The [sparse version](SparseHeat.md) uses the linear detection bound and Ingham to shorten the list analytically. Gaussian convolution by itself does not account for centering. The counterexample for general positive measures in the two-limit note explains the difficulty. A first useful estimate would give an exponentially smaller deficit than the trivial size on a whole block. Record its exponent as a strip bound, keeping the block quantifier.

See the [Gaussian catalog](THEOREM_CATALOG_GAUSSIAN_SIGNS_20261212.md) and its [shorter tests and density refinements](THEOREM_CATALOG_TILT_DENSITY_20261212.md). The [single-center derivative method](HeatDerivatives.md) and [second-order reconstruction](HeatExtremalOrdinate.md) are paper alternatives.

## 2. Test the marked passage before using an edge limit

The [marked edge rate](PRIME_RUNS_MARKED_EDGE.md) equals the least admissible exponent in the [prime tail criterion](Analysis/RunPrimeEdge.lean). For $\tau=u(T)\log N$ with $u(T)\to\infty$, the negative log of the tilted CDF, with one occurrence as a floor, divided by $\tau$ tends to $D$. The floor changes only an empty event below the cap. A positive ordinary CDF lower bound at a lower level removes it on the cubic schedule. The [Airy prefactor](Analysis/RunEdgePrefactor.lean) separates the ordinary limiting CDF from the factor $N/Z$. Keep continuity and ordinary convergence explicit. A positive ordinary Tracy–Widom limit alone does not bound the partition sum.

The [reflected reading](REFLECTED_PASSAGE_TILT.md) $d_i$ is bounded by the horizontal displacement of copy $i$ and recovers it pointwise as the number of rows grows. Keep the same rows and occurrences at both tilts. Let $N=N(T)$, $t=(\log N)^2$ and $Z(t)=\sum_i e^{td_i}$. Use
$$
 Q_T=\frac{N Z(2t)}{Z(t)^2}.
$$
The effective sample size is $N/Q_T$. The formal theorem [`cofinal_edgeParticipation_iff_RH`](Analysis/ReflectedPassageParticipation.lean) requires only $Q_T\le2$ on an unbounded sequence for either row order and any diverging row schedule. The [rate estimate](EffectiveSampleSize.md) allows the weaker condition $Q_T=T^{o(1)}$ along such a sequence. In the other direction, with $D=\sup|\beta-1/2|$, the same paper proof gives
$$
 \liminf_{T\to\infty}\frac{\log Q_T}{\log T}\ge\frac{4D}{3-2D}.
$$

**Next calculation.** Seek a relative second-moment upper bound for the marked weights, preserving the denominator. To study the onset of concentration instead, examine [the normalized Hankel determinant](Analysis/ReflectedPassageHankel.lean) on the integer grid or [the complex partition](FisherZeros.md). The variance vanishes at both ends unconditionally, so endpoint decay alone misses a moving interior maximum.

The ordinary Tracy–Widom distribution can tolerate two exceptional copies at cost $2/N$. In [`tiltedOriginCDF_airy_iff_RH`](Analysis/ReflectedPassageTilt.lean) the ordinary limit and its positivity at one level are explicit hypotheses. The missing arithmetic statement is stability at that level under exponential tilting. The effective-sample test bypasses both Airy hypotheses and still requires its own new bound.

## 3. Density and horizontal pairs

[Horizontal comparisons](HORIZONTAL_DIFFERENCE_DETECTORS.md) remove dependence on crowding by giving each ordinate fiber total row weight one. Reflection gives an absolute floor of one for a surviving off-line pair. A normalized loss tending to zero still permits that floor. For unweighted pairs the count-tail method retains the full exponential decay rate. [The cubic estimate](SHARP_FUJII_DELETION.md) gives the sharp finite bound $27h(F+D_0)^2\le32D_0\int W^3$, where $D_0$ counts marked copies.

**Next calculation.** For the exponential bound, transfer the dyadic argument-increment estimate in the normalization of `ContourIncrementTail`. For the moment route, supply the dyadic translated count moment in `eventually_omitted_sharp`. Keep the Selberg slope explicit. The [combined density profile](TiltDensityProfile.md) improves the tilted-mean bounds to $7/30$ at $(12/7)\log T$ and $9/32$ at $2\log T$ by a paper argument. These bound a mean, with no resulting $9/32$ bound on every zero.

## 4. Work one character at a time

For primitive nonprincipal $\chi$ put $A_n=n^{-1}\sum_{k\le n}\sum_{r\le k}\chi(r)\Lambda(r)$. The [signed mean](Analysis/SignedPrimeCesaro.lean) and [harmonic obstruction](Analysis/SignedPrimeCesaroEndpoint.lean) use that character's own logarithmic derivative and reflection. At a zero $\rho$ of order $m$ with $0<\beta=\Re\rho<1$, the sums
$$
 \sum_{n\le N}|A_n| n^{-1-\beta}-cH_N
$$
are unbounded above for $0\le c<m/|\rho(\rho+1)|$. The missing sufficient estimate is $\sum_{n\le N}|A_n|=O_{\chi,a}(N^{1+a})$ for every $a>1/2$. Preserve the complex signs until the averaging step. No zeta criticality or uniformity in the conductor enters this implication.

## Verification record

The starting revision was [e4d6f91fc](https://github.com/Cnoack3/RiemannResearch/commit/e4d6f91fcd5f510f029b9811f4cd620401653f53). All 7 full builds below targeted `//:RiemannResearch`. Their 66 new modules are imported by the root. The 393 named theorem and lemma statements exclude private helpers and include conditional results. The [first paper and handoff](https://github.com/Cnoack3/RiemannResearch/commit/416772c31b78e1ea1bf2daba2728d37e22d89620) were a documentation-only commit.

| Revision | Modules | Statements | Time | Retained build |
| --- | ---: | ---: | ---: | --- |
| [e60597c649](https://github.com/Cnoack3/RiemannResearch/commit/e60597c6498dec447530b21bae7e9f992176ebe1) | 3 | 22 | 338.2 s | [`job_RX3GiF5-qIVwHaVtgQnm-j5VYTGLEDhJ`](https://app.buildbuddy.io/invocation/19596a89-06f9-4d2f-99a5-4a08c2fb14ae) |
| [e4c16efc69](https://github.com/Cnoack3/RiemannResearch/commit/e4c16efc6900e352bab100bb1e8d251ffa7aac05) | 8 | 71 | 379.7 s | [`job_8uOcQToGSnb2rU2x3yWGwqJV3z-VvPGL`](https://app.buildbuddy.io/invocation/05f2e5d6-f661-49ce-a780-b84d2078fbea) |
| [a561a666a5](https://github.com/Cnoack3/RiemannResearch/commit/a561a666a5a4a7dc587ba954b5afdfd08303473f) | 10 | 76 | 412.6 s | [`job_m1sYkRwryD_AfXktYclJt_NAtaYMSsXN`](https://app.buildbuddy.io/invocation/2aa2cd24-712a-420b-b7eb-1cba0c772d97) |
| [147ebd328a](https://github.com/Cnoack3/RiemannResearch/commit/147ebd328ad6c86d56697645105f9addc9ea06b9) | 12 | 65 | 410.2 s | [`job_KGFjYZ-dWG2ieHuIXfI1InYuehk2zTGe`](https://app.buildbuddy.io/invocation/10b27ee7-b380-46c6-b68d-88cacfada789) |
| [60f67e97b3](https://github.com/Cnoack3/RiemannResearch/commit/60f67e97b3fe2fd169641d983872e8817642875a) | 12 | 79 | 424.7 s | [`job_lFxiXIddKSeYMxCPYr_TTAVCCIgFdiI9`](https://app.buildbuddy.io/invocation/68b9463a-9e88-4c89-815e-073dca73be89) |
| [177c2d2998](https://github.com/Cnoack3/RiemannResearch/commit/177c2d2998d94a3fcfdd8f200e9f899a1a837667) | 14 | 45 | 460.8 s | [`job_2SaCKMYc8qDSvl1wG1L46OBOt5aKUpTE`](https://app.buildbuddy.io/invocation/44fe9edb-dd5d-4e98-97e3-8c9b4f61e4b5) |
| [053f3dc910](https://github.com/Cnoack3/RiemannResearch/commit/053f3dc910cfd82e451114893eaa9a171cf17d55) | 7 | 35 | 394.0 s | [`job_-5soahYVH-PQUfjJU8iR83xyCWTezFp_`](https://app.buildbuddy.io/invocation/ababae63-90da-4667-947e-2a49b4061582) |

The published module contents and root import additions were compared with the build inputs. The final [axiom audit](https://app.buildbuddy.io/invocation/960a0bbc-6f31-42eb-a53a-40187724fcf5) checked 53 selected declarations at [the last code revision](https://github.com/Cnoack3/RiemannResearch/commit/053f3dc910cfd82e451114893eaa9a171cf17d55). Each reported only `propext`, `Classical.choice` and `Quot.sound`. These checks concern dependencies, not the truth of a supplied hypothesis. The verification source is available on the [review page](https://riemannresearch-proof-and-commit-review.dreamymeter1.chatgpt.site/proof-paths.html#axioms).

## Research sites

The subject pages below preserve the previous snapshots and give the proof status at the relevant revision. The links open the additions directly. Access is restricted to the owner.

| Site | Version | Source revision | Material |
| --- | ---: | --- | --- |
| [To Be Proven](https://to-be-proven-rh.dreamymeter1.chatgpt.site/proof-paths.html#runs) | 14 | `61f3316af16443d3a7876f26e77f3cd1a651ea88` | Prime run theorem, tail bounds and the height input |
| [Critical line](https://critical-line-deductions.dreamymeter1.chatgpt.site/proof-paths.html) | 14 | `f71ba8ebe08a00ae55358f7ce881245f6054ac09` | The taper and the contribution of one residue |
| [Compact Orbit](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/proof-paths.html) | 80 | `d6eef28e113bb260fda5acd0ca3cb3f8cb2387da` | Disk powers, sparse tests and the linear bound |
| [Prime phases and Airy](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/proof-paths.html#rate) | 52 | `03eaa7494d3052038cc550b4a4e73ec809ac82f6` | Marked edge rate and the Airy prefactor |
| [Airy and signed contour workspace](https://riemannresearch-airy-contour-workspace.dreamymeter1.chatgpt.site/#ledger) | 6 | `5fd842e3ded18938e9cfcaf676b4ba027c6ff8ad` | Contour, passage and Gaussian verification entries |
| [Ingham and Selberg](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/proof-paths.html) | 29 | `5cb8e8c9e9cccbe774e76d7356b3f2e241a1b9b9` | Pair losses, integer cutoff and density profile |
| [Zeta DPP spectral program](https://zeta-dpp-spectral-program.dreamymeter1.chatgpt.site/generalized-rh/#prime-tests-for-a-fixed-character) | 15 | `b2d4e0d75b2d527fb8ca8391987942382690a6a7` | Individual character tests and the harmonic obstruction |

[Proof and Commit Review](https://riemannresearch-proof-and-commit-review.dreamymeter1.chatgpt.site/proof-paths.html) is the final publication after this note. It indexes the declarations by module, links to each full build and points back to this file. Its deployment is recorded separately to avoid a circular revision reference.

<details>
<summary>Subject page deployment identifiers</summary>

- To Be Proven  ·  `appgdep_6b1d483c6e60819188a69ad80e76c0b8`
- Zeta DPP spectral program  ·  `appgdep_6b1d36c6332c81919eca56bac1df95c2`
- Airy and signed contour workspace  ·  `appgdep_6b1d327571188191a7ae190a15de7754`
- Critical line  ·  `appgdep_6b1d389ff8608191a57760a4cf71f83c`
- Prime phases and Airy  ·  `appgdep_6b1d482db6788191827472e1ec5270cc`
- Ingham and Selberg  ·  `appgdep_6b1d3a89a5a88191bbf175de35c3a1fb`
- Compact Orbit  ·  `appgdep_6b1d3a7016708191b47b58582b082688`

</details>
