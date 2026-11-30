# Continuous DPP spectral rigidity and the unfolded zeta ordinates

## The sharp threshold

Let $f\in L^1(\mathbb R)$ be real, $0\le f\le1$ almost everywhere and $\int f=1$. Use cycles per unit, so the continuous Hermitian convolution kernel and regular structure factor are

$$
 K(x)=\int e^{2\pi ixt}f(t)\,dt,\qquad
 S(h)=1-\int f(t)f(t+h)\,dt.
$$

For the associated Lebesgue-reference DPP the intensity is one, and the second factorial density at displacement $x$ is $1-|K(x)|^2$. The centered covariance measure in displacement is $\delta_0-|K(x)|^2 dx$. Its Fourier transform is $S(h)dh$. The uncentered second moment also carries the forward atom at frequency zero. All slopes below concern the regular part.

**Theorem.** If $L=\liminf_{h\downarrow0}S(h)/h<2$, there is an $a\in\mathbb R$ such that $f=\mathbf1_{(a,a+1)}$ almost everywhere. In particular,

$$
 K(x)=e^{2\pi i(a+1/2)x}\operatorname{sinc}(\pi x),\qquad
 S(h)=\min(|h|,1),\qquad
 \rho_2(x)=1-\operatorname{sinc}^2(\pi x).
$$

Here $\operatorname{sinc}(z)=\sin(z)/z$ and $\operatorname{sinc}(0)=1$. The phase conjugates each finite kernel matrix by a diagonal unitary. Thus a genuine DPP with this multiplier has the entire sine-process law. The pair conclusion alone needs only the stated representation of its second factorial measure.

**Proof.** Since $f^2\le f$, all products are integrable. Translation invariance gives the exact identity

$$
 S(h)=\int f(1-f)+\tfrac12\int(f(t+h)-f(t))^2\,dt.
$$

Take $h_n>0$ tending to zero and a $c<2$ for which $S(h_n)\le ch_n$. Both terms on the right are nonnegative, so $f=\mathbf1_E$ almost everywhere for a set of measure one. Squared differences of binary values are absolute differences. Therefore $2S(h)=\int |\mathbf1_E(t+h)-\mathbf1_E(t)|\,dt$.

For $h>0$ put $u_h(x)=h^{-1}\int_x^{x+h}\mathbf1_E(t)\,dt$. This locally absolutely continuous function has derivative $(\mathbf1_E(x+h)-\mathbf1_E(x))/h$ almost everywhere. At every Lebesgue point it tends to the binary value as $h\downarrow0$. For any five ordered Lebesgue points $a_0<\cdots<a_4$,

$$
 \sum_{j=1}^4 |u_h(a_j)-u_h(a_{j-1})|\le 2S(h)/h.
$$

Five values $0,1,0,1,0$ would give $4\le2c$ along the chosen sequence. Such a pattern cannot occur. Let $D_1$ be the value-one Lebesgue points. Finite mass supplies value-zero Lebesgue points arbitrarily far on both sides. Thus any Lebesgue point strictly between two points of $D_1$ has value one. On the open interval between $\inf D_1$ and $\sup D_1$ this proves $f=1$ almost everywhere, and outside its closure $f=0$ almost everywhere. Its mass forces both endpoints to be finite and their difference to be one. Integration over this interval gives the displayed phase and sinc, also at $x=0$. Its overlap with its translate has length $(1-|h|)_+$.

The same translation argument with $C_c^1$ test functions gives the classical BV statement directly. Indeed $\int f\varphi'=\lim_{h\downarrow0}\int [f(t-h)-f(t)]\varphi(t)\,dt/h$, hence $\operatorname{Per}(E)\le2L$. In dimension one a set of finite perimeter and finite positive measure is, up to null sets, a finite union of $m\ge1$ bounded intervals with positive lengths and gaps. Each contributes two jumps. For $h$ smaller than all lengths and gaps, the overlap loses exactly $mh$. Thus any finite lower slope is the integer $m$ and the ordinary right limit exists. The five-point proof above establishes the sharp threshold without invoking this classification. The general covariogram variation theorem is due to Galerne. [Galerne (2011)](https://doi.org/10.5566/ias.v30.p39-51)

**A second proof at slope at most one.** For a projection spectrum, $S$ is even and subadditive by the translation formula. It is continuous by continuity of $L^2$ translations. Along a sequence with $S(h_n)/h_n$ tending to a number at most one, take the integer part of $x/h_n$ and telescope to obtain $S(x)\le x$ for $x\ge0$. The overlap $g=1-S$ is nonnegative, so $g(x)\ge(1-|x|)_+$. Both functions integrate to one by Tonelli and the unit mass of the spectrum. Continuity forces equality everywhere. Fourier transformation of the overlap then gives the entire pair formula directly.

**Sharpness.** $E=[0,1/2]\cup[1,3/2]$ has $S(h)=2h$ for $0<h<1/2$. At $x=1/2$ its kernel vanishes because the two equal integrals have opposite phases. The pair density there is $1$, whereas the sine density is $1-4/\pi^2$.

## A number-variance criterion for the same limiting process

Let $V(R)=\operatorname{Var}N([0,R])$ for an intensity-one process with this two-point representation. Plancherel applied to its covariance and the interval indicator gives

$$
 V(R)=\frac{2}{\pi^2}\int_0^\infty S(h)\frac{\sin^2(\pi Rh)}{h^2}\,dh.
$$

If $S(h)\ge c h$ throughout $0<h<b$, the contribution of this interval is at least $(c/\pi^2)\log R-O_{b,c}(1)$. Indeed $\int_0^{b}\sin^2(\pi Rh)dh/h=\tfrac12\log R+O_b(1)$, by scaling, $2\sin^2 u=1-\cos(2u)$, and integration by parts on $[1,X]$. In particular,

$$
 \liminf_{R\to\infty}\frac{V(R)}{\log R}<\frac{2}{\pi^2}
 \quad\Longrightarrow\quad
 \liminf_{h\downarrow0}\frac{S(h)}h<2.
$$

If the lower slope were at least two, apply the lower estimate for each $c<2$ and let $c\uparrow2$. For $m$ interval components one gets $V(R)=(m/\pi^2)\log R+O_E(1)$, since $S(h)=mh$ near zero and $0\le S\le1$. The coefficient $2/\pi^2$ is sharp.

### A second-moment proof for the complete zero process

Take all positive zero ordinates with multiplicity and draw the center $t$ uniformly from $[0,T]$. With $L_T=\log T/(2\pi)$, let $Y_T=\sum_{0<\gamma\le T}\delta_{L_T(\gamma-t)}$, $h=R/L_T$ and $X_T(R)=Y_T((0,R])$. Write $A(t)=\pi^{-1}\arg\zeta(1/2+it)$ for the continued argument. Selberg’s unshifted approximation at height $2T$ gives an absolute $C$ with
$$
 P_T(t)=-\frac1\pi\sum_{p\le2T}\frac{\sin(t\log p)}{\sqrt p},
 \qquad \frac1T\int_0^{2T}|A(t)-P_T(t)|^2\,dt\le C^2 .
$$
Both ends of a fixed unfolded increment lie in this range for large $T$. Hence $\|\Delta_h(A-P_T)\|_{L^2([0,T],dt/T)}\le2C$. Only $k=1$ of Selberg’s estimate enters. [Goldston, Theorem 8, equation (10.5)](https://arxiv.org/pdf/math/0412313)

At each fixed $R>0$ the prime polynomial satisfies
$$
 \lim_{T\to\infty}\frac1T\int_0^T(\Delta_h P_T)^2\,dt
 = D(R),\qquad D(R)=\frac1{\pi^2}\int_0^{2\pi R}\frac{1-\cos u}{u}\,du .
$$
The difference-frequency diagonal is $\pi^{-2}\sum_{p\le2T}(1-\cos(h\log p))/p$. The Montgomery–Vaughan error is $O(\#\{p\le2T\}/T)$. Direct integration bounds the sum-frequency contribution by $O(T^{-1}(\sum_{p\le2T}p^{-1/2})^2)$ since $\log(pq)\ge\log 4$. Both errors vanish. The estimate $\sum_{p\le x}(\log p)/p=\log x+O(1)$ evaluates the diagonal by testing the rescaled logarithms against the continuous function $(1-\cos(2\pi Rv))/v$, extended by zero at $v=0$. [Goldston, equation (4.6)](https://arxiv.org/pdf/math/0412313) · [Repository prime-diagonal calculation](RIEMANN_SIGNED_PRIME_PROBE_CESARO_20261125.md#what-remains-at-a-fixed-width)

At fixed $R$, Riemann–von Mangoldt gives $X_T(R)-R=\Delta_h A+o_{L^2(dt/T)}(1)$. On $2\le t\le T$ the centered smooth increment is $O(h(1+|\log(t/T)|))$. The normalized $L^2$ norms of this term, the $O(1/t)$ remainder, and the contribution from the bounded initial interval all tend to zero. Clipping at $T$ changes counts on a set of length at most $h$, where the unit-interval zero count is $O(\log T)$. The exact mean tends to $R$. It follows that
$$
 \limsup_{T\to\infty}\left|\sqrt{\operatorname{Var}X_T(R)}-\sqrt{D(R)}\right|\le2C .
$$
The height limit is taken at each fixed width and $C$ is independent of $R$. Integration by parts in the cosine tail gives $D(R)=\pi^{-2}\log R+O(1)$ as $R\to\infty$. GLSS obtain the logarithmic estimate directly from the increment theorem proved by Fujii and Tsang. [GLSS, Propositions 1 and 2](https://arxiv.org/html/2503.15449v4#S5)

The same second moments control windows that contribute many pairs. Pack $k$ translates of a width $b>0$ inside a width $R\ge kb$. Write $x_i$ for the short counts, $A_R$ for the long count and $m_T(R)$ for its mean. On the sampling interval $\sum_i x_i\le A_R$. For $J\ge2m_T(R)$,
$$
 \sum_i x_i^2\,\mathbf 1_{\{x_i>J\}}\le4(A_R-m_T(R))^2 .
$$
If $A_R\le J$ the left side vanishes. Otherwise it is at most $A_R^2\le4(A_R-m_T(R))^2$. Once the physical width is below the first ordinate, the clipped convention permits integration over all origins, with the mean multiplied by the indicator of $(0,T]$. Translation invariance makes all $k$ short-window tail integrals equal. Therefore
$$
 k\,\mathbb E[X_T(b)^2\mathbf1_{\{X_T(b)>J\}}]\le4\operatorname{Var}X_T(R).
$$
At fixed $R=kb$ take an integer $J>2(R+1)$ and send $T$ to infinity. Dividing the $O(\log(2+kb))$ bound by $k$ gives uniform integrability of the squared short counts as $k\to\infty$. Choosing $k=\lfloor J/(4b)\rfloor$ also gives $\limsup_{T\to\infty}\mathbb E[X_T(b)^2\mathbf1_{\{X_T(b)>J\}}]\ll_b \log(2+J)/J$ for large $J$. More generally, variance $o(R)$ along cofinally large fixed widths suffices. Integer subdivision makes the repository’s single-width and cofinal relative second-moment bounds equivalent. [Lean packing and square-tail theorems](Analysis/MicroscopicWindowTailVariance.lean)

Every subsequential local limit $Y$ of the complete process is stationary by translation of the uniform center and has finite local mean by first-moment bounds. Thus it almost surely has no points at either fixed interval endpoint. Uniform integrability passes both count moments to the limit and gives intensity one. In particular,
$$
 \lim_{R\to\infty}\frac{\operatorname{Var}Y((0,R])}{\log R}=\frac1{\pi^2}.
$$
If the second factorial measure of every such $Y$ has the stated convolution representation, the strict threshold $2/\pi^2$ gives the sine pair law for each limit. Bounded local pair tests are dominated by a constant times a fixed-window squared count, so their expectations pass to the limit as well. In the sine pair law the equal-height diagonal and each prescribed positive separation have zero factorial mass. Averaging the uniform center gives each interior anchor weight $1/(T L_T)$, and the cutoff boundary contributes $o_R(1)$. This yields ordinary positive-gap PCC conditional on the convolution representation for every physical limit. A full determinantal representation also identifies the higher correlations. Selberg’s mean-square estimate and the prime-diagonal limit enter on paper. The Lean theorem proves the passage from a relative second-moment bound to uniform integrability of the actual squared counts. [Arias de Reyna and Rodgers on local laws and correlations](https://arxiv.org/abs/2311.13441)

## Which kernel limit would suffice?

For a process-level proof it suffices to identify the law **after averaging the translation center**. For each subsequence with a local limit, exhibit one fixed Hermitian convolution operator $K=\mathcal F^{-1}M_f\mathcal F$ on $L^2(\mathbb R,dx)$, $0\le f\le1,\int f=1$, such that for every nonnegative compactly supported continuous $g$,

$$
 \lim\mathbb E\,e^{-\int g\,dY_T}
 =\det\!\left(I-M_{\sqrt{1-e^{-g}}}\,K\,M_{\sqrt{1-e^{-g}}}\right)
$$

along that subsequence. A version originating with the retained configurations also needs a comparison with $Y_T$. For an actual family of deterministic Lebesgue-reference DPP operators for the averaged laws, local trace-norm convergence suffices. Weak operator convergence together with convergence of traces on bounded compressions is a standard way to obtain it for positive locally trace-class contractions. Atomic reference measures on moving zero sites require an identification with the common space and a proof that the resulting point laws approximate the original statistics. [Soshnikov, Theorem 5](https://www.math.ucdavis.edu/~soshniko/stati/umn.pdf)

For a direct low-frequency route, use the centered finite-window periodogram of the **same** limit $Y$. Exactly,

$$
 R^{-1}\mathbb E\left|\int_{[0,R]} e^{-2\pi ihx}(Y(dx)-dx)\right|^2
 =1-\int (1-|u|/R)_+e^{-2\pi ihu}|K(u)|^2\,du
 \longrightarrow S(h).
$$

The last limit follows by dominated convergence, since $f\in L^2$. For the arithmetic family one needs convergence of the corresponding centered second moments at each fixed window and frequency, followed by expanding the window. One may also identify the regular spectral distribution on an open punctured neighborhood and use continuity. One sequence $h_j\downarrow0$ with upper slopes bounded by some $c<2$ suffices. Subtraction of the forward intensity atom and transfer of all-occurrence statistics matter. The Selberg mean-square argument supplies this slope for any physical limit with the convolution representation.

## Audit of the prime-frequency projection and Landau inputs

The source baseline is [175b3a42](https://github.com/Cnoack3/RiemannResearch/commit/175b3a4260d267688663d697a3fdcd6ab15d6166). The horizontal reconstruction result is [21dc7c15](https://github.com/Cnoack3/RiemannResearch/commit/21dc7c15c809937e70042c75f4e8ed9f509cc813).

| Operation | Established identity or estimate | What it supplies for this proof |
|---|---|---|
| Prime-feature exhaustion on zero labels | For occurrences $i,j$, $P_{ij}=\mathbf1_{\gamma_i=\gamma_j}/m_{\gamma_i}$. Fixed finite marginals eventually agree with this limit. [Prime DPP](Probability/ZeroOrdinatePrimeDPP.lean) | One representative per ordinate fibre. The occupied quotient heights are deterministic. Moving-height local convergence is an additional limit. A finite-rank feature projection of rank $r$ on an $N$-site window deletes at least $N-r$ labels in expectation. |
| Forget the labels | The pushforward is a DPP on the distinct-ordinate quotient with counting reference measure. In the exhaustive case its quotient kernel is the identity. [Fibre DPP](Probability/ZeroOrdinateFiberDPP.lean) · [Quotient DPP](Probability/ZeroOrdinateQuotientDPP.lean) | The convolution representation on Lebesgue space remains open. |
| Randomize the physical center | A shift of $s$ unfolded units shifts the uniform center interval by $s/L_T$, changing bounded-test expectations by at most $2\lVert F\rVert_\infty\lvert s\rvert/(T L_T)$. | Local limits are stationary. Averaging determinants over the center gives a mixture whose higher correlations require their own identification. In the shifted lattice example differences remain in $a\mathbb Z$, so its nonzero second factorial measure is singular on the union of the lines $y-x\in a\mathbb Z$. A continuous Lebesgue DPP has an absolutely continuous second factorial measure. [Microscopic note](RIEMANN_MICROSCOPIC_SELBERG_TRACE_20261125.md) · [Lagarias and Rodgers](https://arxiv.org/abs/1907.03391) |
| Restore occurrence multiplicities | Fibre multiplicity marks reproduce complete occurrence statistics pathwise. Without marks the cutoff vacancy is $N-\#\{\text{distinct ordinates}\}$ plus a nonnegative feature residual, zero at exhaustion. [Window statistics](Analysis/ZeroDPPWindowVariance.lean) · [Quotient vacancy](Probability/ZeroOrdinateQuotientDPP.lean) | The marked identity returns the original arithmetic statistic. The auxiliary residue/Mellin sine limit is a different model and its identification with this family is open. Unmarked pair transfer needs an estimate for deletion. [Square-tail criterion](Analysis/MicroscopicSquareTailCriteria.lean) |
| Reconstruct horizontal weights | Uniformly for $\lvert u_b\rvert\le(4/3)\log T$, with the prescribed Taylor orders, the discrepancy between the count-normalized actual cosine-pair sum and reconstructed squared amplitude is at most $C\sum_b\lvert c_b\rvert/T$ for finite weighted tests. Both count all ordered pairs with ties. [Weighted reconstruction](Analysis/RationalLandauInghamTangent.lean) | An error $o(1)$ follows if $\sum\lvert c_b\rvert=o(T)$. The value of the corrected amplitude, localization to the physical window, and the subtraction of the forward atom require further estimates. |
| Evaluate Landau/form-factor main terms | For $u=\log(n/m)>0$ the rational Landau band uses $\log n+3u/2\le\theta\log T$, $\theta<1$, hence $u/\log T\le2\theta/5$. At fixed $\alpha>0$, the repository's Cauchy-weighted all-occurrence form-factor limit $\ell$ is equivalent to the signed arithmetic correction tending to $\ell-\alpha$. [Landau](Analysis/RationalLandauMovingBand.lean) · [Signed correction](Analysis/MontgomeryOrdinateResidual.lean) | The triangular value $\ell=\alpha$ would require vanishing of the third-term/prime-off-diagonal correction minus the horizontal correction. Dense frequencies and the wider horizontal error estimate provide neither this signed cancellation nor identification with the regular structure factor of the same local limit. |

**Deletion and conditional fluctuations.** Write $X_T\subset Y_T$ for an unmarked retained configuration. For a fixed bounded interval $I$, if $X_T$ converges locally to an intensity-one process in the original unfolding, its limiting mean is $|I|$. The full counts satisfy $\mathbb E Y_T(I)\to|I|$. Truncating $X_T(I)$ and using convergence gives $|I|\le\liminf\mathbb E X_T(I)$. Consequently $\mathbb E(Y_T(I)-X_T(I))\to0$, so the two configurations agree on $I$ with probability tending to one. Uniform integrability of the full squared local counts gives vanishing expected loss for every bounded local pair test, by truncation on the event of a deletion. Establishing unit intensity in the physical normalization is essential. Rescaling a thinned configuration to give it unit intensity does not establish this comparison.

There is a further obstruction to proving this by convergence conditional on the center. Fix $0<|I|<1$ and let $F=\mathbf1_{\{N(I)>0\}}$. At a fixed center $t$, $Y_T$ is deterministic. With $\delta_T=\mathbb E(Y_T(I)-X_T(I))$,

$$
 \mathbb E_t\operatorname{Var}(F(X_T)\mid t)
 \le\mathbb E_{t,\omega}|F(X_T)-F(Y_T)|^2\le\delta_T .
$$

If $\delta_T\to0$, the average conditional variance vanishes. For an intensity-one limit $0<\mathbb P(N(I)>0)\le|I|<1$, so its occupancy observable has strictly positive variance. Per-center convergence in probability of the first two conditional moments to the same limiting moments is therefore impossible in this regime. Fluctuations of the translation center survive in the averaged law. For the exhaustive projection on distinct heights the conditional occupancy is already deterministic.

The repository's direct PCC endpoint remains the signed estimate $H_T(q)-P_T(q)-B_T(q)\to0$ for every positive rational $q$. Along the representation route the outstanding arithmetic obligation is to prove convolution two-point structure for **every** physical subsequential limit, or an averaged Fredholm representation for full process identification. The identities audited here do not discharge it. [PCC obligation and exact conventions](PCC_REMAINING_PROOF.md)

## Lean statements and the zeta-specific obligation

| Subject | Reusable declaration |
|---|---|
| Strict lower slope below two implies an a.e. interval and the full Fourier phase and pair density | [spectral_rigidity_of_liminf_lt_two](Probability/DPPContinuousSpectralRigidity.lean) |
| Cofinal logarithmic bounds for the normalized spectral window integral imply the interval and pair formula | [sine_pair_of_log_window_bound](Analysis/DPPNumberVarianceRigidity.lean), with the integrability of each displayed spectral window as an explicit hypothesis |
| Sharp logarithmic lower estimate and extraction of small frequencies | [small_steps_of_log_windowEnergy](Analysis/DPPNumberVarianceRigidity.lean) |
| Packing of disjoint fixed-width counts, cofinal relative variance and uniform integrability of squared counts | [packed_window_square_tail and vanishingTranslatedSquareTail_of_shortWindowUpper](Analysis/MicroscopicWindowTailVariance.lean) |
| Positive-gap PCC and density-one simplicity from weak count laws and the relative second-moment bound | [pcc_and_simple_density_of_weak_count_laws_of_shortUpper](Analysis/MontgomeryWindowCountLaw.lean) |
| Projection spectrum, exact squared translation defect and binary translation formula | [DPPSpectralMultiplier](Probability/DPPSpectralMultiplier.lean) |
| Differentiation of right averages, ordered oscillation and interval extraction | [DPPAveragedVariation](Probability/DPPAveragedVariation.lean) · [DPPBinaryInterval](Probability/DPPBinaryInterval.lean) |
| Unit-interval Fourier transform, phase and triangular autocorrelation | [DPPIntervalSpectrum](Probability/DPPIntervalSpectrum.lean) |
| Independent proof at slope at most one via subadditivity and the total mass of the overlap | [DPPTranslationRigidity](Probability/DPPTranslationRigidity.lean) |
| Loss of conditional variance under vanishing local deletions | [DPPDeletionVariance](Probability/DPPDeletionVariance.lean) |

The spectral theorems operate on Lebesgue multipliers and the corresponding integrals. The determinantal law interpretation follows from the finite correlation determinants and the Fourier representation above. Selberg’s arithmetic estimate enters the paper proof. Lean verifies the square-tail and weak count-law transfers. The convolution representation for actual zeros remains open. The repository's weaker large-window hypothesis is named ShortWindowSecondMomentUpper. [Positive-gap density](Analysis/MontgomeryPositiveGapDensity.lean)
