# Prime-power Gram matrices, the pair endpoint and ordered sine-Palm gaps

The status is partial. The upper comparison for the zeta process is open in this argument, even under RH and GRH. No statement below treats the ordinary zeta ordinates as a determinantal process. The extra hypothesis in the Janossy theorem is a factorial moment identity for the *model*.

## From the Gram entry to a pair test

Put $L=\log(T)/(2\pi)$ and $t$ uniform on $[T,2T]$. Count all occurrences of ordinates. The prime-power feature vector has coordinates $p^{-ks}/\sqrt{k}$ for $k\ge1$. With the Lean convention of conjugating the first argument, the coherent inner product is $\zeta(\bar s+w)$, by [ZetaFockKernel](Analysis/ZetaFockKernel.lean). At real part $(1+a/L)/2$, the entry for a separation $x/L$, divided by its diagonal, is

$$
 K_{T,a}(x)=\frac{\zeta(1+(a+ix)/L)}{\zeta(1+a/L)},\qquad
 |K_{T,a}(x)|^2=\exp\left(-2\sum_{p,k\ge1}
  \frac{1-\cos(kx\log p/L)}{k p^{k(1+a/L)}}\right).
$$

The pole at one gives $K_{T,a}(x)\to a/(a+ix)$ for fixed $a>0,x\in\mathbb R$. Its squared modulus divided by $\pi a$ tends to $P_a(x)=a/(\pi(a^2+x^2))$. The convergence is locally uniform by Laurent expansion. Restrict the Gram sum to $|x|\le L$. There the regular part of zeta is bounded for fixed $a$ and all large $T$, so the squared entries are bounded by $C_a/(1+x^2)$.

Let $X_T=\sum_{T/2\le\gamma\le3T}\delta_{L(\gamma-t)}$. Fujii's count bound as stated in [Arias de Reyna and Rodgers, Corollary 35](https://arxiv.org/abs/2311.13441) gives bounded moments of each fixed order for local unit counts, uniformly in translated cells after this outer cutoff. To see uniformity, translate the averaging interval and keep its intersection with $[T/2-1,3T+1]$, covered by boundedly many comparable dyadic intervals. Thus summing over cells gives, for fixed $a,u$ and every finite $q\ge1$,

$$
 \frac{1}{\pi a}\int_{|x-u|\le L}|K_{T,a}(x-u)|^2\,dX_T(x)
 = (P_a*X_T)(u)+o_{L^q}(1)
 = H_{T,a}(u)+o_{L^q}(1),
$$

where under RH the paired Hadamard product and Stirling's formula give

$$
 H_{T,a}(u)=1+\frac{1}{\pi L}\Re\frac{\zeta'}{\zeta}
 \left(\frac12+\frac aL+i(t+u/L)\right).
$$

In the last equality the gamma term is $\log((t+u/L)/(2\pi))/(2\pi L)=1+o(1)$, while the discarded zero tail is $O_a(\log T/(TL^2))$. In particular the source of this formula is not a Dirichlet series expansion in the critical strip. For background on the Poisson identity see [Carneiro et al., Section 4.1](https://arxiv.org/abs/2108.09258).

Set $w=4\pi a-2\pi i v$. The signed discrepancy and the one-sided quantity in the question are

$$
 d_T(a,v)=\mathbb E H_{T,a}(0) H_{T,a}(v)
  -1-2\Re\frac{1-e^{-w}}{w^2},\qquad
 \mathcal E_2(a)=\sup_v(\limsup_{T\to\infty}d_T(a,v))_+ .
$$

The comparison includes the diagonal. The sine model's ordinary difference measure is $\delta_0+(1-S^2)dx$ with $S(x)=\sin(\pi x)/(\pi x)$, $S(0)=1$. Its spectrum is $M_*=\delta_0+\min(|\xi|,1)d\xi$ in the $e^{-2\pi ix\xi}$ convention. Integrating twice or splitting at one gives
$\int_0^\infty \min(\xi,1)e^{-w\xi}\,d\xi=(1-e^{-w})/w^2$.

## Subsequence formulation

The unit-cell moment bounds give subsequential vague limits of $\mathbb E X_T^{\otimes 2}$ by local boundedness. They are invariant under simultaneous translation, by shifting the endpoints of the averaging interval and using Cauchy–Schwarz. Each limit disintegrates as $dx\,R(d(y-x))$ by uniqueness of Haar measure in the first coordinate. Here $R$ is even, positive and uniformly translation bounded. It is positive definite by testing against $f(x)\overline{f(y)}$ before passage to the limit. The Bochner–Schwartz theorem therefore gives a positive even Fourier measure $M=\widehat R$.

The measures $M$ are uniformly translation bounded as well. Majorize a unit interval about the origin by a nonnegative Schwartz function, translate on the spectral side, and bound the resulting modulated inverse transform by its fixed absolute envelope against $R$. The restricted correlations of Montgomery, Hejhal and Rudnick–Sarnak, in [Lagarias and Rodgers, Theorem 2.4](https://arxiv.org/abs/1905.12123), give $M=M_*$ on $(-1,1)$. The unfolding in that theorem may be changed to $L$ on dyadic intervals. Its derivative differs by relative $O(1/\log T)$ there, with a negligible endpoint error by the count moments. For a difference test supported on the Fourier side in $(-1,1)$, multiply in the first position by a Schwartz function of integral one with sufficiently small Fourier support. The resulting two-variable test has total absolute frequency less than two. The diagonal is restored using unit intensity.

Along each such subsequence the signed discrepancy converges, for every fixed $a,v$, to

$$
 D_M(a,v)=2\int_{[1,\infty)}e^{-4\pi a\xi}\cos(2\pi v\xi)\,d\sigma_M(\xi),
 \qquad \sigma_M=(M-d\xi)|_{[1,\infty)}. \tag{1}
$$

Indeed the physical kernel is $P_{2a}$ by convolution. To justify its spectral pairing, first use a compact smooth cutoff in frequency and convolve with a smooth approximate identity in frequency. Smoothing there multiplies the physical transform by a bounded cutoff converging to one. Remove the smoothing and then the frequency cutoff. The exponential tail in frequency is integrable against the uniformly bounded masses of unit cells. On the physical side the discarded high frequencies have inverse transform bounded by $o(1)/(1+x^2)$ by two integrations by parts away from zero. This justifies the formula despite the cusp at zero. The same subsequence works for all fixed parameters by convergence of the measures and the summable tails.

In particular $\mathcal E_2(a)=\sup_{M,v}(D_M(a,v))_+$. No interchange of a growing shift with the large-height limit is required.

## An endpoint bound under RH

For $b=2/3$ let $h(s)=\cos(\pi s/b)$ on $[-b/2,b/2]$ and zero elsewhere, and take $A=h*h/\|h\|_2^2$. Then $A$ is even, nonnegative, supported in $[-b,b]$, and $A(0)=1$. It is the Fourier transform of the nonnegative function $|\check h|^2/\|h\|_2^2$. Consequently the physical test $(1-\cos(2\pi x))|\check h(x)|^2$ and positivity of $R$ give

$$
 0\le \int A(\xi)\,dM(\xi)-\int A(\xi-1)\,dM(\xi).
$$

This also follows by smoothing $h$ inside a fixed compact interval, then using the uniform convergence of the autocorrelations. Decomposing the known frequencies gives the exact identity

$$
 \int A(\xi)dM-\int A(\xi-1)dM =
 1-\int_0^b(1-3s)A(s)\,ds-\int_{[1,\infty)}A(\xi-1)\,dM(\xi).
$$

For $0\le s\le b$, direct integration gives
$A(s)=(1-s/b)\cos(\pi s/b)+\sin(\pi s/b)/\pi$.
The integrals of $A$ and $sA$ on this interval are $4b/\pi^2$ and $b^2/\pi^2$. Hence

$$
 \int_{[1,\infty)}A(\xi-1)dM(\xi)\le 1-\frac{4}{3\pi^2}.
$$

For $q=4\pi a$ large, $e^{-qs}\le A(s)$ throughout $[0,1/3]$ since $-\log A(s)/s$ is bounded there, with limiting value zero at zero. Translation boundedness controls the remaining positive spectral tail. Keeping the Lebesgue term of (1) gives uniformly in $M,v$

$$
 |D_M(a,v)|\le 2e^{-q}\left(1-\frac{4}{3\pi^2}+\frac1q\right)
       +O(e^{-4q/3}). \tag{2}
$$

This improves the leading constant from the elementary Poisson majorant. It leaves the exponent unchanged.

## A single alternating test is sufficient

Fix $1<\kappa<3/2$. For integer $n\ge 2$ put $v_n=0$ for even $n$ and $v_n=1/2$ for odd $n$. The following three assertions are equivalent under the preceding spectral hypotheses.

1. $\mathcal E_2(a)\ll e^{-4\pi\kappa a}$ for all large real $a$.
2. $\limsup_{T\to\infty} d_T(n,v_n)\le C e^{-4\pi\kappa n}$ for every sufficiently large integer $n$, with a common $C$.
3. Every limiting $\sigma_M$ vanishes on $[1,\kappa)$.

The first implication is immediate. The third implies the first by translation boundedness, summing unit intervals starting at $\kappa$. The open endpoint allows an atom at $\kappa$.

For the second implication fix any limit and push the finite signed measure $2e^{-8\pi\xi}d\sigma_M(\xi)$ forward by $u=e^{-8\pi\xi}$ to a measure $\mu$. Put $\beta=e^{-8\pi\kappa}$ and define
$\psi(u)=\sqrt u\cos((\log u)/8)$ for $u>0$ and $\psi(0)=0$. Then

$$
 f_j=\int u^j\,d\mu=D_M(2j+2,0),\qquad
 g_j=\int u^j\psi(u)\,d\mu=D_M(2j+3,1/2).
$$

Increasing a constant to cover finitely many terms gives $f_j,g_j\le C'\beta^j$ for all $j\ge0$. Suppose the right endpoint $b$ of the support of $|\mu|$ exceeds $\beta$. Then $\psi(b)<0$ since its underlying frequency is in $[1,\kappa)$. Let $z_*=1/b$ and form

$$
 F(z)=\int\frac{d\mu(u)}{1-zu},\qquad
 G(z)=\int\frac{\psi(u)\,d\mu(u)}{1-zu}.
$$

Both are holomorphic in $|z|<z_*$. The difference $G(z)-\psi(1/z)F(z)$ extends holomorphically through $z_*$, using the local analytic branch near $b$. Indeed, away from $b$ the denominator stays bounded away from zero, while near $b$ the numerator $\psi(u)-\psi(1/z)$ cancels the pole by the holomorphic divided difference formula.

The functions $P=C'/(1-\beta z)-F$ and $Q=C'/(1-\beta z)-G$ have nonnegative Taylor coefficients at zero. Near $z_*$ from inside the disk they satisfy
$Q(z)=\psi(1/z)P(z)+A_0(z)$ with $A_0$ analytic through $z_*$. For real $y$ just below $z_*$ let $p_j=P^{(j)}(y)/j!$ and $q_j=Q^{(j)}(y)/j!$. They are nonnegative. Uniform Cauchy bounds on the two analytic factors and $\psi(1/y)\le-c<0$ imply

$$
 c p_j\le M R^{-j}+ M\sum_{\ell=1}^j R^{-\ell}p_{j-\ell}
$$

for constants $M,R>0$ independent of $y$. Choose $0<r<R$ with $Mr/(R-r)<c/2$. Induction gives $p_j\le (2M/c)r^{-j}$, so the Taylor disk centered at such a $y$ crosses $z_*$. This continues $P$ and hence $F$ through $z_*$. The Cauchy transform $F(1/w)/w$ would then be holomorphic and real along an interval about $b$. Stieltjes inversion for finite signed measures forces zero measure on that interval, contradicting the definition of $b$. This proves the second implication.

Thus **one scalar upper bound per integer width**, alternating between two shifts, would give the exponential gain. Its proof for zeta ordinates is still missing. This discrete criterion requires all sufficiently large integers. An arbitrary sparse set of widths would not support the power-series step. For instance, the half-lattice process of [Lagarias and Rodgers](https://arxiv.org/abs/1905.12123) agrees in the classical restricted ranges at all orders. Its pair spectrum is $\sum_{j\in\mathbb Z}\delta_{2j}+\operatorname{dist}(\xi,2\mathbb Z)d\xi$, by Poisson summation applied to its lattice pair measure. At $v=1/2$ the two edges give
$2e^{-q}\int_0^1 s e^{-qs}\cos(\pi s)\,ds+O(e^{-2q})\sim 2e^{-q}/q^2$. This shows why those restricted comparisons alone cannot imply assertion 2. It is not a counterexample for actual zeta zeros.

## The joint density and the formalization boundary

For a positive gap vector $g$ put $x_i=\sum_{j\le i}g_j$ and let $x_m$ denote the last position. The reduced Palm kernel is $S(x-y)-S(x)S(y)$. Inserting the root in the full sine determinant and taking a Schur complement gives exactly this determinant on the remaining labels. For an ordered marked tuple, the number of ways to choose $r$ extra points from $k$ skipped points is $\binom{k}{r}$. The factorial density for the marked positions and these extra points gives

$$
 c_r(x)=\frac1{r!}\int_{(0,x_m)^r}
 \det[S(z_i-z_j)]_{z=(0,x_1,\ldots,x_m,y_1,\ldots,y_r)}\,dy.
$$

The determinant is in $[0,1]$ so the absolute series is bounded by $\exp(x_m)$. Inclusion–exclusion removes every tuple with a skipped point and the change from positions to gaps preserves volume. Thus the model density on positive gaps is $\sum_{r\ge0}(-1)^r c_r(x(g))$.

* [SinePalmJanossy](Analysis/SinePalmJanossy.lean) proves the root identity, the measurable coefficients, the summable majorant, the determinant-one change of variables, and the integrated density formula. The theorem `gap_probability` takes a probability space, the measurable gap coordinates and their cumulative positions, and the finite set of eligible skip plans for a bounded event. It uses integrability and the factorial identities for **all** eligible marked tuples, as in [SinePalmGapBlockSieve](Analysis/SinePalmGapBlockSieve.lean). It does not construct the process, or assume that the skipped count already vanishes.
* [MicroscopicZetaGram](Analysis/MicroscopicZetaGram.lean) uses [ZetaFockScaling](Analysis/ZetaFockScaling.lean) to prove the actual coherent-vector identity at any positive width and limits of ordered products of adjacent minors along convergent offset blocks.
* [GramPairEndpoint](Analysis/GramPairEndpoint.lean) treats the signed integral with a real weight against a positive measure. It verifies the two moment transformations, the sign through frequency $3/2$ (open at the right), a tail estimate under support, the scalar endpoint calculation and the majorant induction. The spectral limit construction, Fourier comparisons, analytic continuation and inversion above are paper arguments.

The missing arithmetic input is assertion 2, or an independent argument enforcing 3. Even proving the pair test for every bandwidth would leave the higher-order zero statistics. For GUE one needs all block laws or, for example, the one-sided mixed-moment comparisons of the 26 December note at all orders. No GRH distributional estimate is substituted for these hypotheses.
