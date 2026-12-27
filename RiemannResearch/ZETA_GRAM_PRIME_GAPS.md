# From the zeta Gram to consecutive prime gaps

Let $S(x)=\sin(\pi x)/(\pi x)$, $S(0)=1$. For a prime $p$ let $q$ be the
next prime. The main quantity is the normalized two-row determinant of
the Dirichlet features of the zeta Gram. At the spacing $2\pi/\log p$
and with $p$ spectral samples it is

$$
D_{p,q}=1-\frac{S(p\log(q/p)/\log p)^2}{S(\log(q/p)/\log p)^2}.
$$

For sufficiently large $p$, $(\log p)^2D_{p,q}<8\pi^2/3$ holds exactly
when $q=p+2$. The calculation uses no hypothesis on zeta zeros.
The spectral samples form a chosen arithmetic progression. The conclusion
is a test of a specified pair. Infinitely many crossings remain open.

The formal results in [PrimePowerGammaGram.lean](Analysis/PrimePowerGammaGram.lean)
include the coherent zeta inner product, the finite sine identity
`sine_product` and `sine_minor`, and the nullity and vacancy criteria
for zero occurrences under RH. The determinant estimates, DPP on integer
sites and limiting prime-gap comparisons here are paper arguments.

## Read the integer rows of the zeta features

Fix $\rho>1/2$, $a=2\rho$, $M\ge 2$ integer and $\Delta>0$.
Use the spectral labels $\lambda_j=j\Delta$, $0\le j<M$.
Set

$$
V_{nj}=n^{-\rho+i\lambda_j},\qquad
G=V^*V,\qquad G_{jk}=\zeta(a+\mathrm i(j-k)\Delta).
$$

The last identity follows by summing over $n\ge1$.
The integer $n$ supplies a row of norm $\sqrt M\,n^{-\rho}$.
Normalizing each row removes its amplitude. The two unit rows at
$n,m$ have inner product, up to conjugation,

$$
A_M(\theta)=\frac1M\sum_{j=0}^{M-1}e^{ij\theta},
\qquad \theta=\Delta\log(m/n).
$$

Their $2$ by $2$ Gram determinant is $1-|A_M(\theta)|^2$.
Multiplication by $e^{i\theta}-1$ telescopes the sum. Taking norms gives
$M|A_M(\theta)|\,|\sin(\theta/2)|=|\sin(M\theta/2)|$ even at a full
return. When $\theta\notin2\pi\mathbb Z$ we get

$$
A_M(\theta)=e^{i(M-1)\theta/2}\frac{S(u)}{S(u/M)},
\qquad u=\frac{M\theta}{2\pi}.
$$

At a full return $A_M=1$ directly. For bounded $u$ the centered overlap
is $S(u)+O(u^2/M^2)$. Thus a single prime $p$ already gives a sine
kernel by pairing the rows $1,p$, with $\theta=\Delta\log p$.
The independent variable of the finite sum is the spectral label index.
All Euler weights in the zeta Gram are unchanged.

## The first period of a prime

For $n=p$, $m=q$, $g=q-p$ and $\Delta_p=2\pi/\log p$, each sampled
phase at $p$ is exactly one. The phase increment at $q$ is
$2\pi(1+\delta)$, where $\delta=\log(q/p)/\log p$.
Distinct primes have irrational log ratio by unique factorization, so
$\delta$ is never an integer. Set $M=p$, $u_p=p\delta$, $h=g/\log p$.
Then

$$
D_{p,q}=1-|A_p(2\pi\delta)|^2=1-S(u_p)^2/S(u_p/p)^2,\qquad
0\le h-u_p\le \frac{g^2}{2p\log p}.
$$

The inequality follows by integrating $t/(1+t)$ from $0$ to $g/p$.
For $0<g\le p$, which includes consecutive primes by Bertrand's postulate,
we have $h/2\le u_p\le h$.
For $f=S^2$, elementary differentiation gives
$|f'(x)|\ll\min(x,x^{-2})$ for $x>0$. Thus
$|f(u_p)-f(h)|\ll(\log p/p)\min(h^2,1)$ by the displayed log estimate.
Also $1/S(u_p/p)^2=1+O((u_p/p)^2)$ for all large $p$ and
$f(u_p)\ll\min(1,u_p^{-2})$. Combining these bounds yields

$$
D_{p,q}=1-S(h)^2+O\left(\frac{\log p}{p}\min(h^2,1)\right).
$$

For fixed $g$ the Taylor expansion gives the sharper leading behavior
$\pi^2g^2/(3\log^2 p)$, in particular $4\pi^2/(3\log^2 p)$ for twins.
This asymptotic is along pairs with that gap, without assuming there
are infinitely many. The computation applies to any pair of primes.
Consecutiveness is supplied by the choice of the pair.

There is also a continuous Gram interpretation. The normalized inner
product of $p^{it}$ and $q^{it}$ on $[-H/2,H/2]$ is exactly
$S(H\log(q/p)/(2\pi))$. Choosing $H=2\pi p/\log p$ gives $S(u_p)$.
This explains the extra sampling factor $1/S(u_p/p)$ in the discrete formula.

There is a direct check against the repository's two-prime minor.
By `pairMinor_norm` in [PrimeOrdinateMinors.lean](Analysis/PrimeOrdinateMinors.lean),
the minor at separation $t$ has norm $2|\sin(t\log(q/p)/2)|$. Thus
the modulus $|A_p(2\pi\delta)|$ is also the ratio of minor norms at $p\Delta_p$ and
$\Delta_p$, divided by $p$. The denominator is nonzero. Squaring the
normalized geometric sum recovers `primeKernel` in [ConsecutiveTwoPrimeCollision.lean](Analysis/ConsecutiveTwoPrimeCollision.lean).
That module fixes the primes 2 and 3 and varies the consecutive
zero gap. Here we vary the primes and fix one spectral return.

### A sharp threshold for consecutive primes

There is a deterministic way to read the small determinant. For every
sufficiently large prime $p$ and the next prime $q$,

$$
q=p+2\quad\Longleftrightarrow\quad
(\log p)^2D_{p,q}<8\pi^2/3.
$$

Indeed all other gaps are at least four. For
$4/\log p\le h\le1$, $S$ is nonnegative and decreasing, by differentiating
or integrating the cosine on the centered unit interval. Thus
$1-S(h)^2\ge 1-S(4/\log p)^2$. For $h\ge1$ use $|S(h)|\le1/\pi$.
The uniform determinant error times $\log^2p$ tends to zero. Along
non-twin pairs the scaled lower bound is therefore $16\pi^2/3-o(1)$,
whereas for twins it is $4\pi^2/3+o(1)$. Equivalently, infinitely many
twins would mean that the liminf of this scaled determinant over
consecutive primes equals $4\pi^2/3$. The threshold uses an arithmetic
choice of sites. It provides no estimate of how often the crossing occurs.

## Comparison with the prime-only kernel

The repository's `exists_primeOnlyKernel_sine_bound` from [PrimeOnlySineKernel.lean](Analysis/PrimeOnlySineKernel.lean)
(in namespace `MontgomeryPrimeTrace`) controls a sum over prime sites. Here $e(x)=\exp(2\pi i x)$ and

$$
F_T(h)=\frac1{\log T}\sum_{r\le T,\ r\ \mathrm{prime}}
 \frac{\log r}{r}\,e\left(h\left(\frac{\log r}{\log T}-\frac12\right)\right),
\qquad |F_T(h)-S(h)|\le\frac{C(1+|h|)}{\log T}.
$$

The row sum samples uniform label fractions $j/M$.
The prime-only sum samples logarithmic prime locations with Mertens
weights. Both lead to the Fourier transform of the centered unit interval.
For $g\le B\log p$, taking $T=p$, $h=g/\log p$ shows that the centered
overlap $e^{-i(p-1)\pi\delta}A_p(2\pi\delta)$ and $F_p(h)$ differ by $O_B(1/\log p)$.
For small gaps one can do better. Let $\mu_p$ be the probability law
of $Y=\log r/\log p-1/2$ under the prime weights and $\nu$ the uniform
law on $[-1/2,1/2]$. The estimate
$\sum_{r\le x,\ r\ \mathrm{prime}}\log r/r=\log x+O(1)$, applied at
$x=p^v$ and $x=p$, gives a uniform CDF error $O(1/\log p)$ for
$0\le v\le1$. Write $D_p^{\rm prime}(h)=1-|F_p(h)/F_p(0)|^2$.
For independent $Y,Y'$ of law $\mu_p$,

$$
D_p^{\rm prime}(h)=\mathbb E[1-\cos(2\pi h(Y-Y'))].
$$

For fixed $y$ in the unit interval centered at zero, the derivative in $x$
of this integrand is bounded by $4\pi^2h^2$, using $|\sin z|\le |z|$.
Replace the two marginal laws successively by $\nu$. Integration by parts
against the CDF difference bounds the error of each replacement by
$O(h^2/\log p)$. The uniform integral is exactly $1-S(h)^2$. Hence

$$
D_p^{\rm prime}(h)=1-S(h)^2+O(h^2/\log p),\qquad
D_p^{\rm prime}(g/\log p)-D_{p,q}=O(g^2/\log^3 p).
$$

In particular for fixed gaps the first determinant equals
$\pi^2g^2/(3\log^2p)+O_g(\log^{-3}p)$.
The absolute kernel error alone would be too large to resolve this signal.
No law for the distribution of consecutive prime gaps is used or inferred.

## Determinantal sampling on the positive integers

For the same matrix of Dirichlet features let
$K=VV^*/(M\zeta(a))$. This choice fixes the intensity explicitly.
The finite-rank positive operator $K$ on
the positive integers has trace one, hence is a contraction. It defines
a DPP $\Xi$ by selecting eigenvectors with independent Bernoulli variables
of parameters equal to its eigenvalues and then sampling the projection
DPP. Indeed, Cauchy–Binet sums the squared minors over selected columns
and expectation inserts the products of the corresponding eigenvalues,
giving the minors of $K$. For the projection law the inclusion formula
follows by completing the selected rows to full minors and summing the
squares over completions, or by expanding the determinant generating
function in diagonal variables. Countable sums follow by truncation
of the orthonormal columns and convergence of their Gram matrices.

The one-point intensities are $w_n=n^{-a}/\zeta(a)$, so the point
count has mean one. This normalization produces an inclusion operator
different from the rank-$M$ projection and the finite label $L$-ensemble.
For any distinct integers $n,m$,

$$
\frac{\mathbb P(n,m\in\Xi)}{w_nw_m}
=1-\left|\frac1M\sum_{j=0}^{M-1} e^{-ij\Delta\log(m/n)}\right|^2.
$$

Consequently with $\Delta=\Delta_p$, $M=p$, $n=p$, $m=q$ the normalized
pair inclusion is exactly $D_{p,q}$. Thus the same two-row calculation has a probabilistic interpretation.
The prime sites are supplied as inputs.

### One DPP for a whole interval and a twin-count identity

Choose a single integer $X\ge3$, $M=X$, $\Delta=2\pi/\log X$.
Restrict the process to prime sites by intersecting $\Xi$ with the set
of primes $\mathcal P$. All pairs in the interval use the same kernel. For
$X<n\le2X$, put $x_n=X\log(1+2/n)/\log X$. The normalized pair inclusion
before the restriction is $1-S(x_n)^2/S(x_n/X)^2$ for the pair $n,n+2$.
Write $C_2(X)$ for the number of prime pairs with starts in this interval.
Define the weighted statistic

$$
Z_X=\sum_{\substack{X<n\le2X\\n,n+2\in\Xi\cap\mathcal P}}
\frac{1}{w_n w_{n+2}\,[1-S(x_n)^2]} .
$$

Uniformly in the interval, $x_n\asymp1/\log X$. Taylor expansion gives
$1-S(x_n)^2\asymp x_n^2$ and
$0\le1/S(x_n/X)^2-1\ll x_n^2/X^2$. Hence each actual pair contributes
$1-O(X^{-2})$ in expectation. In particular

$$
0\le C_2(X)-\mathbb E Z_X\ll C_2(X)/X^2\ll 1/X
$$

since there are at most $X$ possible starts. This is absolute recovery in expectation. The weights grow quickly
because the sites have tiny inclusion probabilities. The identity does
not give concentration or a positive expectation on unbounded intervals.
A lower bound on such intervals still requires arithmetic information.

## The prime-power zeta Gram

Use $s_j=\rho-i\lambda_j$, $\rho>1/2$, with the Lean convention of a
conjugate-linear first argument. The prime-power vector has coordinates
$p^{-ks_j}/\sqrt{k}$, $k\ge 1$. Its coherent exponential has inner products

$$
G_{\rho,ij}=\zeta(2\rho+i(\lambda_i-\lambda_j)).
$$

The raw prime-power inner product is the logarithm determined by the
absolutely convergent Euler series. Exponentiating gives the stated kernel.
The domain is exact for the Hilbert realization. With a positive offset
$\varepsilon=\rho-1/2$, the real part in the zeta argument is $1+2\varepsilon$.

For zero-occurrence labels $\lambda_j=\gamma_j$, let
$S_c(n)=\sum_j c_j e^{i\gamma_j\log n}$. The Dirichlet-coordinate
identity is

$$
c^*G_\rho c=\sum_{n\ge1}n^{-2\rho}|S_c(n)|^2.
$$

Every weight is positive. Thus the nullspace is precisely the kernel of
all phase observations. Under RH it equals the Pareto Gram kernel, and
the prime word test identifies it with the vectors whose coefficients
sum to zero on each copy fiber. The equality holds at **each** admissible
$\rho$. Varying the exponent or averaging with positive weights cannot
distinguish copies. In the file name PrimePowerGammaGram, gamma refers to
the ordinates $\gamma_j$. The kernel is the Riemann zeta function.

The pole limit explains the multiplicity lift.
With $t=2\rho-1$, divide the Gram by $\zeta(1+t)$. At a fixed cutoff,
as $t\downarrow0$, each entry tends to the indicator of coincident frequency.
The diagonal identity and the off-diagonal limit are in ZetaFockEnergy.
The limiting matrix is $S^\mathsf{t}S$ for the summation map on fibers.
On each fiber of size $m$ it is the all-ones block $J_m$, whose nonzero
eigenvalue is $m$. The Lean theorem `simple_iff_crossing` relates
simplicity to the off-diagonal energy being strictly below 2 at some positive displacement
for every cutoff. One double occurrence contributes two at every displacement.

## Circle factors and determinantal sampling

The following probability calculations use the normalized zeta Gram.
Let $a=2\rho>1$, $r_p=p^{-a}$, and $\theta_p=(\lambda_i-\lambda_j)\log p$.
For each prime set $h_p(\theta)=(1-r_p)/(1-r_p e^{-i\theta})$.
Then

$$
\frac{G_{\rho,ij}}{\zeta(a)}=\prod_p h_p(\theta_p),
\qquad
|h_p(\theta)|^2=\frac{P_{r_p}(\theta)}{P_{r_p}(0)},
\qquad
P_r(\theta)=\frac{1-r^2}{1-2r\cos\theta+r^2}.
$$

Here $P_r$ is the density on the unit circle relative to normalized Haar
measure. Its Fourier coefficients are $r^{|k|}$. The one-sided coherent
factor retains the phase. Its logarithm also has the exact representation

$$
\log h_p(\theta)=\sum_{k\ge1}\frac{r_p^k}{k}(e^{-ik\theta}-1).
$$

Equivalently let the $N_{p,k}$ be independent Poisson variables of means
$r_p^k/k$. Then $V_p=\sum_k kN_{p,k}$ is geometric on the nonnegative
integers and $N=\prod_p p^{V_p}$ has law $n^{-a}/\zeta(a)$.
All of this is absolutely convergent for $a>1$. The random set of primes
dividing $N$ has independent inclusions of probabilities $r_p$, a diagonal
DPP. The nested events $p^k\mid N$ have positive correlations, so the
same conclusion does not hold for that set of prime powers.

The label DPP is different. For a finite Gram $L=G_\rho$ the probabilities
$\det L_A/\det(I+L)$ normalize by the expansion in principal minors.
Its inclusion kernel is $K=L(I+L)^{-1}$, as follows by expanding
$\det(I+L+D L)/\det(I+L)=\det(I+D K)$ for diagonal $D$.
Another natural kernel on labels is the orthogonal projection onto the
range of $G_\rho$. By the nullspace theorem, it averages within fibers.
Its blocks are $J_m/m$, giving exactly one uniformly selected occurrence per
distinct ordinate. This is the logarithmic projection law from the repository.
The expected vacancy is the number $N(T)$ of occurrences minus the number $d(T)$ of distinct ordinates. By `zeta_vacancy` this is exactly the nullity of the zeta Gram at each admissible exponent. The finite $L$-ensemble
has additional vacancies and should be kept separate.

On the integer side let $V_{nj}=n^{-\rho+i\lambda_j}$. For distinct labels
$G_\rho=V^*V$ is invertible. The rank-$d$ projection $VG_\rho^{-1}V^*$
defines a DPP on the positive integers. Its probability of a $d$-set $A$
is $|\det V_A|^2/\det G_\rho$ by finite Cauchy–Binet followed by truncation.
Multiple labels must be collapsed or a pseudoinverse used.


## When the Poisson kernel gives the sine process

Use $x\in\mathbb R/\mathbb Z$, Haar probability $dx$ and $e(x)=e^{2\pi i x}$.
For $0<r<1$ the Poisson kernel itself is an inclusion kernel,

$$
P_r(2\pi(x-y))=\sum_{k\in\mathbb Z} r^{|k|}e(k(x-y)).
$$

The spectrum is summable in $[0,1]$, including the sure constant mode.
Select modes independently with these Bernoulli probabilities, then draw
the projection process given the selected modes. The same Cauchy–Binet
argument as above gives the stated kernel. Only finitely many modes are
selected almost surely, and their count equals the number of points.
The mean count is $I_r=(1+r)/(1-r)$. A Poisson point process with this
intensity would have a positive chance of being empty. This DPP cannot
be empty. Also the one-prime analytic factor $(1-r e(x-y))^{-1}$ defines
its own DPP with the nonnegative modes only. Setting $r=p^{-2\rho}$ gives
the individual prime factor up to the orientation of the phase.

The **unconditioned** limit as $r\uparrow1$ at unit density is

$$
\frac{P_r(2\pi u/I_r)}{I_r}
=\left(1+\frac{4r}{(1-r)^2}\sin^2(\pi u/I_r)\right)^{-1}
\longrightarrow \frac{1}{1+\pi^2u^2}.
$$

It has no zeros. The sine kernel vanishes at all nonzero integers.
The limit here varies the circle parameter freely. For a fixed prime
in the convergent zeta Gram one has $r=p^{-2\rho}<1/p$.

### A sine limit by conditioning on the count

There is a direct route from the same Poisson DPP to the sine process.
Keep $r$ fixed, condition on **exactly** $n=2m+1$ points, and unfold by
$n$. This event has positive probability since the central set of modes
$B=\{-m,\ldots,m\}$ has positive probability of being selected exactly.
Write $F$ for the selected modes and $H=|B\setminus F|=|F\setminus B|$
under the conditioning. All probabilities and expectations in the next
calculation are conditional on the count.

For $0<|i|\le m$ and $|j|>m$ exchange $i,j$. Independence before
conditioning gives

$$
\Pr(i\notin F,j\in F)=
\frac{r^{|j|}(1-r^{|i|})}{r^{|i|}(1-r^{|j|})}
\Pr(i\in F,j\notin F)
\le r^{|j|-|i|}.
$$

The constant mode never leaves. Counting all missing and extra mode
pairs and summing the geometric series gives

$$
\mathbb E H^2\le 4\sum_{i=1}^m\sum_{j=m+1}^\infty r^{j-i}
=\frac{4r(1-r^m)}{(1-r)^2}.
$$

Given $F$, the rescaled kernel $Q_F(u)=n^{-1}\sum_{k\in F}e(ku/n)$
therefore satisfies

$$
\mathbb E\sup_{u\in\mathbb R}|Q_F(u)-Q_B(u)|
\le\frac{2\mathbb E H}{n}\le\frac{4\sqrt r}{n(1-r)},\qquad
Q_B(u)=\frac{S(u)}{S(u/n)}.
$$

The quotient is understood by continuity. It converges to $S(u)$ locally
uniformly. Given the modes, every rescaled correlation is a determinant
with diagonal one, bounded by one by positivity. For order $k$, expanding
the determinant bounds the difference by $k!\,k$ times the maximum entry
error because all entries have modulus at most one. Taking expectations
gives convergence of each correlation to the sine determinant, locally
uniformly. The unit bound dominates the Laplace functional series on each
bounded window by the exponential series of its length, proving local
point-process convergence. Conditioning on the count alone gives a mixture
of projections at finite $n$. This proof takes expectations of determinants,
without replacing them by a determinant of expectations.

For the **one-prime analytic factor**, take $B=\{0,\ldots,n-1\}$ and
any positive $n$. The same exchange gives $\mathbb E H^2\le r/(1-r)^2$.
The deterministic kernel acquires only the phase
$e^{\pi i(n-1)u/n}$, which cancels from all determinants. Thus the DPP
of a single prime factor has the same conditional sine limit.
This concerns an unusually large point count in an auxiliary circle
process. It imposes no distribution on the actual consecutive primes.

### Back to the next prime

Take the one-sided circle process for $r_p=p^{-2\rho}$, condition on
$p$ points, and let $g^{(2)}_{p}$ denote its conditional two-point
density divided by $p^2$ in the original circle coordinates. At the
angle $\delta=\log(q/p)/\log p$ modulo one, the conditional first
intensity is $p$ everywhere. Given the occupied modes, the normalized
two-point determinant is $1-|Q_F(p\delta)|^2$. The initial $p$ modes
give $1-|Q_B(p\delta)|^2=D_{p,q}$ exactly. Therefore

$$
\left|g^{(2)}_{p}(0,\delta)-D_{p,q}\right|
\le \frac{4\sqrt{r_p}}{p(1-r_p)}
=O(p^{-1-\rho}).
$$

This uses $||z|^2-|w|^2|\le2|z-w|$ on the unit disk and the one-sided
exchange bound. The error survives multiplication by $\log^2p$ with
limit zero. Consequently the same eventual threshold $8\pi^2/3$
detects twin pairs using this conditional two-point function.
The symmetric Poisson kernel has twice the stated error bound for odd
$p$ and the same threshold. The evaluation is at a displacement supplied
by the next prime, independently of the random point configuration.
