# Pareto inverse Fourier at a finite zeta cutoff

The target is a strict lower bound of absolute accuracy two. The Fourier
calculation identifies the exact obstruction. The RH-only proportional
estimate below does not attain that accuracy. This note uses the notation of
[the Lean development](Analysis/ParetoMixed.lean) and the signed criterion
proposed in the December 22 discussion. Sections 1–3 explain the formalized
reductions. Sections 4–6 are paper arguments.

## 1. Normalization and arithmetic side

Use the characteristic-function convention with phase $d\,u$. Put
$a_0=1$ and $a_j=1+1/(j+1)$ for $j\ge1$. For a Pareto variable with
survival $x^{-a}$ on $x\ge1$, its logarithm has density
$a e^{-au}$ on $u>0$. Subtract two independent copies of this logarithm.
The difference has density $a e^{-a|u|}/2$ by direct convolution.
Consequently the sum of $k+1$ independent such differences has characteristic
function and twice its density given by

$$
 K_k(d)=\prod_{j=0}^k\frac{a_j^2}{a_j^2+d^2},\qquad
 W_k(u)=\sum_{j=0}^k c_{j,k} a_j e^{-a_j|u|},\qquad
 c_{j,k}=\prod_{\substack{0\le l\le k\\l\ne j}}
                 \frac{a_l^2}{a_l^2-a_j^2}.
$$

Indeed the partial fractions in $d^2$ follow by multiplying through by
the denominator and evaluating at $-a_j^2$. Each individual cosine integral
is $2a_j^2/(a_j^2+d^2)$. Uniqueness of Fourier transforms of finite measures
and continuity identify the density everywhere. Thus $W_k\ge0$ and
$\int W_k=2$, although individual partial fractions have different signs.
Lean uses the divided difference recursion in `dd` to avoid explicit coefficients.
Starting with a variable width $a$, appending $b=a_{j}$ replaces a reading
$f(a)$ at the previous level by
$(b^2 f(a)-a^2 f(b))/(b^2-a^2)$.
For $f(a)=a^2/(a^2+d^2)$ this multiplies $f(a)$ by $f(b)$.
This proves the same partial fractions by induction. The Lean theorem
`weight_fourier` proves the integral identity for the recursive weight.

Use distinct ordinates with analytic multiplicities $m_\gamma$ under RH.
Write $N=N(T)=\sum_{0<\gamma\le T}m_\gamma$. Define

$$
 L(s)=\frac1s+\frac1{s-1}-\frac12\log\pi+
              \frac12\psi(s/2),\qquad
 \alpha_k(y)=\sum_{j=0}^k c_{j,k}a_j\Re L(1/2+a_j+iy),
$$

$$
 A_k=\sum_{0<\gamma\le T}m_\gamma\alpha_k(\gamma),\qquad
 M_k=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}W_k(\log n)
                   \sum_{0<\gamma\le T}m_\gamma\cos(\gamma\log n).
$$

Here $\psi=\Gamma'/\Gamma$. Each series before forming divided differences
converges absolutely, as its real exponent is at least $3/2$. The completed
logarithmic derivative is $\xi'/\xi=L+\zeta'/\zeta$, with
$-\zeta'/\zeta=\sum\Lambda(n)n^{-s}$. This fixes the sign of $M_k$.
There is no additional trivial-zero sum when using this completed formula.
All prime powers and both rational terms remain. The Lean declaration
`mixed_sum` proves the arithmetic sum without RH.

## 2. The strict lower bound and the RH-only estimate

Under RH the real part of the completed logarithmic derivative multiplied
by $a$ is the sum of $m_\eta a^2/(a^2+(y-\eta)^2)$ over the full zero set.
This is [PrimeMultiplicity.prime_sum](Analysis/PrimeMultiplicity.lean).
Applying the same finite divided differences gives the following identity.

$$
 \begin{aligned}
 D_k&=A_k-M_k-N=E+G_k,\\
 E&=\sum_{0<\gamma\le T}m_\gamma(m_\gamma-1),\\
 G_k&=\sum_{0<\gamma\le T}m_\gamma
        \sum_{\eta\ne\gamma}m_\eta K_k(\gamma-\eta).
 \end{aligned}
$$

The inner sum includes negative ordinates and ordinates above $T$.
The diagonal contributes $m_\gamma^2$ before subtracting $N$.
The inner series is summable at $k=0$ and dominated by that series at each
$k$. Its off-diagonal part tends to zero for **fixed** $T$.
Thus $D_k<2$ forces $E=0$ by evenness. If $E=0$ then $D_k<2$ for all
sufficiently large $k$. Conjugation and the absence of a real nontrivial
zero complete the cofinal equivalence. The formal proof invokes the
repository's exact collision criterion.

The RH-only [collision bound](Analysis/MontgomeryCubeRootGap.lean) gives
$N+E<1.3206893842 N$ for all sufficiently large $T$. In particular

$$
 M_k>A_k-1.3206893842 N
$$

for all sufficiently large $T$ and then all sufficiently large $k$
depending on $T$. One double zero costs exactly two units of $E$.
This proportional estimate can accommodate that cost indefinitely.

For a finite-scale version choose $\delta>0$ no larger than one, any
positive cutoff ordinate or any positive difference in absolute value from
a cutoff ordinate to a positive ordinate at most $T+1$. This is possible
by finiteness. It separates every distinct inner ordinate, including those
outside that range. With $q=4/(4+\delta^2)$, positivity gives
$G_{k+1}\le qG_k$ and therefore

$$
 \frac{D_{k+1}-q D_k}{1-q}\le E\le D_{k+1},\qquad
 M_k>A_k-1.3206893842 N-q^kD_0.
$$

The last inequality holds for all $k$ at each sufficiently large $T$.
The separation need not be uniform in $T$.

## 3. An optimized upper bound from three signed readings

Put $a=a_{k+1}$, $b=a_{k+2}$ and

$$
 U=b^2(D_{k+1}-D_{k+2}),\qquad
 V=b^2\{a^2(D_k-D_{k+1})-U\}.
$$

For an off-diagonal pair put $x=(\gamma-\eta)^2$. Its kernels at levels
$k+1,k$ equal its kernel at $k+2$ times $1+x/b^2$ and
$(1+x/b^2)(1+x/a^2)$ respectively. Therefore $U,V$ are the first and
second moments of $x$ for the off-diagonal mass at level $k+2$. Each
moment is finite by the same identities. For every real $c$,

$$
 D_{k+2}-2cU+c^2V
 = E+\sum_{0<\gamma\le T} m_\gamma
       \sum_{\eta\ne\gamma}m_\eta K_{k+2}(\gamma-\eta)(1-cx)^2.
$$

In particular $c=1/d^2$ annihilates both signs of a prescribed gap $d\ne0$.
If $V>0$, the minimum occurs at $c=U/V$ and gives

$$
 E\le D_{k+2}-U^2/V.
$$

If $V=0$, the off-diagonal mass vanishes since $x^2>0$ there.
At a nonempty cutoff the conjugate of a cutoff zero already gives $V>0$.
Thus a sufficient three-reading inequality at such a cutoff is

$$
 M_{k+2}>A_{k+2}-N-2-U^2/V.
$$

It can certify simplicity even before the original kernel resolves all
gaps. In Lean the existential test with unrestricted $c$ is equivalent
cofinally to simplicity. The forward direction bounds $E$ and then takes
a possibly larger scale in the original test. The reverse direction
uses $c=0$. The three readings are correlated, so the correction by
itself supplies no independent proof of the strict inequality.

## 4. Removing the archimedean term on paper

This section and those below are separate from the Lean verification.
For $T\ge0$ and $k\ge1$ we have the uniform bound

$$
 |A_k|\le N\left[
  2(64/69)^{k+1}+\frac{7+\log(1+T)}{\sqrt{k+1}}+\frac{2}{\pi k}
 \right]\le \frac{N(12+\log(1+T))}{\sqrt k}.
$$

To prove it, define $F(s)=\psi(1/4+s/2)/2-(\log\pi)/2$
and $g(y)=\Re F(iy)$. For $\Re z\ge1/4$ the
[digamma expansion, DLMF 5.7.6](https://dlmf.nist.gov/5.7.E6)
gives $\psi(z)=\lim_{n\to\infty}(\log n-\sum_{j=0}^{n-1}1/(z+j))$.
Compare the sum with $\int_0^n dx/(z+x)=\log(z+n)-\log z$
using the principal logarithm. On each unit interval the error against
the left endpoint is bounded by the integral of $|z+x|^{-2}$ there,
by the fundamental theorem of calculus. Thus
$|\psi(z)-\log z|\le1/\Re z\le4$. This implies
$|g(y)|\le7/2+\log(1+|y|)/2$ since
$1/4\le|1/4+iy/2|\le1+|y|$ and $\log(4\pi)<3$.

Integrate $F(s)a/(a^2-(s-iy)^2)$ upwards along the imaginary axis
and close to the right on a semicircle centered at $iy$. The arc tends
to zero by the logarithmic growth just proved. Orientation is clockwise
and the only interior residue is $-F(a+iy)/2$. Taking real parts after
dividing by $i$ yields the Poisson formula. Multiplying by $a$,
combining the partial fractions and pairing the two rational terms gives

$$
 \alpha_k(y)=2\Re K_k(y+i/2)+
       \frac1\pi\int_{\mathbb R} K_k(t)g(y-t)\,dt .
$$

Indeed the rational part for a single width is
$\Re[a/(a+1/2+iy)+a/(a-1/2+iy)]$,
equal to $2\Re[a^2/(a^2+(y+i/2)^2)]$.

There is no critical-line zero with $|y|\le3/4$. Partial summation first
in $\Re s>1$ and then continuation to $\Re s>0$ gives
$\zeta(s)=(s+1)/(2(s-1))-s\int_1^\infty(\{x\}-1/2)x^{-s-1}dx$.
At $s=1/2+iy$ the integral has modulus at most one and
$|s-1|=|s|$. On $0\le y^2\le9/16$,
$|s+1|^2-4|s|^4=2-y^2-4y^4>0$.
Hence for all cutoff ordinates,
$|a_j^2+(y+i/2)^2|\ge a_j^2+5/16$.
Using $a_j\le2$ gives the displayed geometric term.

Finally $K_k(t)\le(1+t^2/4)^{-k-1}$.
The comparison function has integral divided by $\pi$ equal to
$2\binom{2k}{k}/4^k\le2/\sqrt{k+1}$ by $t=2\tan\theta$,
integration by parts and induction on $k$. Its absolute first moment
divided by $\pi$ is $4/(\pi k)$ by direct integration.
Use $\log(1+|y-t|)\le\log(1+T)+|t|$ to conclude. For the looser
bound, $\sqrt{k}(64/69)^{k+1}\le\sqrt{69/(10e)}<2$ follows by
maximizing $\sqrt{x}\exp(-5x/69)$.

## 5. A finite prime-power test without background terms, on paper

Let $P=\lceil e^{4k}\rceil$ and truncate the sum for $M_k$ at $n\le P$,
writing $M_{k,P}$ for the result. If $Y$ is the sum of the independent
differences with indices $1,\ldots,k$, convolution with the zeroth
density gives $W_k(u)=\mathbb E e^{-|u-Y|}$. Since
$-|v|\le -3v/4$ for every $v$, the moment generating functions give

$$
 W_k(u)\le e^{-3u/4}\prod_{j=1}^k
      (1-9/(16a_j^2))^{-1}\le (16/7)^k e^{-3u/4}.
$$

For $k\ge1$ the function $(\log x)x^{-5/4}$ decreases on $x\ge e^{4k}$.
Bounding the trace in modulus by $N$, using $\Lambda(n)\le\log n$ and
integrating this function from $e^{4k}$ to infinity shows

$$
 |M_k-M_{k,P}|\le 16N(k+1)(16/(7e))^k.
$$

Consequently, under RH, simplicity is equivalent to having arbitrarily large
$T$ with some integer $k\ge1$ satisfying all three inequalities

$$
 k>4[N(12+\log(1+T))]^2,\quad
 16N(k+1)(16/(7e))^k<1/2,\quad
 M_{k,P}\ge -N-1 .
$$

Indeed $|A_k|+|M_k-M_{k,P}|<1$, so the last inequality implies $D_k<2$.
Conversely under simplicity, for each fixed $T$ the truncation error,
$A_k$ and $G_k$ all tend to zero and $M_{k,P}\to-N$.
The cutoff $P$ is a sufficient theoretical cutoff and may be very large.
The last inequality still needs an independent signed estimate.
Absolute bounds on individual prime powers were used only for the tail.

## 6. Necessary scale of the original test, on paper

Even if every zero is simple, the unmodified test needs a growing $k$.
List the $N\ge5$ positive **occurrences** up to $T$ in increasing order
with repetitions. Their $N-1$ adjacent gaps $d_i$ are nonnegative with
sum at most $T$. Both orders of each adjacent pair occur in $D_k$.
In particular ties contribute through $E$. With
$S_k=\sum_{j=0}^k a_j^{-2}$ and $\mu=T/(N-1)$ we have

$$
 D_k\ge2\sum_i K_k(d_i)\ge 2\sum_i e^{-S_k d_i^2},
$$

where the second inequality follows from $\log(1+t)\le t$.
Put $r=\log(N-1)\ge\log4$. On $x\ge0$,

$$
 e^{-r x^2}\ge e^{-r}(1+2r-2rx).
$$

The derivative of the difference is $2r(e^{-r}-xe^{-rx^2})$.
The function $xe^{-rx^2}$ increases up to $1/\sqrt{2r}<1$ and then
decreases, giving possible minima of the difference only at zero and
one. Its value at one is zero and its value at zero is nonnegative
since $e^r\ge1+2r$ for $r\ge\log4$.

If $S_k\mu^2\le r$, apply this inequality with $x_i=d_i/\mu$.
Their sum is at most $N-1$, hence $D_k\ge2(N-1)e^{-r}=2$.
Thus a pass requires

$$
 k+1\ge S_k>\frac{(N-1)^2}{T^2}\log(N-1).
$$

By the usual [zero-count asymptotic](Analysis/ActualZeroCountAsymptotics.lean),
the right side is $(1/(4\pi^2)+o(1))\log^3 T$.
This necessary condition concerns the original positive product kernel.
It gives no upper estimate for the multiplicity excess.
