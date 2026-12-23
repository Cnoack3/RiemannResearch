# Pareto inverse Fourier at a finite zeta cutoff

The target is a strict lower bound of absolute accuracy two. The Fourier
calculation identifies the exact obstruction. The RH-only proportional
estimate below does not attain that accuracy. This note uses the notation of
[the Lean development](Analysis/ParetoMixed.lean) and the signed criterion
proposed in the December 22 discussion. Sections 1–3 explain the formalized
reductions. Sections 4–5 are paper arguments. Section 6 proves the necessary
degree bound in Lean. Section 7 gives the fixed-degree obstruction, with a
separate paper estimate for the background.
Section 8 treats two sine determinants. Section 9 gives the formalized
one-point Palm result. Section 10 returns to the original mixed sum and
its indicator limit.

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

The estimates in sections 4 and 5 are paper arguments.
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

<a id="6-necessary-scale-of-the-original-test-on-paper"></a>

## 6. Necessary scale of the original test

The [degree proof](Analysis/ParetoMixedDegree.lean) uses the original signed
test under RH. Write $N=N(T)\ge5$ and $m=N-1$. The finite sum for $A_k$ and
the cosine trace in $M_k$ count positive occurrences through $T$ with their
analytic multiplicities. The identity $A_k-M_k=\mathrm{energy}(k,T)$ has
all nontrivial zeros in each inner sum. Restricting the inner sum to the
same positive cutoff gives a lower bound by positivity.

Sort the $N$ occurrences, retaining repetitions. Their $m$ interior gaps
$d_i$ are nonnegative and telescope to the last ordinate minus the first,
at most $T$. The interval between the last ordinate and $T$ is excluded.
Subtracting $N$ removes only self-pairs. Both orders of each adjacent pair
remain, including two distinct labels at a common ordinate. Hence

$$
 D_k=A_k-M_k-N\ge 2\sum_i K_k(d_i)\ge 2\sum_i e^{-S_k d_i^2}.
$$

The second inequality uses $1+t\le e^t$ on each factor.
In Lean, $K_k(d)$ is `window k d * kernel 1 d`. The initial width is
$a_0=1$ and the remaining $k$ widths are $a_j=(j+2)/(j+1)$ for $1\le j\le k$.
In particular `width 0` is never used. Define $H_n^{(p)}=\sum_{i=1}^n i^{-p}$
and $H_n=H_n^{(1)}$. Expanding $(1-1/(j+2))^2$ gives the exact finite formula

$$
 S_k=\sum_{j=0}^k a_j^{-2}
 = k+1-2(H_{k+2}-H_2)+H_{k+2}^{(2)}-H_2^{(2)}\le k+1 .
$$

The upper bound is strict for $k>0$ by `S_lt`.

### A supporting line valid at zero gaps

Put $r=\log m\ge\log4$. The lemma `gaussian_support` proves for $x\ge0$

$$
 e^{-r x^2}\ge e^{-r}(1+2r-2rx).
$$

Here is the elementary proof used in Lean. Set $z=r(1-x^2)$ and multiply
through by $e^r$. It suffices to bound $e^z$ below by
$1+z+r(1-x)^2=1+2r-2rx$.

* For $0\le x\le1/2$, use $e^z\ge4(1+z-\log4)$. The difference between this
  lower bound and the target is
  $(3-2\log4)+2(r-\log4)+2rx(1-2x)\ge0$.
* For $1/2\le x\le1$, we have $z\ge0$ and $r(1+x)^2\ge3$ since $\log4\ge4/3$.
  Thus $e^z\ge(1+z/3)^3\ge1+z+z^2/3\ge1+z+r(1-x)^2$.
* For $x\ge1$ only a positive target needs proof. Then $2r(x-1)<1$,
  so $x\le2$ and $z\ge-2$. Use $e^z\ge(1+z/2)^2$ and $r(1+x)^2\ge4$.

### Necessary degree

If $S_k\le(m/T)^2r$, take $x_i=md_i/T$. Then $\sum_i x_i\le m$ and

$$
 D_k\ge2e^{-r}\sum_i(1+2r-2rx_i)\ge2me^{-r}=2.
$$

Consequently `pass_requires_harmonic` gives

$$
 M_k>A_k-N-2\quad\Longrightarrow\quad
 \left(\frac{N-1}{T}\right)^2\log(N-1)
 < k+1-2(H_{k+2}-H_2)+H_{k+2}^{(2)}-H_2^{(2)} .
$$

By the [zero-count normalization](Analysis/ActualZeroCountNormalization.lean),
$(N-1)/(T\log T)\to1/(2\pi)$ and $\log(N-1)/\log T\to1$.
Thus the left side divided by $\log^3T$ tends to $1/(4\pi^2)$ without RH.
Under RH, for every $c<1/(4\pi^2)$ and all sufficiently large $T$, every
passing $k$ satisfies $k+1>c\log^3T$. This allows $k$ to depend on $T$.

This obstruction concerns the unmodified product. It supplies no passing
degree. An independent lower bound $M_k>A_k-N-2$ for some $k$ at arbitrarily
large heights remains open and, under RH, is equivalent to simplicity by
`ParetoMixed.cofinal_iff`.

## 7. Fixed degree, including degrees one and two

The [fixed-degree proof](Analysis/ParetoMixedFixedDegree.lean) applies to the signed sum.
The parameter $k$ in `ParetoMixed.Pass` is the degree index of a product of
$k+1$ rational factors. Under RH at degree two,

$$
 A_2-M_2=\sum_{0<\gamma\le T}m_\gamma\sum_\eta m_\eta
 \frac{1}{1+d^2}\frac{9}{9+4d^2}\frac{16}{16+9d^2},
 \qquad d=\gamma-\eta .
$$

Put all positive occurrences up to $T$ in $B=\lfloor T\rfloor+1$
unit intervals $[j,j+1)$ with occupancies $n_j$. Retaining only
within-interval pairs gives

$$
 A_k-M_k\ge 2^{-k-1}\sum_j n_j^2
 \ge \frac{N^2}{2^{k+1}B}.
$$

Each factor is at least $1/2$ there. All other terms are nonnegative.
The last inequality is Cauchy–Schwarz, or use the square completion
$\sum n_j^2\ge 2cN-Bc^2$ with $c=N/B$.
As $N/T\to\infty$, the quotient $(A_k-M_k)/N$ tends to infinity
for any fixed degree. In particular $M_2<A_2-N-2$ eventually. This
holds even assuming simplicity. The cofinal theorem allows $k$ to
depend on $T$.

### The background grows at fixed degree (paper argument)

One can see why the lower bound fails on the arithmetic side too.
The three widths are $1,3/2,4/3$. In that order the coefficients
$c_{j,2}$ are $144/35,256/85,-729/119$. Thus
$\sum_j c_{j,2}a_j=276/595$. For each of these fixed widths the
[digamma asymptotic, DLMF 5.11.2](https://dlmf.nist.gov/5.11.E2)
and the two rational terms give
$\Re L(1/2+a_j+iy)=\frac12\log(y/(2\pi))+O(1/y)$ for $y\ge1$.
Partial summation gives
$\sum_{1<\gamma\le T}m_\gamma\log(T/\gamma)\le
\int_1^T N(u)\,du/u=O(T\log T)=O(N(T))$. The bounded initial
range contributes only finitely many terms. Consequently

$$
 A_2(T)=\frac{138}{595}N(T)\log T+O(N(T)),\qquad
 |M_2(T)|\le N(T)\sum_j |c_{j,2}|a_j\sum_{n\ge2}\frac{\Lambda(n)}{n^{3/2}}
 =O(N(T)).
$$

The second inequality follows from the modulus bound on the cosine trace
and the absolute convergence of each of the three series. All constants
are independent of the height. The background estimate for growing $k$
at fixed height gives no smallness in this reversed order of limits.

## 8. What changes for the sine–Palm test (paper argument)

Here the index two means a determinant of size two. Let
$S(u)=\sin(\pi u)/(\pi u)$, with $S(0)=1$. The reduced Palm kernel
is $K^0(x,y)=S(x-y)-S(x)S(y)$. With $s=S(x),t=S(y),v=S(x-y)$,
direct calculation gives

$$
 1-\det[K^0(x_i,x_j)]_{i,j=1}^2
 =v^2+s^2+t^2-2stv\ \ge\ v^2,
 \qquad (x_1,x_2)=(x,y).
$$

Indeed $s^2+t^2-2stv=(s-vt)^2+(1-v^2)t^2$.
The same $v^2$ is exactly one minus the two-point determinant of
the ordinary sine kernel. At equal inputs both determinants vanish.
Replacing the rational kernel in section 7 changes the arithmetic
transform. There is no identification with the original $A_2-M_2$.

Even the new deficit at the usual unfolding has a macroscopic cost.
Set $x_j=\gamma_j\log T/(2\pi)$ for positive occurrences up to $T$,
including repetitions, and let $Q_r=\sum_{i,j} S(r(x_i-x_j))^2$.
The triangular Fourier identity gives, for $0<r<1$,

$$
 Q_1=\int_{-1}^1(1-|u|)\left|\sum_j e^{2\pi i u x_j}\right|^2du
 \ \ge\ r Q_r.
$$

By [Montgomery (1973), Corollary 1, equation (6)](https://public.websites.umich.edu/hlm/paircor1.pdf),
under RH the version of $Q_r$ weighted by
$4/(4+(\gamma_i-\gamma_j)^2)$ is asymptotic to
$(1/r+r/3)N$. This weight is at most one. Thus
$\liminf Q_1/N\ge 1+r^2/3$ for each fixed $r<1$, and hence at least
$4/3$ by taking the supremum. Subtracting the $N$ self-pairs leaves
at least $(1/3-o(1))N$ for either deficit. No endpoint uniformity or
GUE hypothesis is used. A sine–Palm limit at the usual scale therefore
cannot give the absolute two-unit bound by this substitution.

## 9. One-point reduced Palm certificates

The [one-point development](Analysis/SinePalmOne.lean) uses a single
anchor $i$ at a time. An ordinary one-point sine determinant is $S(0)=1$
at every site. With the origin translated to the chosen occurrence, the
one-by-one **reduced Palm** determinant is $K^0(x,x)=1-S(x)^2$.
The anchor is also included in the complementary reading. It contributes
one. Put $R=2\pi B$, $d_{ij}=\gamma_i-\gamma_j$ and

$$
 \begin{aligned}
 L_i(T,R)
 &=\sum_{j=1}^{N} S(Rd_{ij}/(2\pi))^2\\
 &=\frac1R\int_{-R}^R (1-|u|/R)
       \sum_{j=1}^{N}\cos(ud_{ij})\,du,\qquad R>0.
 \end{aligned}
$$

This is the angular Fourier convention for the same sine kernel.
The sum of the one-point Palm determinants for this anchor is $N-L_i$.
The sum of the readings over all anchors is exactly the triangular
integral of the squared modulus of the ordinate sum.

### Absolute threshold for one anchor

If $L_i<2$ then the analytic order of its root is one. Indeed every
occurrence at the anchor height, including each copy of that root,
contributes one. Conversely, take $\delta>0$ separating **unequal**
heights up to $T$, with no restriction on ties. If $m_i$ denotes the
total occurrence count at the height of $i$, then for all $i$

$$
 m_i\le L_i(T,R)\le m_i+\frac{4N}{R^2\delta^2}.
$$

In particular $R\delta>2\sqrt N$ makes $L_i<2$ equivalent to $m_i=1$.
A suitable $\delta$ exists by finiteness. Under RH, $m_i$ is the analytic
order of the unique complex root at that height. Thus the exact remaining
condition for global simplicity is

$$
 \forall H\ \exists T\ge H\ \exists R>0\
     \forall i\le N(T),\quad L_i(T,R)<2.
$$

The Lean theorem `one_cofinal_iff` proves this equivalence under RH.
The need for an independent bound at **every** anchor remains.

### What follows independently from RH

Let $P(T,R)$ count anchors with $L_i(T,R)<2$. Since $L_i\ge1$,
the pointwise bound $2-L_i\le\mathbf1_{\{L_i<2\}}$ gives

$$
 P(T,R)\ge 2N-\sum_i L_i(T,R).
$$

At $R=\log T$, the repository's [unit tent limit](Analysis/FZDyadicEndpoint.lean)
gives $\sum_i L_i/N\to4/3$. Hence every fixed proportion below $2/3$
passes eventually. The combined deficit still exceeds two after
subtracting the $N$ self-pairs. In fact the contribution from distinct
heights alone exceeds $N/80$ eventually by the
[collision bound](Analysis/MontgomeryCubeRootGap.lean). At sufficiently
large $T$, taking $R$ sufficiently large depending on $T$ makes the
proportion of passing anchors greater than $0.6793106158$. This follows
by the fixed-height limit of the total, which is the collision count
$C(T)=\sum m_\gamma^2$, and the same collision bound.

There is a wider obstruction for the combined deficit. Write
$D=T\log T/(2\pi)$, $Q_r=\sum_i L_i(T,r\log T)$ and $H_r=r^2 Q_r/D$.
For any fixed $0<r<2$ the repository's
[positive dyadic loss](Analysis/FZDyadicInterior.lean) gives, under RH,
$4H_r-H_{2r}\ge a_r>0$ eventually. Every tie cancels from this
difference. Since $Q_{2r}\ge C(T)$,

$$
 Q_r-C(T)\ge Q_r-Q_{2r}\ge \frac{a_r}{4r^2}D.
$$

This estimate concerns the sum over all anchors. It is compatible with
every individual reading being below two.

## 10. The original mixed sum as the degree goes to infinity

[The indicator proof](Analysis/ParetoMixedIndicator.lean) returns to the
prime powers and ordinates in sections 1–2. The product index $k$ here
can grow independently of the number of sites in a sine determinant.
The spectral weight is one at zero and satisfies

$$
 0\le K_k(d)\le\left(\frac4{4+d^2}\right)^{k+1}.
$$

Hence it converges pointwise to $\mathbf1_{\{d=0\}}$. Equality of
ordinates does not require equality of occurrence labels. Among the
$m_\gamma^2$ ordered pairs at a root, $m_\gamma$ are self-pairs.
Under RH this gives the exact margin and fixed-height limit

$$
 M_k-(A_k-N-2)=2-E-G_k\longrightarrow 2-E .
$$

In particular a double zero makes the margin nonpositive at every
subsequent cutoff for every degree. Its limiting contribution to $E$ is two.

### Resolving the integer at a finite index

Use $\delta$ and $q$ from section 2. Choose $k$ such that
$q^k D_0<1$. Every sufficiently large index does this at a fixed
height. No knowledge of $E$ is used in the resolution test. Then

$$
 E=\lfloor D_k\rfloor,\qquad
 \begin{cases}
 M_k-(A_k-N-2)>1 &\text{if } E=0,\\
 M_k-(A_k-N-2)\le0 &\text{if } E>0.
 \end{cases}
$$

This follows because $0\le G_k<1$ and $E$ is an even integer.
For the same cutoff let $Q(T,R)$ be the triangular energy in section 9.
For all sufficiently large $R$,

$$
 \lfloor Q(T,R)\rfloor=N+\lfloor D_k\rfloor .
$$

Also $Q(T,R_k)-(A_k-M_k)\to0$ for every $R_k\to\infty$ at that fixed
height. Agreement of the two inverse Fourier readings preserves the
same unknown integer. The theorem `schedule_iff` gives the exact remaining
condition for any schedule satisfying the resolution test. Under RH
one still has to prove a positive signed margin on unbounded cutoffs.
The theorem `must_grow` shows that every passing schedule on such cutoffs
escapes each bounded set of indices.

## 11. Prime grid moments and the signed estimate

The [Lean proof](Analysis/ParetoMixedGridMoment.lean) samples rational
sites without using a list of zeros to form the statistic. Put $q=n+1$.
$$
 R_{n,P}(y)=\alpha_n(y)-
 \sum_{2\le l<P}\frac{\Lambda(l)}{\sqrt l} W_n(\log l)\cos(y\log l),
 \qquad B_{n,P}(H)=\sum_{j=0}^{\lceil Hq\rceil}
 \left(\frac{R_{n,P}(j/q)}2\right)^q .
$$
At fixed $H,n$, let $P\to\infty$ and denote the limit by $B_n(H)$.
The limiting rows are nonnegative under RH. Truncated rows may have
either sign, so one isolated cutoff cannot certify the bound.

If a zero of order $m\ge2$ has ordinate $\gamma\in(0,H]$, its nearest
site $y$ satisfies $|y-\gamma|\le1/(2q)$. That term in the limit gives
$$
 B_n(H)\ge(m/2)^q\exp(-q S_n |y-\gamma|^2)\ge e^{-1/4}.
$$
Conversely, under simplicity and RH, the continuous rows decrease
pointwise to values at most one. The open sets where a row is below
$3/2$ form an increasing cover of $[0,H+1]$. Compactness gives a single
index beyond which $B_n(H)\le(Hq+2)(3/4)^q\to0$ at fixed $H$.
This does not require uniform convergence to a discontinuous indicator.

**Open.** Find arbitrarily large $H$ with some $n$ such that
$B_{n,P}(H)\le1/2$ for unbounded $P$. Under RH this implies the
original test for all sufficiently large $k$ at each such $H$.
One can choose $k(H)\ge\lfloor H\rfloor$. The converse above uses
simplicity, so it cannot supply the open estimate.

### A limitation of absolute error estimates (paper calculation)

Consider a signed change of measure
$d\nu(x)=-2x^{-1/2}\cos(\tau\log x)\,dx$ on $x\ge1$ with $\tau>0$.
Its total variation up to $X$ is at most $4(\sqrt X-1)$, even after
multiplication by any function bounded in modulus by one. The change
in the limiting row equals
$$
 -\int_1^\infty x^{-1/2} W_n(\log x)\cos(y\log x)\,d\nu(x)
 =2\int_0^\infty W_n(u)\cos(yu)\cos(\tau u)\,du
 =K_n(y-\tau)+K_n(y+\tau).
$$
The last equality uses evenness and the factor two in section 1.
At $y=\tau$ this tends to one. Thus an error of square-root size can
carry an entire additional unit at a fixed frequency. This continuous
perturbation illustrates the information lost by absolute estimates.
It does not preserve prime support or an Euler product and gives no
logical counterexample to RH or GRH.

## 12. A single finite prime cutoff

The [finite cutoff proof](Analysis/ParetoMixedFiniteCut.lean) removes the
unbounded prime-cutoff quantifier from the hypothesis. Put $q=n+1$ and
$J=\lceil Hq\rceil+1$ for $H\ge0$. Define $C_0(a)=a$ and for $b=a_{r+1}$ set
$$
 C_{r+1}(a)=\frac{b^2 C_r(a)+a^2 C_r(b)}{b^2-a^2}, \qquad 1\le a<b .
$$
Only $C_n=C_n(1)$ is needed. This rational bound is conservative. It takes
absolute values in the recursion only to control the omitted tail.
For $1\le P\le Q$ and every real $y$, without RH,
$$
 |R_{n,Q}(y)-R_{n,P}(y)|\le 32 C_n P^{-1/4},
 \qquad |R_n(y)-R_{n,P}(y)|\le 32 C_n P^{-1/4}.
$$
Indeed $|W_n(u)|\le C_n e^{-|u|}$. For integer $l\ge1$,
$\Lambda(l)l^{-3/2}\le4l^{-5/4}\le32(l^{-1/4}-(l+1)^{-1/4})$.
Sum the telescoping majorant before taking the limit.

Set $P_*=1+\lceil(128 C_n qJ)^4\rceil$. Under RH,
$$
 B_{n,P_*}(H)\le1/4\quad\Longrightarrow\quad
 \forall Q\ge P_*,\quad B_{n,Q}(H)\le1/2 .
$$
To see the issue for odd powers, put $x_j=R_{n,P_*}(j/q)/2$,
$y_j=R_{n,Q}(j/q)/2$, and $\delta=16 C_n P_*^{-1/4}$. Then
$Jq\delta\le1/8$, $|y_j-x_j|\le\delta$ and $x_j\ge-\delta$ by
nonnegativity of the limiting row. Thus $x_j^q\ge-\delta$ and
$x_j^q\le1/4+J\delta\le3/8$. Since $(1-\delta)^q\ge1-q\delta\ge7/8$,
we have $x_j\le1-\delta$. Both readings belong to $[-1,1]$, so the
total increase is at most $Jq\delta$.

Under RH and simplicity the uniform upper bound from section 11 gives
$|R_{n,P_*}(j/q)/2|\le7/8$ eventually for fixed $H$. Thus the finite
test succeeds for all sufficiently large $n$ at each fixed $H$.
The implication from the finite test to all larger cutoffs is independent
of that converse. The remaining open estimate is to obtain a finite
pass at arbitrarily large heights using only arithmetic hypotheses.

### Shape of the residual moment (paper proof)

Assume RH. Fix $H>0$ with neither endpoint of $[0,H]$ a zero ordinate.
Uniformly for $P\ge P_*$, as $q=n+1\to\infty$,
$$
 B_{n,P}(H)=
 \sum_{0<\gamma<H}^{\rm distinct}
 \left(\frac{m_\gamma}{2}\right)^q
 \left(\Theta(q\gamma)+O_H\left(\frac{\log q}{q}\right)\right)
 +O_H\left(q(A_H/q^2)^q\right),\qquad
 \Theta(t)=\sum_{j\in\mathbb Z}e^{-(j-t)^2}
$$
for a constant $A_H$. The error within parentheses is per distinct
ordinate. The constants need not be uniform as $H$ increases.

Choose disjoint intervals of a common radius $0<r<1$ around the finitely
many such ordinates, inside $(0,H)$, so that on each interval all other
ordinates are at distance at least $r$. Outside these intervals every
ordinate is at distance at least $r$ on $[0,H+1/q]$ for large $q$, after
decreasing $r$ if necessary. This uses discreteness on a compact enlargement.
The degree-zero row is bounded on $[0,H+1]$ by continuity. Retaining its
first factor and bounding each other factor by $4/(4+r^2)$ gives an
$O_H(e^{-c_H q})$ bound on all separated terms together for some $c_H>0$.
The finite tail bound adds $O_H(q^{-2})$. Outside the intervals this
proves the last error in the display.

Inside the interval about $\gamma$ write $v=j-q\gamma$. There
$R_{n,P}(j/q)/m_\gamma=K_n(v/q)+O_H(q^{-2})$.
For $|v|\le\log q$, expansion of $\log(1+t)$ gives
$$
 q\log K_n(v/q)=-v^2+O\left(v^2\frac{\log q}{q}+\frac{v^4}{q^2}\right)
$$
by $S_n=q+O(\log q)$. On this range $K_n(v/q)\ge e^{-v^2/q}\ge1/2$
eventually, so the row error adds $O_H(1/q)$ in the exponent. Exponentiate
and sum against $e^{-v^2}$. Gaussian moments up to order four are bounded
uniformly over all translates of the integer lattice by comparison on
unit intervals. This gives the stated error.

For $\log q<|v|\le rq$ use $K_n(v/q)\le e^{-v^2/(8q)}$, by
$\log(1+t)\ge t/2$ on $[0,1]$. When $K_n\ge1/2$ the absolute normalized
power is at most $e^{O_H(1/q)}e^{-v^2/8}$. Otherwise it is at most
$(3/4)^q$ eventually. These tails and the omitted Gaussian lattice
terms are negligible. This proves the expansion including possible
negative truncated rows.

In particular, the two nearest integers already contribute at least
$e^{-1/4}+e^{-1}>1$ to $\Theta$. A single double zero therefore forces
the large-degree moment above one for every sufficiently large prime
cutoff in this range. The calculation identifies the obstruction but
does not exclude it.

### Necessary growth of the grid degree (paper proof)

Suppose $B_{n,P}(H)\le1/2$ for unbounded $P$ with $n,H$ fixed. Let
$R_n$ be the limiting row. Passing to the limit and using nonnegativity
gives $R_n(j/q)\le2$ at all $J$ sites. Under RH each occurrence contributes
at least $e^{-q(y-\gamma)^2}$ at $y$ by section 6. Keeping each occurrence
only at its nearest site gives $2J\ge e^{-1/4}N(H)$. Thus $q\to\infty$
along any such sequence with $H\to\infty$.

For $1<\gamma\le H-1$ put $f(x)=e^{-q(x-\gamma)^2}$. On each mesh
interval the error between the left value and the interval average is at
most the variation there. Summing and using total variation at most two,
$$
 \sum_{j=0}^{\lceil Hq\rceil} f(j/q)
 \ge q\int_0^{\lceil Hq\rceil/q} f(x)\,dx-2
 \ge \sqrt q\int_{-\sqrt q}^{\sqrt q}e^{-v^2}\,dv-2 .
$$
Consequently
$$
 2J\ge (N(H-1)-N(1))
 \left(\sqrt q\int_{-\sqrt q}^{\sqrt q}e^{-v^2}\,dv-2\right).
$$
Using $J\sim Hq$ and $N(H-1)-N(1)\sim H\log H/(2\pi)$ shows that
along every such passing sequence
$$
 \liminf_{H\to\infty}\frac{n+1}{\log^2 H}\ge\frac1{16\pi}.
$$
This is the grid degree $n$. The log-cubed bound in section 6 concerns
the separate signed degree $k$.
