# Three phase moments before the theta average

**Status.** [TwinThetaBeforeAverage.lean](TwinThetaBeforeAverage.lean)
proves the finite comparison, including the geometry, the logarithmic
error estimate, and the conditional implication to unbounded twin primes.
The prime number theorem and explicit-formula applications below are on
paper. The sign of the mixed moment on unbounded windows is open.

## 1. Keep both labels at the same source

Use [TwinThetaGram](TwinThetaGram.md), the
[Compact Orbit discussion of Alpöge–Claude](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/rh-proofs.html#rh-theta),
and [Rubinstein, §9, especially (9.6)–(9.7)](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf).
Put $Q=18480$, fix a prime $d\equiv9239\bmod Q$, and let
$\chi_d$ be the Legendre character. For $I=(X,2X]\cap\mathbb N$ use

$$
u_i=1_{i\text{ prime}},\qquad
v_j=1_{j+2\text{ prime},\ j+2\equiv1\bmod Q,\ \chi_d(j+2)=-1}.
$$

The exact curvature test **weight_test** gives this right row.
Equivalently one can use the three normalized lift surpluses with the
second-scale error from §2 of the earlier note. Write $C=\sum_{i\in I}u_i v_i$.
Here $C$ counts a restricted class of twins. Its positivity for arbitrarily
large windows suffices for ordinary twin infinitude.

For a unit $\tau\bmod B$, compare $-(i+2)\tau$ and $-(j+2)\tau$
**before** summing over sources. For $B$ a multiple of $Q$, coincidence
on the active rows ensures both labels lie in the required progression.
Cancellation of the common unit turns partner equality into $B\mid i-j$.
We use the partner map as a finite operation. Arbitrary auxiliary moduli
below are not asserted to carry every auxiliary CM construction.

Set $x_{ij}=\log(j+2)-\log(i+2)$ and define the unnormalized moment

$$
M_B(t)=\sum_{\substack{i,j\in I\\B\mid i-j}}
u_i v_j\cos(t x_{ij}).
$$

With $t=\gamma'-\gamma$ this cosine is the real part of

$$
\overline{\big(\overline{z_{i+2}(\gamma)}z_{i+2}(\gamma')\big)}
\big(\overline{z_{j+2}(\gamma)}z_{j+2}(\gamma')\big),
\qquad z_n(a)=\exp(ia\log n).
$$

This is the [Anchored Pair Statistics](https://anchored-gue-pair-statistics.dreamymeter1.chatgpt.site/#prime-ordinate-kernel)
phase convention extended to all integer labels. The expression at $2t$
uses the square of that product. It does not require $2t$ to be a zero gap.
Unlike a product of two separate source averages, this operation retains
both the prescribed shift and the sign.

## 2. A fixed pair of ordinates and an absolute error below one count

Fix $t=\gamma'-\gamma$ with $c=\cos(t\log 2)\ne1$. Such a pair exists
by the uniform distribution of $\gamma\log 2/(2\pi)$ modulo one
(see [Ford and Zaharescu, Introduction](https://www.ford126.web.illinois.edu/wwwpapers/fz.pdf)).
Let $X<2B$, $X\le B+H$, and put

$$
\eta=\frac{|t|(3H+2)}X,\quad D=(1-c)^2-\eta^2,\quad
P(x)=(\cos(tx)-c)^2-\eta^2 .
$$

The exact three-moment expression is

$$
S_B=(\tfrac12+c^2-\eta^2)M_B(0)-2c M_B(t)+\tfrac12 M_B(2t)
=D C+\sum_{\substack{i\ne j\\B\mid i-j}}u_i v_j P(x_{ij}).
$$

The final sum here and below is over the indicated window. In Lean,
**three_moments** and **split_mixed** prove the two equalities.
If $i<j$, an unequal surviving label must have $j=i+B$. Thus its
smaller index belongs to $(X,X+H]$, and its larger index to $(X+B,2X]$.
Each first index determines at most one distinct partner. There are at
most $2H$ ordered unequal pairs. Using $\log r\le r-1$ for $r>0$ gives

$$
0\le\log 2-|x_{ij}|\le(3H+2)/X,\qquad
-\eta^2\le P(x_{ij})\le0
$$

by evenness and the Lipschitz constant one of cosine. Consequently

$$
D C-2H\eta^2\le S_B\le D C .
$$

For $(2H+1)\eta^2<(1-c)^2$, the two cases are separated strictly.
If $C=0$ then $S_B\le0$. If $C\ge1$ then $S_B>0$. This is **corner_iff**.
The condition holds eventually for $H=\lfloor X^{3/5}\rfloor$ with
$0\le C-S_B/D=O_t(X^{-1/5})$. The argument also works along
$B=Q2^k$, $X=B+\lfloor B^{3/5}\rfloor$, $H=X-B$.

For the original resolutions $b2^J=q>2X+2$, **strict_details** proves

$$
S_B>0\iff 0<C
\iff \sum_{k<J}(C_{2^{k+1}b}-C_{2^k b})>-C_b
$$

when the displayed cost condition holds. Here $C_b$ is the normalized
coincidence in §3 of the earlier note. The sampling modulus $B$ need
not equal $b$. This is an equivalence for one window. It supplies no
frequency of occurrence of the positive case.

## 3. What GRH actually buys before averaging over auxiliary moduli

Here is a calculation of the signed loss itself. Write $L=\log X$.
Use $H=o(X)$ with $H/(\sqrt X\log^2 X)\to\infty$. Give the multiples
of $Q$ in $(X-H,X)$ equal weight, and denote this average by $\mathbb E_B$.
No average over $\tau$ is taken. With $Y_B=M_B(0)-C$,

$$
\mathbb E_B Y_B \sim \frac{Q}{2\varphi(Q)^2}\frac H{L^2},\qquad
\mathbb E_B S_B
= DC-(\kappa_t+o(1))\frac{H^3}{X^2L^2},
$$

where

$$
\kappa_t=\frac{Qt^2}{\varphi(Q)^2}
\left(\frac92-\frac7{48}\sin^2(t\log2)\right)>0 .
$$

**Derivation.** Each ordered unequal pair contributes at just one modulus
$B=|i-j|$. The two ends can be written $X+a,2X-b$ with $a>0$, $b\ge0$,
$a+b<H$. The required congruence on the difference is automatic once
the lower-prime start is $-1\bmod Q$ and the inert-prime start is also
$-1\bmod Q$. For each orientation the prime and inert-prime variables
are now in independent one-dimensional progressions, subject to this
triangle. No assumption on counts at individual shifts was made.

On either end, after scaling distances by $H$ and counts by $L/H$,
the two measures converge weakly on $[0,1]$ to Lebesgue measure times
$1/\varphi(Q)$ and $1/(2\varphi(Q))$, respectively. Indeed, Dirichlet
GRH gives prime-count error $O_{Q,d}(\sqrt X\log X)$ per fixed reduced
class modulo $Qd$ by the explicit formula and partial summation
(see [Lee, Corollary 1.1, (2)](https://arxiv.org/pdf/2301.13457)).
This is $o(H/L)$ here. The inert row selects half the classes over
$1\bmod Q$ and the shift by two translates endpoints exactly.
The boundary of the triangle has limiting measure zero. Taking product
measures, adding the two orientations, and dividing by the number
$H/Q+O(1)$ of moduli proves the first estimate.

For $u=a/H$, $v=b/H$ one has uniformly on the triangle

$$
\log2-|x_{ij}|=\frac H X (u+v/2)+O(H^2/X^2+1/X).
$$

Thus $P(x_{ij})X^2/(t^2H^2)$ tends uniformly to
$\sin^2(t\log2)(u+v/2)^2-9$. The triangle has area $1/2$ and
$\int_{u+v<1,\ u,v\ge0}(u+v/2)^2\,du\,dv=7/48$.
This proves the second estimate, with $DC$ retained exactly.

**Attempt at the strict inequality.** At $H=\lfloor X^{3/5}\rfloor$ the
mean number of unequal partners diverges and the mean signed loss is
asymptotic to $\kappa_t X^{-1/5}/L^2$. In particular the independent
lower estimate is negative. If the window has no selected twin, this
negative term is the entire mean. Dividing by $D$ and appealing to
integrality then gives the lower bound zero, with no strictness.

More generally one can choose
$H=\lfloor r(X\log X)^{2/3}\rfloor$ with fixed $r>0$. On this scale
$\mathbb E_B S_B=DC-\kappa_t r^3+o(1)$. Choose $r$ so that
$\kappa_t r^3=(1-c)^2/2$. Then the **average** separates the two cases
with a fixed margin. It tends to $-(1-c)^2/2$ on empty windows and is
at least $(1-c)^2/2-o(1)$ on occupied windows. This uses the averaged
loss estimate, not the worst-case cost hypothesis of **corner_iff**.
The independent arithmetic target is to beat the empty-window value by
any fixed positive margin infinitely often.

## 4. A second route using the actual zeros directly

This paper argument works at the original coarse modulus
$B\asymp X/\log^3 X$. In particular it does not require changing the
residue resolution to the end of the window. Assume RH. Use two disjoint
intervals $(X,3X/2]$ and $(3X/2,2X]$, so that each diagonal start belongs
to exactly one interval. Compute the mixed sum separately on each interval
and add. This subdivision preserves the full count $C$.
Write

$$
\sigma=B/(2X+2),\qquad \delta=\sigma/10,\qquad
N=\lceil\log X\rceil,\quad m=8N,\quad A=m/\delta,\quad
T=100A\sigma^{-1/3}.
$$

For an unequal surviving pair within either interval,
$\sigma\le |x_{ij}|\le\log(3/2)$ by the mean-value theorem and the
minimum index separation $B$. We construct a nonnegative zero weight
whose normalized real Fourier sum at all these frequencies is strictly
negative and $o(X^{-2})$ in absolute value.

Put $a_j=2j+1/2$, $P_N(y)=\prod_{0\le k<N}(y+a_k^2)^2$ and

$$
h_0(t)=\left(\frac{\sin(t/(2A))}{t/(2A)}\right)^{2m},\qquad
h(t)=P_N(t^2)h_0(t),\qquad
K_T(x)=\sum_{|\gamma|\le T}h(\gamma)\cos(x\gamma).
$$

The sum is over actual nontrivial zero occurrences, with multiplicity,
and $\operatorname{sinc}(0)=1$. Here $K_T$ is a zero sum, separate
from the unmasked prime kernel of the earlier note.
Let $Z$ be a sum of $2m$ independent uniform variables on
$[-1/(2A),1/(2A)]$. Its characteristic function is $h_0$ and
$|Z|\le\delta$. Angular Fourier support of $h_0$ and of $h$ is thus
contained in $[-\delta,\delta]$.

Apply the [Guinand–Weil formula, Carneiro–Chandee–Milinovich, Lemma 5](https://arxiv.org/pdf/1309.1526)
to $h(t)\cos(xt)$. For each fixed $X$ the test is entire and decays
as $O_X((1+|\Re t|)^{-12N})$ on each fixed horizontal strip.
The two pole evaluations vanish by $a_0=1/2$. The shifted Fourier
support avoids zero and every $\pm\log n$, $n\ge2$, since
$\delta<|x|$ and $|x|+\delta<\log2$ eventually. In the cited Fourier
convention all angular frequencies are divided by $2\pi$.

The [digamma expansion, DLMF 5.7.6](https://dlmf.nist.gov/5.7.E6)
now gives, without truncation,

$$
K_\infty(x)=-\sum_{j\ge N}P_N(-a_j^2)\,
    \mathbb E\exp(-a_j|x+Z|).
$$

Indeed the real part of the $j$th reciprocal in the expansion is
$2a_j/(a_j^2+t^2)$. After polynomial division of $P_N(t^2)$ by
$t^2+a_j^2$, the quotient times $h_0$ integrates to zero against the
oscillation by the support condition. The constant terms vanish for
the same reason. The Fourier integral of $2a_j/(a_j^2+t^2)$ divided
by $2\pi$ is $\exp(-a_j|x|)$. Symmetry of $Z$ handles both signs.
Termwise integration is justified by an integrable majorant: splitting
the partial digamma series at $j\asymp1+|t|$ bounds it uniformly by
$O(\log(2+|t|))$ using the cancellation of the harmonic terms in the tail.

**Quantitative bounds.** The [Riemann–von Mangoldt count](https://arxiv.org/abs/2107.06506) gives a zero
in $[A,1.1A]$ for all large $X$, hence
$K_T(0)\ge A^{4N}(0.9)^{16N}$ by the elementary sinc bound on $[0,0.55]$.
For $j\ge N$, $P_N(-a_j^2)\le(3j)^{4N}$. Since $|x+Z|\ge0.9\sigma$,
bounding $j^{4N}e^{-j\sigma/2}$ by its maximum and summing a geometric
series gives

$$
|K_\infty(x)|\le\frac4{\sigma}
     \left(\frac{24N}{e\sigma}\right)^{4N},\qquad
\frac{|K_\infty(x)|}{K_T(0)}
\le\frac4{\sigma}\left(\frac{24}{80e(0.9)^4}\right)^{4N}
\le\frac4{\sigma}5^{-4N}.
$$

The $j=N$ term alone has size at least
$[4^N(2N)!/2]^2 e^{-(2N+1/2)0.56}> N^{4N}$ eventually:
use $a_N^2-a_k^2\ge4(N-k)(N+k)$, $(2N)!\ge(2N/e)^{2N}$
and $|x+Z|\le0.56$. For $|t|\ge T$,
$h(t)\le2^{18N} A^{16N}|t|^{-12N}$.
A dyadic sum using the same zero count bounds the omitted tail by

$$
O\!\left(T\log T
\left(\frac{2^{18}80^4}{100^{12}}\right)^N N^{4N}\right)
=o(N^{4N}).
$$

The choice of $T$ cancels the powers of $\sigma$ in this last bound.
Consequently the truncated kernel is still strictly negative at each
unequal surviving pair, with normalized magnitude
$O(\sigma^{-1}5^{-4N})=o(X^{-2})$. Here $T=O(\log^5 X)$.

Apply **enclosure** and **positive_iff** on each interval, or simply sum
their two enclosures. With diagonal weight one, the resulting normalized
mixed zero sum lies in $[C-o(1),C]$. Thus positivity is equivalent to a
hit eventually, using only zeros up to polylogarithmic height together
with the arithmetic row masks. The proof has not replaced either prime
mask by a zero-only formula. The sign of the aggregate remains open.
