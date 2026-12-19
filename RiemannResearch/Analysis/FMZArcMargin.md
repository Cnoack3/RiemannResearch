# A signed minor-arc bound and the missing fixed-gap estimate

This note uses the [Prime Atlas signed test](https://fmz-haar-primes.dreamymeter1.chatgpt.site/#contrast/9).
The original width is $3/25$. The width $19/100$ defines another test.
Lean proves the series bounds directly by a finite sieve on odd multiples and a telescoping tail. The identification with the major-arc integral and the shifted-prime upper sieve below are paper arguments.
See [FMZArcMargin.lean](FMZArcMargin.lean) for the precise Lean statements.

## Normalization and the two margins

Let $L=\log X$, $P(\alpha)=\sum_{X<p\le2X+2}e(p\alpha)$ and let
$B_h$ count pairs of primes in this interval at positive gap $h$.
Set $S=2\prod_{p>2}(1-1/(p-1)^2)$, $g(j)=\prod_{p\mid j,p>2}(p-1)/(p-2)$,
and $b_j=L^2 B_{2j}/(SX)$.
All sums below indexed by $j\ge5$ run over odd integers.
Write $t=\pi w$ and
$
 a=(\sin t/t)^4,\quad
 \ell_j=\frac{(1-9/j^2)\sin^4(tj)}{8t^4 j^2},\qquad
 D=\sum_{j\ge5}\ell_jg(j).
$
The even, continuous, mean-zero filter $f$ has coefficients $a$ at $\pm1$,
$-\ell_j$ at $\pm j$, zero elsewhere. Its series converges absolutely.
Put $J(E)=L^2(2X)^{-1}\int_E f(2\alpha)|P(\alpha)|^2\,d\alpha$.
Orthogonality gives exactly
$
 J(\mathbb T)/S=a b_1-\sum_{j\ge5}\ell_j b_j.
$
For $R=L^A$, $A>0$ fixed, take all reduced fractions of denominator at most
$R$ with radius $R/X$ and denote their union by $\mathfrak A$.
Then $J(\mathfrak A)/S\to a-D$. Indeed [Siegel–Walfisz](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11) and partial summation at
$\alpha=u/q+s/X$ give $LP(\alpha)/X=(\mu(q)/\varphi(q))V_X(s)+O_B(L^{-B})$
for every fixed $B$, uniformly for $q,|s|\le R$.
Here $V_X(s)=\int_1^{2+2/X}e(sy)L/\log(Xy)\,dy$. Its modulus is $O((1+|s|)^{-1})$.
The total scaled arc length is $O(R^3)$, and translating $f$ by $2s/X$
costs $O((R/X)\log X)$ from its coefficient bound. The limiting integral
of $|V_X|^2$ is one by Plancherel. Grouping reduced residues first yields
$\sum_q\mu^2(q)c_q(2j)/\varphi(q)^2=Sg(j)$ by Euler factors.
The corresponding absolute series is $O(j/\varphi(j))$ by the same factors,
so the weighted interchange follows from $j/\varphi(j)\le 2\sqrt j$.
The factor $1/2$ cancels the two Fourier signs.

For the numerical estimate, let $G_n=g(2n+5)/(2n+5)^2$. Multiplicativity gives
$
 \sum_{n\ge0}G_n=\frac{\pi^2}{8}\prod_{p>2}
 (1+1/[p^2(p-2)])-1-2/9.
$
The log of the product beyond 101 is at most
$\sum_{k\ge103,\ k\ {\rm odd}}1/[103k(k-2)]=1/(2\cdot101\cdot103)=d$.
Use $\exp(d)\le(1-d)^{-1}$. This gives a paper proof of the scalar bound. The Lean proof of
**arithmetic_margins** avoids assuming this Euler identity. Starting with
the odd reciprocal-square mass $\pi^2/8$, insert the primes in order.
For a new prime $p$ the extra contribution is $1/(p-2)$ times the old
mass on multiples of $p$. Dividing the indices by $p$ leaves all previous
divisibility tests unchanged and gives an upper bound of $1/p^2$ times
the full old mass. This proves the product upper bound for every finite
odd cutoff. The tail uses the telescoping budget
$1/[206(101+2k)]$. Removing the terms at 1 and 3 gives the required
bound on $\sum G_n$ without any assumption on an infinite product.
For the first 49 terms subtract the savings from replacing the retained
factor $(1-9/j^2)\sin^4(tj)$ by one. All later savings are nonnegative.
With $333/106<\pi<355/113$ this gives

| Width | Lower bound for $a-D$ | Upper bound for $D$ | Upper bound for $a$ |
|---|---:|---:|---:|
| $3/25$ | 0.5197 | 0.38878 | 0.90920 |
| $19/100$ | 0.7365 | 0.04624 | 0.78635 |

The upper bound for $a$ uses $(1-u^2/6+u^4/120)^4$ at $u=333w/106$,
by Taylor's inequality and decreasingness of this polynomial on $0<u<1$.

## Uniform upper sieve on the negative terms

In the notation above, uniformly for $1\le j\le L^3$,
$
 b_j\le (4+o(1))g(j).
$
Here are details of the uniformity. Follow the Selberg square argument
near [(20.27) in Montgomery–Vaughan](https://websites.umich.edu/hlm/math775/ch20.pdf#page=10)
with $h=2j$ and sieve the primes $X<p\le 2X+2$ on $p+h$.
Put $z=X^{1/4}L^{-B}$ with $B$ sufficiently large. Use squarefree
$d\le z$ coprime to $h$. The count at $d$ is
$Y/\varphi(d)+r_d$, $Y=\int_X^{2X+2}du/\log u$.
For $F(d)=\prod_{p\mid d}(p-2)^{-1}$ on this support put
$H_h(z)=\sum_{d\le z}F(d)$, setting $F=0$ off the squarefree coprime support.
The Selberg quadratic form in the weights $\lambda_1=1$ is
$
 \sum_{d,e}\lambda_d\lambda_e/\varphi([d,e])=
 \sum_r F(r)^{-1}\left(\sum_{r\mid d}\lambda_d/\varphi(d)\right)^2
$
with $r$ on the same support. Set the inner sums equal to $\mu(r)F(r)/H_h(z)$
and invert on multiples. This gives main term $Y/H_h(z)$ and
$|\lambda_d|=\varphi(d)F(d)H_{hd}(z/d)/H_h(z)\le1$,
since one may multiply each admissible integer up to $z/d$ coprime to $hd$
by every divisor of $d$. Every prime partner contributes exactly one.

At level $z^2$, the error is bounded by $\sum_q3^{\omega(q)}|r_q|$.
Bombieri–Vinogradov at both endpoints bounds $\sum_q|r_q|$ by $O(XL^{-20})$
after choosing $B$ large, uniformly because the theorem maximizes over
reduced residue classes. By the trivial count $|r_q|\ll X/\varphi(q)$,
$\sum_q9^{\omega(q)}|r_q|\ll XL^9$ over squarefree moduli by the Euler
product and Mertens' bound. Cauchy–Schwarz gives $o(X/L^2)$.

To evaluate $H_h$, write $F=(n\mapsto 1/n)*c_h$.
The local polynomial of $c_h$ is $1-u/p$ for $p\mid h$ and
$(1-u/p)(1+u/(p-2))$ otherwise. Thus $\sum|c_h(n)|n^{1/4}\ll_\epsilon h^\epsilon$,
since the factors away from $h$ have summable deviations and
$\prod_{p\mid h}(1+p^{-3/4})\ll_\epsilon h^\epsilon$.
Also $\sum c_h(n)=1/(Sg(j))$. Summing the harmonic factor gives
$H_h(z)=\log z/(Sg(j))+O_\epsilon(h^\epsilon)$, using
$\log n\ll n^{1/4}$ to bound the error and tail.
Since $g(j)\ll_\epsilon h^\epsilon$, take $\epsilon=1/12$ for uniform
relative error $o(1)$. This proves the assertion.

For $j>L^3$ the trivial bound $b_j\ll L$ suffices because
$\ell_j\ll_w j^{-2}$. In particular
$
 \liminf_{X\to\infty} J(\mathbb T\setminus\mathfrak A)/S
 \ge -a-3D.
$
This gives **$-2.076$** at the original width and **$-0.926$** at the
second width. Both bounds are unconditional. Neither reaches $-0.51$.
A change of width changes the observable.

## The remaining signed estimate

Let $C_X=\sum_{j\ge5}\ell_j b_j$ and $M_X=J(\mathbb T\setminus\mathfrak A)/S$.
The exact limiting comparison is
$
 M_X=a(b_1-1)-(C_X-D)+o(1).
$
Consequently $\limsup M_X\ge-0.51$ along dyadic blocks would force
$\limsup b_1\ge(a-D-0.51)/a>0.0106$ at the original width.
Even the ideal estimate $C_X=D+o(1)$ would still require a positive
fixed-gap lower bound. On the other hand a proof that $M_X=o(1)$
for most translated gaps would allow this particular gap to be exceptional.

Under RH one can replace the prime polynomial by the masked ordinate
polynomial uniformly over the integration set. If the per-site error is
$\delta$, Parseval and Cauchy–Schwarz bound the change in $J$ by
$O_w(L^{3/2}\delta+L^2\delta^2)$, using $\pi(2X+2)\ll X/L$.
By [the cubic recovery theorem](FMZCubicRecovery.lean), at height
$8CN\log N$, $N=2X+2$, the iterates have $\delta\le 2^{-2^k}/4$.
Thus $2^k\ge 2\log_2 L$ already suffices for this transfer.
The degree per site is $O((\log\log X)^{\log_2 3})$ with the least such $k$.
This controls measurement error only. An independent signed lower bound
for the resulting ordinate polynomial remains open.

## A sharper RH transfer for the signed test

In [FMZSignedArcTransfer.lean](FMZSignedArcTransfer.lean), **signed_lags_RH**
handles arbitrary finite signed filters with separate sets of starts for
each lag, and permits subtraction of any common center. Use the full
circle minus the known limiting major term in place of a direct minor
integral. Include every lag with both endpoints in the window.
The norm of the weights is at most $a+D$ since $g(j)\ge1$, so it is
below 1.298 for the original test and below 0.833 for the wider test.
The normalized error is at most
$
 (a+D)\frac{L^2}{SX}\big(2\pi(N)\delta+N\delta^2\big)
 =O_w(L\delta+L^2\delta^2).
$
Thus at the same height $8CN\log N$ it suffices that
$2^k-\log_2 L\to+\infty$, with no rate requirement on this divergence.
In the unsharpened case $k=0$, $H/(X\log^2 X)\to\infty$ suffices
within the reading theorem's range $H\le N^2$.
This gives the same limsup as the signed minor integral because the
major term converges. It does not estimate that limsup independently.
