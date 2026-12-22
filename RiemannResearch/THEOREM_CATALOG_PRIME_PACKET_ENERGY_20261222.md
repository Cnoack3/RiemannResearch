# The centered prime-power second moment at the critical spacing

**22 December 2026.** The inequality $\mathcal E_T\le 7/4$ at arbitrarily
large heights remains open under RH and Dirichlet GRH. This note gives
the exact expansion, a finite enclosure, and a calculation isolating
the cancellation still needed from the high frequencies. It continues
[the critical triangle](THEOREM_CATALOG_CRITICAL_TRIANGLE_20261222.md).

## Formal results and hypotheses

[PrimePacketEnergy.lean](Analysis/PrimePacketEnergy.lean) is in
RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.

| Declaration | Content |
|---|---|
| sweep_wave, centered_exact | Two integrations of a finite cosine sum give the complete signed-height expansion after removing identical indices |
| limit_exact, cover | Pass to the limit using summable weights and linear trace identities, then retain the adjacent labels with the exact factor four |
| partial_mono, finite_iff | The finite energies increase, so the closed upper bound is equivalent to the same upper bound on every finite prefix |
| complement_exact, upper_enclosure | Exact complementary energy and a quantitative upper bound for the omitted tail with its signed diagonal correction |
| cofinal, at_prescribed_width | The arithmetic upper bound and analytic trace inputs imply the triangular comparison and simplicity of every nontrivial zero |
| strict_four, global_strict_four | An energy strictly below four excludes ties through the given height and suffices cofinally for global simplicity |

The finite algebra is unconditional. The infinite results use **LinearData**.
Its fields record a nonnegative summable weight sequence, the actual prefix
of zero occurrences with weights at least one, and two linear trace limits.
The prime-side functions are defined by the cosine transform, log derivative
of Gamma and von Mangoldt series. The specialization of the Guinand–Weil
formula that supplies these fields under RH is on paper. Lean does not
derive the arithmetic bound from RH or GRH.

Put $L=\log T/(2\pi)$, $D=TL$, $\nu=N(T)/D$, $r=(D\nu^2)^{-1/3}$,
$h=r/L$. The variable $r$ in the code is unfolded, and $h$ is in
ordinate units. The alternative $\tilde h=(1+1/\sqrt{\log T})D^{-1/3}/L$
also works for the sufficient test with a larger width. It has no occurrence
count in its definition. The packet is oscillatory, so an estimate for one
width does not imply the same estimate for the other by monotonicity.

### Normalization

Take $A=21/20$, $p(v)=3(1-4v^2/A^2)_+/(2A)$,
$f(x)=\int p(v)e^{2\pi i vx}dv$ and $F=f^2$. Thus
$\widehat F=p*p$, $\widehat F(0)=6/(5A)=8/7$, $\int\widehat F=1$.
Write $Y=T+\sqrt T$, $\rho=F/\int F$, $V={\bf1}_{[-Y,Y]}*\rho$ and
use the same $W$ as in the linked note,

$$
 W(t)=\frac{V(t)}{\int_{-\sqrt T}^{\sqrt T}\rho}
 \frac{\cosh(\log T)-\cos(2t\log T)}{\cosh(\log T)-1}.
$$

For even $U$ write $S_U(u)$ for the prime expression in the linked note,
implemented by primeLine. With $\widehat g(u)=\int g(t)e^{-2\pi iut}dt$,
the arithmetic question is

$$
 \mathcal E_T=h\int_{\mathbb R}\widehat F(hu)
                \bigl(S_W(u)^2-S_{W^2}(0)\bigr)\,du\le7/4 .        \tag{1}
$$

These transforms are real. The code averages the translations by $+t$ and
$-t$ with density $\tfrac32(1-t^2)$ on $0\le t\le1$. The law of $At/2$
after a uniform sign has density $p$. Two such averages at the origin
with the input $v\mapsto S_W(Av/(2h))^2$ give exactly (1) before subtracting
the diagonal. This implements the Fourier weight without a piecewise
polynomial formula for its convolution.

### Linear input on paper

Under RH enumerate all positive ordinates with multiplicities in order.
Set $x_i=\gamma_i/h$, $w_i=W(\gamma_i)$. The support of $\widehat W$
is contained in $[-A-\log T/\pi,A+\log T/\pi]$. For fixed $T$, the
quartic decay in strips of $F$ follows from
$f(x)=3(\sin z-z\cos z)/z^3$, $z=\pi Ax$, with the removable value at
zero. Convolution with the finite box preserves this decay, and
$W(\pm i/2)=0$. The standard unit-interval zero count
$O(\log(2+|t|))$ includes multiplicities, hence $\sum_i w_i<\infty$.
The normalization gives $W\ge1$ on $[-T,T]$.

Apply [Carneiro and Chirre, Lemma 4, p. 9](https://arxiv.org/pdf/1702.04099#page=9)
to $W(t)\cos(2\pi ut)$ and $W(t)^2$. Combining both signs gives
$S_W(Av/(2h))=2\sum_i w_i\cos(\pi A x_i v)$ and
$S_{W^2}(0)=2\sum_i w_i^2$. The compact Fourier supports make the two
prime sums finite at every frequency. No spacing or multiplicity upper
bound enters the identities.

### What is left after subtracting the diagonal

For any finite prefix of size $n$, and then in the limit,

$$
 E_n=4\sum_{i<j<n} w_i w_j F(x_j-x_i)+
     2\sum_{i,j<n} w_i w_j F(x_i+x_j),\qquad E_n\uparrow\mathcal E_T .
$$

The first sum includes ties. A double zero below $T$ alone forces
$\mathcal E_T\ge4$. Both orientations and both signs are accounted for.
Put $M_n=\sum_{i<n}w_i$, $B_n=2\sum_{i<n}w_i^2$ with limits $M,B$.
Then

$$
 0\le\mathcal E_T-E_n\le 4(M^2-M_n^2)-(B-B_n).                     \tag{2}
$$

This follows by applying positivity also to the complementary kernel
$2-F(x-y)-F(x+y)$. It controls the omitted tail even at a fixed height.
The assumption $\mathcal E_T\le 7/4$ bounds the adjacent packet sum by
$7/16$. The previous threshold theorem gives the desired triangle and
global simplicity on cofinal heights. In fact the direct double-zero
obstruction alone has the larger strict threshold $4$.

## Low frequencies to additive o(1) on paper

The next calculation identifies the sign and size of a part of (1)
using only RH. It leaves a large compensating term to be proved on the
complement. Fix $0<\lambda<1$ and use the elementary cutoff

$$
 \chi_\lambda(s)=(1-|s|/\lambda)_+,\quad
 J(u)=\chi_\lambda(u/L)\widehat F(hu),\quad
 u_n=\log n/(2\pi),\quad b_n=\Lambda(n)/\sqrt n .
$$

Let $g(t)=(\Re(\Gamma'/\Gamma)(1/4+it/2)-\log\pi)/(2\pi)$ and define

$$
 \mathcal L_T=h\int J(u)\{S_W(u)^2-S_{W^2}(0)\}\,du,\qquad
 \mathcal H_T=\mathcal E_T-\mathcal L_T .
$$

A counterterm using prime powers only up to $T^\lambda$ is

$$
 C_T=h\left[
 \frac87\int_{-Y}^Y g(t)^2dt+
 \frac{Y}{\pi^2}\sum_{2\le n\le T^\lambda}\frac{\Lambda(n)^2}{n}J(u_n)
 -\left(\int_{-Y}^Y g(t)dt\right)\left(\int J(u)du\right)
 \right].
$$

Then, for fixed $\lambda$ and either width above,

$$
 \mathcal L_T=C_T+O_\lambda\big(h T^\lambda\log^6 T\big).          \tag{3}
$$

In particular the error is $o(1)$ for $\lambda<1/3$. The leading term
comes from the ordinary prime number theorem. An asymptotic equivalent
alone would lose the absolute accuracy needed in (1).

### Proof of (3)

For the intermediate window $V$ use $S_V$ to denote the **zero sum**
including both signs. It includes the poles when written arithmetically.
Since $\rho(t)\ll(1+|t|)^{-4}$, the relative correction $W/V$ wherever
defined is $1+O(1/T)$ uniformly on the real line. Also $0\le V\le1$,
$V$ has variation at most two, and

$$
 |V(t)-{\bf1}_{[-Y,Y]}(t)|\ll(1+||t|-Y|)^{-3}.
$$

Thus $\sum_\gamma V(\gamma)\ll T\log T$ by the unit zero count,
$S_W-S_V=O(\log T)$ uniformly in frequency, and the diagonal changes
by $O(\log T)$. These bounds are used with an $L^1$ estimate below.

Apply the explicit formula to $V(t)\cos(2\pi ut)$ to get

$$
 S_V(u)=G(u)+P(u)+Q(u),\quad
 G=\widehat{gV},\quad Q(u)=2V(i/2)\cosh(\pi u),
$$
$$
 P(u)=-\frac1{2\pi}\sum_{n\ge2}b_n
       [\widehat V(u-u_n)+\widehat V(u+u_n)].
$$

Here $V(i/2)=O(1)$ by strip decay. The indicator transform gives

$$
 |\widehat V(v)|\ll {\bf1}_{|v|\le A}\min(T,|v|^{-1}).
$$

Stirling's bounds $g(t)=O(\log(2+|t|))$ and
$g'(t)=O((1+|t|)^{-1})$ give
$\|gV\|_1\ll T\log T$ and $\|(gV)'\|_1\ll\log T$.
For the latter bound use $V'=\rho(t+Y)-\rho(t-Y)$ and the decay above.
Consequently $|G(u)|\ll\log T\min(T,|u|^{-1})$.

Only $n\le X=e^{2\pi A}T^\lambda$ can affect $P$ on the support
$I=[-\lambda L,\lambda L]$. On $I$ the $L^1$ norms of $G,P,Q$
are respectively $O(\log^2 T)$, $O_\lambda(T^{\lambda/2}\log^2 T)$
and $O_\lambda(T^{\lambda/2}\log T)$, using
$\sum_{n\le X} b_n\ll\sqrt X\log X$. Also $\|Q\|_{\infty,I}
\ll T^{\lambda/2}$. Since $J$ is uniformly bounded, changing the
window to $V$ and discarding every product containing $Q$ costs
$O_\lambda(T^\lambda\log^4 T)$ before the factor $h$.

Write $k(v)=\min(T,1/|v|)$. For distinct centers $a,b=O(\log T)$,
$\int_I k(u-a)k(u-b)du\ll \log T/|a-b|$, by splitting where one
distance is at least $|a-b|/2$. This controls the $G,P$ cross term
because $u_n\ge u_2>0$. Opposite prime signs cost at most
$O_\lambda(X\log^3 T)$ by the same argument. For equal signs the
off-diagonal estimate follows from

$$
 \sum_{2\le m<n\le X}\frac{b_m b_n}{\log(n/m)}\ll X\log^3 X.
$$

Indeed for $m\le n/2$ bound the denominator below by $\log 2$.
Otherwise $\log(n/m)\ge(n-m)/n$, leaving a harmonic sum in $n-m$.
This is an absolute overlap estimate and uses no separation between
neighboring prime powers beyond distinct integrality.

It remains to compute the diagonal integrals. The functions $J$ are
uniformly bounded and uniformly Lipschitz since $\widehat F=p*p$.
Replacing $J(u)$ by $J(0)$ against $|G(u)|^2$ costs $O(\log^3 T)$
by the bound on $G$, using boundedness of the difference for $|u|>1$.
Replacing $J(u_n+v)$ by $J(u_n)$ against $|\widehat V(v)|^2$ costs
$O(\log T)$ per unweighted center, including the support boundary.
Here $\sum_{n\le X} b_n^2\ll\log^3 X$. Plancherel therefore gives the
terms $J(0)\int g^2 V^2$ and
$(2\pi^2)^{-1}\int V^2\sum b_n^2 J(u_n)$, up to the indicated errors.
In these terms $V^2$ may be replaced by the box with errors
$O(\log^2 T)$ and $O(1)$ in the respective integrals over height.

Finally $\sum_\gamma V(\gamma)^2=\int gV^2+O(1)$ by the explicit
formula at zero. The pole values are bounded and only a fixed finite
set of prime powers occurs since $\widehat{V^2}$ is supported in
$[-2A,2A]$. At these nonzero frequencies the transform is bounded by
the variation of $V^2$ divided by the frequency times $2\pi$.
Replacing $V^2$ by the box in the remaining integral costs $O(\log T)$.
Since $\int J=O(\log T)$, this proves (3).

### The sign obstruction

Stirling gives $\int_{-Y}^Y g^j\sim 2YL^j$ for $j=1,2$.
By the prime number theorem and partial summation,
$\sum_{n\le x}\Lambda(n)^2/n\sim\tfrac12\log^2 x$.
Rescaling $\log n/\log T$ gives the limiting density $\alpha\,d\alpha$
after division by $(\log T)^2$ on $[0,\lambda]$. Since $hL\to0$,

$$
 \frac{\mathcal L_T}{2hYL^2(8/7)}
 \ \longrightarrow\
 1-2\int_0^\lambda(1-\alpha)\chi_\lambda(\alpha)d\alpha
 =1-\lambda+\lambda^2/3.
$$

In particular for $\lambda=1/4$,

$$
 \mathcal L_T=C_T+o(1),\qquad
 \mathcal L_T\sim \frac{37}{21}hYL^2\longrightarrow+\infty .       \tag{4}
$$

At successful heights $0\le\mathcal E_T\le7/4$ forces

$$
 -C_T-o(1)\le\mathcal H_T\le -C_T+7/4+o(1).
$$

The high-frequency integral is signed because it includes its share of
the diagonal subtraction. An estimate saying that this integral is small
in absolute value would contradict (4) at successful heights. A sufficient
remaining task is $\mathcal H_T+C_T\le7/4-\epsilon$ at arbitrarily large
heights for one fixed $\epsilon>0$. An equality at the boundary without
a sign on the error in (3) would not suffice. The argument still lacks a character estimate that
supplies this cancellation under GRH.

## A finite short-gap version on paper

There is a complementary localization in the height variable, still
under RH and with no assumption on ties. Set $R=Y+\log^2 T$ and
$d=T^{-1/12}$. The positive occurrences are in chronological order.
Then for either width,

$$
 0\le \mathcal E_T-
 4\sum_{\substack{i<j,\ \gamma_j\le R\\
                   0\le\gamma_j-\gamma_i\le d}}
 W(\gamma_i)W(\gamma_j) F((\gamma_j-\gamma_i)/h)
 \ll (\log T)^{-2}.                                               \tag{5}
$$

Indeed $W$ is uniformly bounded for large $T$ and
$F(x)\ll\min(1,|x|^{-4})$. For a fixed signed occurrence $t$, the
sum of $W(s)F((t-s)/h)$ over all signed occurrences $s$ is
$O(\log(2+|t|))$. Use the unit zero count within distance one and sum
unit shells with weight $O(k^{-4})$ outside. For $|t|>R$ the outer
weight is $O((|t|-Y)^{-3})$, so the total cost of pairs with at least
one such label is at most a constant times

$$
 \sum_{k\ge\lfloor\log^2 T\rfloor}
 \frac{\log^2(2+Y+k)}{k^3}\ll (\log T)^{-2}.
$$

For the remaining labels the cost per label at distances exceeding
$d$ is $O(h^4d^{-4}\log T)$, by the same shells. The total cost is
$O(T\log^2 T\,h^4d^{-4})=O((\log T)^{-10/3})$. Pairs of opposite
sign have distance bounded below by twice the first positive
ordinate. Thus only the two same-sign copies and two orientations
remain in (5).

In particular a bound of $7/16-\epsilon$ for the **unweighted**
sum of the indicated packet values on an unbounded sequence suffices,
since $0\le W\le1+O(1/T)$. This sum includes every close pair, including
all equal heights. Bounding only the positive gaps would lose precisely
the terms that test simplicity. The restriction to close pairs is a
localization of the outstanding estimate and does not prove it.

## Averaging over the height of entry on paper

Here is a way to seek an upper bound using cumulative counts, despite
the oscillations of $F$. It trades a simultaneous estimate at one height
for estimates on an average. Let $t=\log(T^{1/3}L^{4/3})$ and fix a
sufficiently large starting value $t_0$. Write $T=T(t)$ for the inverse
and $R(t)$ for the cutoff in (5) at that height. Let $a_j\ge t_0$ be
the first time at which $\gamma_j\le R(t)$. For $B>0$ define

$$
 A_B(y)=\frac1B\#\{i<j:a_j\le t_0+B,\quad
                    e^{a_j}(\gamma_j-\gamma_i)\le y\},\qquad
 F_\delta(y)=\sup_{|z-1|\le\delta} F(zy).
$$

Use $0<\delta<1/2$. A sufficient pair of **open** estimates along
one sequence $B\to\infty$, for some fixed $0<a<M<\infty$, is

$$
 \limsup A_B(y)\le(\pi^2/3)y^3\qquad(a\le y\le M),
$$

$$
 \limsup \int_{[e^{-1-B},a)\,\cup\,(M,\infty)}
              F_\delta(y) A_B(y)\frac{dy}{y}\le\frac1{200}
 \qquad\text{for every sufficiently small fixed }\delta>0.
$$

These hypotheses are about the actual occurrences, with multiplicity.
There is no sine-process hypothesis in the implication. To see it,
$h_T^{-1}/e^t\to1$, so after a bounded initial interval one may use
$F_\delta(e^t g)$ as an upper bound for the packet at gap $g$.
For each pair with $e^{a_j}g\ge e^{-1-B}$, change variables $y=e^t g$
and extend the upper limit to infinity. For smaller gaps, including
zero, the time integral costs at most $B$, which is covered by

$$
 \int_{e^{-1-B}}^1 F_\delta(y)\frac{dy}{y}
 \ge\int_{e^{-1-B}}^1(1-y)\frac{dy}{y}\ge B .
$$

Summing gives an upper bound of
$\int_{e^{-1-B}}^\infty F_\delta A_B\,dy/y$ for the time average of
the unweighted packet sum up to $R(t)$, apart from $o(1)$ for the
initial interval. A fixed tied pair alone contributes at least one to
the lower tail in the limit. This is why the lower-tail budget cannot
be inferred just from convergence at fixed positive widths.

On $[a,M]$ use the eventual bound on $A_B(M)$ and reverse Fatou.
Then let $\delta$ decrease to zero, using continuity on this compact
interval. By the two estimates and the parabolic second moment in the
[bandwidth calculation](THEOREM_CATALOG_CRITICAL_TRIANGLE_20261222.md#why-this-bandwidth),
the upper limit of the averages along the sequence is at most

$$
 \frac{\pi^2}{3}\int_0^\infty y^2F(y)\,dy+\frac1{200}
 =\frac{4000}{9261}+\frac1{200}<\frac7{16}.
$$

Hence some fixed strict margin below $7/16$ occurs at arbitrarily
large heights, and (5) implies (1) there. The small numerical margin
requires an absolute estimate on the tails. The argument gives no such
estimate from RH and GRH.
