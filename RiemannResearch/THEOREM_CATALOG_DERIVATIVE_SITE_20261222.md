# The derivative site score and the absolute threshold

**Status, 22 December 2026.** Under RH, with Dirichlet GRH also
allowed, the cofinal fixed-margin bound in
[(5) of the ordinary-prime note](THEOREM_CATALOG_ORDINARY_PRIME_THREE_20261222.md)
remains open. We obtain a direct Lean implication from a slightly
larger threshold, an absolute truncation of the score, a paper
estimate for the **actual** score from mixed moments, and a
quantitative condition on clusters. No simplicity assumption enters.

## Definitions

Put $R=T+\sqrt T+\log^2T$, $L=\log T/(2\pi)$, $N=N(T)$,
$\nu=N/(TL)$ and $h=(TL\nu^2)^{-1/3}/L$. Write
$\rho_i=1/2+i\gamma_i$ under RH. Use all occurrences through $R$
of positive ordinate, with analytic multiplicity. Let

$$
 \eta=\frac{\log^2 T}{12T^{1/6}},\quad
 a_i=\frac{2|\zeta'(\rho_i)|}
 {h(|\zeta''(\rho_i)|+T^{-1/24})},\quad
 D_i=\sum_{\gamma\ {\rm signed}}\mathrm{sinc}^2(\pi L(\gamma-\gamma_i)).
$$

Here $\mathrm{sinc}(u)=\sin(u)/u$ with value one at zero. The sum
for $D_i$ has **no height cutoff**. The signed sum equals the
finite prime expression with both poles and the gamma integral by
the Guinand–Weil formula under RH, as in the previous note. Put
$t=829/1000$, $b_i=(D_i-1)/(1-\eta)$ and

$$
 z_i=\begin{cases}
 0& b_i<1,\\
 1+\tfrac t2(b_i-1)&b_i\ge1 .
 \end{cases}
$$

Let $c_* = 21\pi/20$,
$f(x)=\frac32\int_0^1(1-v^2)\cos(c_*xv)\,dv$,
$F^*(a)=\sup_{|x|\ge a}f(x)^2$. The score in question is

$$
 S(T)=\sum_{0<\gamma_i\le R} F^*(a_i)|z_i|^2 .
$$

## Direct implication and verification scope

[DerivativeSiteScore.lean](Analysis/DerivativeSiteScore.lean) uses
namespace RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.DerivativeSite.

| Declaration | Statement |
|---|---|
| term_summable, self_le | The two-sign Fejér series is summable for $T>1$ and contains the full multiplicity of the selected zero |
| multiple_cost | A multiple zero through $R$ forces $S(T)>2+(829/500)\eta$ when $0<\eta<1$ |
| simple_of_frequent, simple_of_score | Under RH either the relaxed cofinal bound or the requested fixed margin implies simplicity of every nontrivial zero |
| packet_closed, envelope_tail | Exact trigonometric identity and uniform quartic upper bound for the entire envelope |
| sum_tail, small_iff | Finite tail estimate and fixed-margin equivalence under a vanishing mass bound |
| fejer_arithmetic | Arithmetic for the limiting quadratic form on the stated rational inputs |

The code uses the actual Riemann zeta function, its first two
derivatives, and positive zeros with the two signs in the witness.
It needs no linear trace assumptions, prime replacement, or bandwidth
comparison for the simplicity implication. The prime-side identification
of the witness, the analytic estimates and the applications of external
moments below are on paper.

Indeed $D_i\ge m$ at a zero of multiplicity $m$, even after dropping
all other ordinates and the negative reflection. If $m\ge2$, then
$\zeta'(\rho_i)=0$ and $F^*(0)=1$. Thus that zero alone costs at least

$$
 m\left(1+\tfrac t2\left(\frac{m-1}{1-\eta}-1\right)\right)^2
 \ \ge\ 2\left(1+\tfrac t2\frac{\eta}{1-\eta}\right)^2
 \ >\ 2+2t\eta .
$$

Consequently even $S(T)\le2$ at arbitrarily large heights suffices.
This argument does not assert that a bound on $S(T)/N(T)$ excludes
one exceptional double zero.

## An absolute truncation

For $u=c_*x$ the identity $u^3 f(x)=3(\sin u-u\cos u)$ follows by
integrating the derivative of
$\tfrac32[(u^2(1-v^2)+2)\sin(uv)-2uv\cos(uv)]$.
Since $(\sin u-u\cos u)^2\le1+u^2$, for $|x|\ge a\ge1$ we have

$$
 f(x)^2\le\frac{9(1+u^2)}{u^6}
 \le\frac{10}{u^4}\le\frac{10}{81a^4}\le\frac1{8a^4}.
$$

Write $M(T)=\sum_i|z_i|^2$ and let $S_{\le A}$ keep only $a_i\le A$.
For every $A\ge1$,

$$
 0\le S(T)-S_{\le A}(T)\le\frac{M(T)}{8A^4}.                      \tag{1}
$$

Unit zero counts and the inverse-square tail of sinc give
$D_i\ll\log T$ uniformly on the prefix, hence
$M(T)\ll T\log^3 T$. Already this elementary estimate gives an
absolute $o(1)$ tail for $A=T^{1/4}(\log T)^{5/6}$. Below we obtain
$M(T)\le(1/3+o(1))N$, which allows

$$
 A=T^{1/4}(\log T)^{1/3},\qquad S-S_{\le A}=O((\log T)^{-1/3}).
$$

Thus the original fixed-margin bound is equivalent, allowing a smaller
positive margin, to the same bound restricted to

$$
 \frac{|\zeta'(\rho_i)|}{|\zeta''(\rho_i)|+T^{-1/24}}
 \le \tfrac12 h T^{1/4}(\log T)^{1/3}
 \sim\frac{(2\pi)^{4/3}}{2T^{1/12}\log T}.
$$

Multiplicities are retained even on the restricted list.

## Decreasing comparison at all derivative ratios

[DerivativeSiteKernel.lean](Analysis/DerivativeSiteKernel.lean) uses the
same namespace as the score. Set Q(0)=1 and Q(x)=6(x−sin x)/x³ for x>0,
with value 1 on the negative half-line for the total definition.
Theorems `taper_anti` and `packet_le_taper` prove that Q decreases weakly
on the positive axis and bounds the absolute packet there after scaling
by c_* = 21π/20. The common controlling expression is
2x + x cos x − 3 sin x, which is nonnegative for x≥0.

Theorem `envelope_le_taper` gives F*(a) ≤ Q(c_* a)². Theorem
`total_le_taper` gives S(T) ≤ `taperTotal T` with every original
gate, both signs and the analytic multiplicities retained. No zero
hypothesis is used for the comparison. Q(0)²=1 keeps the entire charge
at a tie. The cofinal absolute upper bound remains open for both sums.

The finite inequality `paired_response` keeps unequal nonnegative weights
u and v when comparing two responses p and q with a common value m.
If the two errors after subtracting the linear terms l x and l y are
bounded in absolute value by C, the weighted discrepancy is at most

$$
(u+v)C+\frac{|l|}{2}((u+v)|x+y|+|u-v||x-y|).
$$

The theorem accepts upper bounds for the two absolute deviations. The
midpoint estimates for actual paired zeta derivatives remain on paper.

### Stationary packet values

In [DerivativeSiteKernel.lean](Analysis/DerivativeSiteKernel.lean),
`DerivativeSite.packet_stationary_sq` gives
$(z^4+3z^2+9)\,\mathrm{packet}(x)^2=9$ for $z=c_*x\ne0$ satisfying
$(z^2-3)\sin z+3z\cos z=0$. This is a finite identity without RH.
The stationary point locations, the envelope integral bound and the
cofinal score estimate remain separate obligations.

### Conditional count of close occurrences

For a natural count $N$ and real $S,\eta$, `DerivativeSite.close_count_cap`
gives $N\le30$ from $N(178/693)^2\le S\le 2+(829/500)\eta$ and
$\eta\le1/100$. This comparison from Mixed Research Program paper-251
needs no RH. Applying it to actual occurrences requires both the lower
cost per occurrence and the upper score estimate.

### Isolated sites and the derivative floor

For real $b,M,f\ge0$, $D>0$ and arbitrary real $K,R$,
`DerivativeSite.isolated_floor` gives
$$
\frac{b(K+f)}{2D}\le 1+\frac{(f+bM/3)R}{2}
$$
from $bK\le 2D+b^2 M/3$ and $b\le DR$ (Mixed Research Program paper-279).
For application to a simple site, $D=|\zeta'|$ and $K=|\zeta''|$.
The curvature and deleted-neighbor estimates remain hypotheses.
The finite comparison uses no RH and does not apply at $D=0$.

### Cancellation at a noncentral factor

For complex $v,A$ with $v$ and $v-A$ nonzero, and $n$ a natural number,
`DerivativeSite.geometric_gap` proves
$$
1/(v-A)-\sum_{j<n}(A/v)^j/v=(A/v)^n/(v-A).
$$
If $|A/v|\le 1$, `DerivativeSite.geometric_gap_error` bounds
the difference between the first and last terms by $n/|v|$ in modulus.
These are the finite steps of Mixed Research Program ZS-01 paper-301.
Local reconstruction and cofinal weighted counts remain separate.

## An upper bound for the exact score

Here we use the analytic inputs of [Xu, Sections 2–5](https://arxiv.org/pdf/2611.34546),
including the mixed moment in Corollary 4.4. Under RH we obtain on
paper

$$
 \limsup_{T\to\infty}\frac{M(T)}{N(T)}\le\frac13,\qquad
 \limsup_{T\to\infty}\frac{S(T)}{N(T)}
 \le\frac{6380113363573}{21772800000000}
 =0.293031367741999\ldots.                                      \tag{2}
$$

The previous estimate for the centered prime energy does not
imply (2). The envelope and the actual witness are both kept here.
In particular the bandwidth in $D_i$ must be handled at the endpoint.

### Reaching the Fejér endpoint from below

Use smooth square-weight averages on $X\le\gamma_i\le2X$ as in
Xu, and denote their probability norm by $\|\cdot\|_2$. Write
$\lambda=\log(X/(2\pi))$, $r=\log T/\lambda$ and

$$
 D_s(i)=\sum_{\gamma\ {\rm signed}}
   \mathrm{sinc}^2\left(s\lambda(\gamma-\gamma_i)/2\right)
 \quad(s>0).
$$

Thus $D_i=D_r(i)$. Restrict initially to windows meeting
$[T/\log^4 T,R]$ with $X\le R$. There
$\delta=|r-1|=O(\log\log T/\log T)$ uniformly.
Take fixed $0<e<1/2$ and $\psi=1-e$. The inequality
$|\sin(x+y)|\le|\sin x|+|\sin y|$ followed by the triangle
inequality over the signed occurrences gives

$$
 r\sqrt{D_r}\le\psi\sqrt{D_\psi}+e\sqrt{D_e}+\delta\sqrt{D_\delta}.
$$

At $\delta=0$ omit the last term. At coincident ordinates use
continuity. For $\delta>0$ in these windows we have
$\delta\lambda=|\log(2\pi T/X)|\gg1$ for large $T$.
Thus $D_\delta\ll\log T$ by unit shells and
$\delta^2D_\delta=o(1)$ uniformly.

For fixed $0<s<1$ set $k_s(v)=s^{-1}(1-|v|/s)_+$ and

$$
 J_s(\rho)=\frac1\lambda\sum_{n\le e^{s\lambda}}
   \Lambda(n)n^{-\rho} k_s(\log n/\lambda),\qquad
 Q_s=J_s+1-\frac1{2s}.
$$

By Xu's Lemmas 3.1 and 4.3 with the Fejér kernel,
$D_s=2-2\Re Q_s+O_s(1/\lambda)$ and
$\mathbb E|J_s|^2\to\int_0^s u k_s(u)^2du=1/12$.
Hence $\limsup\|D_s\|_2\ll 1/s$. Taking the $L^4$ norm in
the square-root comparison, the last two terms have combined
norm $O(\sqrt e)+o_e(1)$. Since $\psi/r\le1$ eventually,
squaring and using Hölder gives

$$
 \|(D_r-D_\psi)_+\|_2\ll\sqrt e+o_e(1),\qquad
 \|D_r\|_2\ll1+o_e(1).
$$

This one-sided comparison avoids evaluating a mixed moment at an
inadmissible exponent. All iterated limits here take $T\to\infty$
first. Since $D_r\ge1$ and $0\le z_i\le b_i$, we have

$$
 \|z\|_2\le(1-\eta)^{-1}
 \left(1/\psi-1+2\|J_\psi\|_2+O(\sqrt e)+o_e(1)\right).
$$

This proves the first bound of (2) on the windows as $e\downarrow0$.

### A mollified residual that controls the score

Use a fixed taper $P$ with $P(0)=0$ and $0<\theta<1/2$. Write

$$
 B_X(s)=\sum_{n\le e^{\theta\lambda}}
   \mu(n)n^{-s}P(1-\log n/(\theta\lambda)),\qquad
 Y_i=\zeta'(\rho_i)B_X(\rho_i)/\lambda,\qquad p_i=\sqrt{F^*(a_i)}.
$$

We have $0\le p_i\le1$ and $a_i p_i\le1$ from the quartic estimate.
At **every** site, including ties,

$$
 p_i|Y_i|
 \le\frac{h}{2\lambda}(|\zeta''(\rho_i)|+T^{-1/24})|B_X(\rho_i)|
 \ll T^{-1/3+\theta/2+o(1)}=o(1).
$$

Here we used the elementary absolute mollifier bound and
$\zeta''(1/2+it)\ll T^{o(1)}$ up to height $2R$, from RH,
Lindelöf and Cauchy's formula as in the previous note.
On a site with $b_i\ge1$,

$$
 z_i=1+\frac t2(D_r-2)+O(\eta D_r)
 \le 1-t\Re Q_\psi+\frac t2(D_r-D_\psi)_+
       +O_\psi(\eta D_r+1/\lambda).
$$

Multiplying by $p_i$, inserting $Y_i$ and using the absolute value
of the residual also covers the sites with $z_i=0$. Thus

$$
 \|p z\|_2\le\|1-Y-t Q_\psi\|_2+O(\sqrt e)+o_{\theta,e}(1).       \tag{3}
$$

### Evaluating and optimizing the quadratic form

Use $P(x)=\phi((1-x)/2)$ where, on $[0,1/2]$,

$$
 \phi(u)=\frac{69431}{135000}+\frac{4127u-1894301u^2}{1080000}
          -\frac{829}{1000}u^3+\frac{829}{2000}u^4 .
$$

In particular $\phi(1/2)=0$. Use Xu's Lemmas 2.3 and 4.3 and
Corollary 4.4 at fixed exponents, then let
$(\theta,\psi)\to(1/2,1)$. Integrating over
$[0,1/2]$ unless indicated otherwise, the endpoint data are

$$
 A_0=\tfrac12 \phi(0)+\int \phi=\frac{2795059}{6480000},\qquad
 V=\frac{\phi(0)^2+\int(\phi')^2}{12}=\frac{9734014799279}{117573120000000},
$$

$$
 C=\frac{\phi(0)}8-\tfrac12\int u(1-u)\phi(u)\,du
     =\frac{379089619}{7257600000}.
$$

Here $A_0,V$ are the mean and variance of $Y$, and $C$ is
the real covariance with $Q_\psi$. To see the simplification of
$C$, extend $\phi$ by zero past $1/2$ and integrate Xu's function
$(\phi(0)-\phi(u))/2+\int_0^u \phi-\phi(0)(u+u^2)/2$ against $1-u$ on
$[0,1]$. Interchanging the two integrals gives the formula above.
The limiting mean and variance of $Q_\psi$ are $1/3$ and $1/18$.
The square on the right of (3) therefore gives the coefficient

$$
 (1-A_0-t/3)^2+V+2tC+t^2/18
    =\frac{6380113363573}{21772800000000}.
$$

For this witness and fixed slope $t$, the quartic polynomial is an
exact minimizer over all polynomial tapers with the given endpoint
condition. Indeed, write $b=1-A_0-t/3$. Direct substitution gives

$$
 \phi''(u)=-12b-6t u(1-u),\qquad
 (\phi(0)-\phi'(0))/6=b-t/4 .
$$

For every perturbation $v$ vanishing at $1/2$, integration by parts
cancels the full linear variation. The remaining increase is exactly
$(v(0)/2+\int v)^2+(v(0)^2+\int(v')^2)/12$.
Thus merely adding more taper coefficients to this particular
second-moment calculation cannot make the bound absolute.

To remove the windows use the multiplicative smooth square partition
of the [preceding note](THEOREM_CATALOG_ORDINARY_PRIME_THREE_20261222.md#removing-the-smooth-window-without-bounding-the-count-by-one).
For fixed dilation loss $\xi>0$ choose support in $(1,1+\xi)$.
Centers below $T/\log^4 T$ cost $o(N)$ even for the gate mass,
by $D_i\ll\log T$. For the remaining centers take all contributing
scales and extend the nonnegative sums to full windows. Their total
weighted occurrence count is at most $N((1+\xi)R)$. The normalized
estimates are uniform for fixed window and fixed exponents once the
smallest contributing $X$ tends to infinity. Take $T\to\infty$,
then the exponent limits and $\xi\downarrow0$. This proves (2).

## An absolute test on derivative sublevel counts

A separate route avoids estimating the oscillations of the packet.
Put $H_T(y)=\sum_{a_i\le y}|z_i|^2$, including all repeated copies.
For $A=T^{1/4}(\log T)^{1/3}$ the following **unproved** sufficient
condition needs only a finite interval at each successful height:

$$
 H_T(y)\le\frac{19}{5}y^3\qquad(0\le y\le A).                    \tag{4}
$$

Indeed, $F^*$ is decreasing in the non-strict sense and
$$
 J_*=\int_0^\infty 3y^2 F^*(y)\,dy < 0.5237 .
$$

To prove this bound, for $0\le u=c_*y\le\pi$ the defining cosine
integral is decreasing and positive (its value at $\pi$ is
$3/\pi^2$). On $[\pi,3\pi/2]$ both sine and cosine are nonpositive,
so $|\sin u-u\cos u|\le u$. Beyond $3\pi/2$ use
$9(1+u^2)/u^6<9/\pi^4$. Thus $F^*=f^2$ up to $\pi/c_*$ and
$F^*(y)\le9(1+u^2)/u^6$ thereafter. Integration by parts gives

$$
 \int_0^\pi \frac{(\sin u-u\cos u)^2}{u^4}\,du
 =\frac{\operatorname{Si}(2\pi)-1/\pi}{3}.
$$

Here $\operatorname{Si}(x)=\int_0^x\sin(v)\,dv/v$. The tail
$\pi/2-\operatorname{Si}(2\pi)$ equals
$\int_0^\infty e^{-2\pi s}/(1+s^2)\,ds$. For example, insert the
Laplace representation of $1/(2\pi+v)$ in
$\int_0^\infty \sin v/(2\pi+v)\,dv$ with a positive Abel damping
and then pass to the limit. Bounding $1/(1+s^2)$ below by $1-s^2$ gives

$$
 J_*\le\frac9{c_*^3}\left(\operatorname{Si}(2\pi)
                  +\frac2\pi+\frac1{\pi^3}\right)
 \le\frac9{c_*^3}\left(\frac\pi2+\frac3{2\pi}+\frac5{4\pi^3}\right)
 <0.5237 ,
$$

where the last inequality follows already from $\pi>3.14159$.
By layer cake, (4) bounds $S_{\le A}$ by $(19/5)J_*<1.99006$.
By (1) and (2) one can then take $\varepsilon=1/200$ eventually
on that sequence. This illustrates the scale required of a counting
argument. Condition (4) would itself exclude ties and has not been
deduced from RH or GRH.

## Why the derivative floor matters

Fix $m\ge2$ and $\beta>3/(8(m-1))$. Suppose $m$ occurrences
in the tested prefix lie in an interval of length $T^{-\beta}$.
For each selected occurrence, divide $\zeta$ by the product of the
$m$ selected linear factors in the complex disk of radius $1/\log T$
about that zero. The quotient is holomorphic, including at repeated
zeros. On the boundary all factors have modulus at least
$1/(2\log T)$ eventually, while $\zeta$ is $T^{o(1)}$ by RH.
The maximum modulus principle and differentiation at the center give

$$
 |\zeta'(\rho_i)|\le T^{o(1)}T^{-(m-1)\beta}.
$$

Since $h T^{-1/24}=T^{-3/8+o(1)}$, every selected $a_i=o(1)$.
Also $D_i\ge m-o(1)$ by the small arguments of the selected sinc
terms. When $m=2$ the gap is below $T^{-1/12}$, so
$D_i\ge2-\eta$ by the elementary cosine lower bound. Therefore

$$
 S(T)\ge m\left(1+\frac{829}{2000}(m-2)\right)^2-o(1).
$$

For instance, three occurrences with all separations comparable
to $T^{-1/5}$ would contribute more than six to this score for
large $T$, although their mutual packet terms vanish because
$T^{-1/5}/h\to\infty$. This is a conditional obstruction, not
evidence that such clusters actually occur. A density estimate
such as (2) alone cannot eliminate them.

## Cubic comparison for the small ratios

`DerivativeSite.cubic_budget` in `Analysis/DerivativeSiteKernel.lean` uses
`sum_tail` with $A\ge1$, $\eta\ge0$ and mass at most $829\eta A^4/125$.
If the small charge equals $9J/2+E$ with $J\le4421/10000$ and
$E\le1/100$, it is at most $1.99945$. The tail costs at most
$829\eta/1000$. These bounds imply the required total score inequality
at this height. The analytic packet estimate and signed discrepancy
estimate remain separate inputs. This finite implication does not
produce any passing heights or require RH.

## Finite packet second moment

`DerivativeSite.packet_moment_absorb` in `Analysis/DerivativeSiteKernel.lean`
takes a finite set of labels, nonnegative weights $w_i$, nonnegative
packet values $F_i$ and $F_i x_i^4\le C$ on that set. For every real $R$,
$$
2R\sum_i w_i F_i x_i^2 \le R^2\sum_i w_i F_i + C\sum_i w_i.
$$
The difference is the sum of $w_i F_i(R-x_i^2)^2+w_i(C-F_i x_i^4)$.
One can take $x_i=1+a_i$ in a continuous comparison once the envelope
bound is supplied. The cofinal bound for the continuous score remains open.

## Squared discriminant rescaling

`DerivativeSite.discriminant_rescale` in `Analysis/DerivativeSiteKernel.lean`
assumes real $a,e,q,d$ with $a,e\ge0$, $1/2\le q\le2$,
$a|q-1|\le e$ and $|q^2d^2-a^2|\le e(1+a)$. Then
$|d^2-a^2|\le16e(1+a)$. Factor $q^2-1$ before dividing by
$q^2\ge1/4$. This comparison allows $a=0$ and needs no RH.
It supplies neither the analytic error estimates nor the cofinal score bound.

## Taylor degree for a local count bound

`DerivativeSite.jet_degree_margin` in `Analysis/DerivativeSiteKernel.lean`
takes any natural $m$. Write $51+48m=30n+r$ with $0\le r<30$. Then
$$
60(n+1)=100+95m+(4+m)+2(29-r)\ge 100+95m+(4+m).
$$
This gives the exponent margin in the Taylor comparison without RH.
The analytic estimates on the circles, the root count and the cofinal
integral bound remain separate.

### Clipping the derivative floor

`DerivativeSite.floor_fourth_clip` in `Analysis/DerivativeSiteKernel.lean`
takes nonnegative real $x,y,z$ with $z\le x+y$ and gives
$$
\min(1,z^4)\le16x^4+16\min(1,y).
$$
With $x$ controlling curvature and $y$ the derivative floor, only a
clipped first moment of $y$ is required. The inequality is unconditional.
The moment estimate for actual occurrences and the cofinal bound remain open
in Lean.

### Comparing clipped inverse squares

For real $a,b\ge 1$ and $\delta\ge 0$ with $|a-b|\le\delta b$,
`DerivativeSite.clipped_inverse_square` in `Analysis/DerivativeSiteKernel.lean`
gives $|1/a^2-1/b^2|\le 2\delta$. This is the finite comparison after
clipping both inverse ratios below at one. Estimating the perturbation
for actual zeros and bounding the total charge are separate steps.

### Five shifted values

For a real quartic $q(x)=A+Bx+Cx^2+Dx^3+Ex^4$,
`DerivativeSite.five_shift_rows` in `Analysis/DerivativeSiteKernel.lean`
recovers $A$, $12sB$ and $24s^2C$ from the five values $q(js)$ for
$j=1,2,3,4,5$. The identities hold for every real step, including zero.
Controlling the analytic remainder and the joint distribution of the
shifted values at the actual zeros requires separate estimates.
