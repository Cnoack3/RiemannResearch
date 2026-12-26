# Quadratic Selberg tilt, a Fourier bound and a local arithmetic criterion

## Conditional research reduction

Fix $N(T)>0$ and count zero occurrences in $0<\Im\rho\le T$. Write
$m_\rho=\operatorname{ord}_\rho\zeta$. The sum below runs over distinct
roots. Let

$$
G_b(T,y)=\frac{e^{by}}{N(T)}\sum_{\Re\rho\ge 1/2+y/\log T}m_\rho^2 .
$$

[QuadraticSelbergTilt](Analysis/QuadraticSelbergTilt.lean) proves the
exact identity under RH in $y\ge 0$. The value away from zero is zero.
At zero, for every real $b$,

$$
N(T)(G_b(T,0)-1)=\sum_\rho m_\rho(m_\rho-1).
$$

The right side is a nonnegative even integer that never decreases as
$T$ increases. A single double zero costs two forever. The theorem
`quadratic_boundary_cofinal_iff` proves that, under RH, strict excess
below two at arbitrarily large heights is equivalent to simplicity of
every nontrivial zero. This holds for any height-dependent tilt.

### Proof obligations

* **Open input** — RH, used for the support, collision identity and low moments.
* **Open Lean input** — `AnnularPairs.lineLower 0 (3/2)` for the stronger
  bound. Its external source assumes Dirichlet GRH.
* **Proved in Lean from RH** — `QuadraticSelbergWindow.Expansion` via
  `expansion_of_RH`. The explicit infinite series is `mellin_expansion`.
* **Open mathematical input** — `DilationCap residual 0` under RH and GRH.

**Open under RH and GRH.** Obtaining that strict estimate, or proving
the equivalent one-sided dyadic bound below, remains necessary to
finish this approach. Even an $o(N(T))$ bound on the excess would
allow isolated multiple zeros.

## Fourier estimates for the actual quadratic ratio

Both estimates hold under the stated hypotheses uniformly in $b$ at all sufficiently large heights.
The published GRH input is for Dirichlet $L$-functions.

| Bound on $G_b(T,0)$ | Proof and assumptions |
| --- | --- |
| $<1.32068349$ | [RH certificate](Analysis/SelbergTiltGridRH.lean) using RH alone |
| $<1.31542722$ | [Extended certificate](Analysis/SelbergTiltGridBand.lean) using RH and `lineLower 0 (3/2)`. The GRH theorem supplying that line is an external input. |

The second bound uses the lower estimate of Goldston, Gonek, Özlük and
Snyder ([Proc. LMS 80 (2000)](https://doi.org/10.1112/S0024611500012211)),
in the form of [Chirre, Gonçalves and de Laat, (11)](https://arxiv.org/pdf/1810.08843#page=7).
Their Theorem 1 gives the comparison $1.3155+o(1)$ under GRH.

### From the weighted estimate to 48 triangular averages

Let $D=T\log T/(2\pi)$, $h=1/n$, $c=kh$ and
$P(x)=D^{-1}|\sum_{\gamma} T^{ix\gamma}|^2$, counting occurrences.
Use $\operatorname{sinc} v=\sin(v)/v$ with value one at zero.
Writing $d=\gamma-\gamma'$ and expanding the square gives

$$
M_k=\int (h-|x-c|)_+P(x)\,dx
=\frac1D\sum_{\gamma,\gamma'}h^2
\cos(cd\log T)\operatorname{sinc}^2(hd\log T/2).
$$

This is `gridMoment T (1/n) k`. If $F(x,T)$ is the weighted form
factor in the cited paper, the same integral against $N(T)F(x,T)/D$
inserts $4/(4+d^2)$ in the sum. The summands of the difference before
division by $D$ have absolute value at most

$$
h^2 \operatorname{sinc}^2(hd\log T/2)\frac{d^2}{4+d^2}
\le \frac{4}{(4+d^2)\log^2 T}.
$$

At $d=0$ the difference vanishes. The Riemann–von Mangoldt formula
bounds the number of occurrences in each unit interval up to $T$ by
$O(\log T)$. Summing in unit distance shells around each $\gamma$
therefore gives total error $O(N(T)/(D\log T))=o(1)$.

Take $n=98$ and $99\le k\le 146$. The triangles have support in
$[1,3/2]$. On $[1,3/2-\delta]$ equation (11) gives
$F(x,T)\ge3/2-x-o_\delta(1)$ uniformly. On the remainder use
$F\ge0$. First take a lower limit in $T$, using $N(T)/D\to1$,
then let $\delta\downarrow0$. The resulting lower bound is

$$
\liminf_{T\to\infty}M_k
\ \ge\ \int (h-|x-c|)_+(3/2-x)\,dx
=h^2(3/2-k/n)=\frac{3(147-k)}{3n^3}.
$$

The same truncation proves the precise uniform input used in Lean.
Given $\eta>0$, take $0<\delta<\eta$ sufficiently small for (11).
The uniform error is eventually at most $\eta$ on $[1,3/2-\delta]$.
On the omitted interval nonnegativity suffices. Replacing $N(T)$ by
$D$ changes the bounded lower envelope by $o(1)$, so one may start
with $\eta/2$. This is `AnnularPairs.lineLower 0 (3/2)`.

For a fixed real $q$, $\liminf M_k\ge q$ is equivalent to
$\min(M_k,q)\to q$. This proves exactly the input `BandFloor 98`.
[SelbergTiltTransfer](Analysis/SelbergTiltTransfer.lean) proves this
implication from the uniform line in Lean. Its finite estimate bounds
the loss by the form factor at zero divided by $\log^2 T$. It uses
`formFactor_eq_pair_cosSeries`, now public in
[MontgomeryFejerPower](Analysis/MontgomeryFejerPower.lean), and
`exists_formFactor_le_log`. Deriving (11) from GRH in Lean remains open.

### Exact arithmetic and the unequal-ordinate remainder

The [grid proof](Analysis/SelbergTiltGrid.lean) extends
[FZGridCollision](Analysis/FZGridCollision.lean). For integer taps
$u_0,\ldots,u_{m-1}$ let $S=\sum u_i$, and put
$a_k=(2-\mathbf1_{k=0})\sum_{i=0}^{m-1-k}u_i u_{i+k}$.
Expanding the squared modulus of $\sum_j u_j e^{ijvh}$, where
$v=d\log T$ and the first $i$ in the exponent denotes the imaginary unit, gives

$$
\sum_{k=0}^{m-1} a_k M_k
= \frac{S^2}{n^2}\frac{\sum_\rho m_\rho^2}{D}
  + E_{\ne}(T),\qquad E_{\ne}(T)\ge0.
$$

Here RH identifies equal ordinates with equal roots. The full term
$E_{\ne}$ is the sum over unequal ordinates of the same square times
$h^2\operatorname{sinc}^2(hv/2)/D$. The finite inequality
`grid_with_remainder` retains this term.

The low moments have $3n^3 M_k\to w_k$ under RH, with $w_0=3n^2+1$
and $w_k=3k$ for $0<k<n$. For $k\ge n$ use $0\le M_k\le M_0$.
In the extended test, when $n<k<3n/2$ and $a_k<0$, retain the
additional lower bound on $M_k$. These signs give

$$
\begin{aligned}
A&=\sum_{k<n}a_kw_k+w_0\sum_{k\ge n}(a_k)_+,\\
B&=\sum_{n<k<3n/2}3(3n/2-k)(-a_k)_+,\\
\limsup_{T\to\infty}G_b(T,0)&\le (A-B)/(3nS^2).
\end{aligned}
$$

Set $B=0$ in the RH-only test. Both $n$ values are even. The score
in the code is $-A$. The signs of all rounded integer correlations are
included. Numerical search used a logarithmic barrier for a nonnegative
cosine polynomial with nonpositive high coefficients, followed by
spectral factorization and integer rounding. Only the explicit integers
enter the proof. No optimality or numerical feasibility claim is needed.

| $n$ | $m$ | $S$ | $A$ | $B$ used |
| ---: | ---: | ---: | ---: | ---: |
|120|880|10000000000000007|47544605480515736026435060725782153|0|
|98|894|9999999999999996|38855919300018355993186205715070226|182359073936336638662019701348024|


## A finite arithmetic criterion at a fixed ratio of scales

Here is a second way to seek the missing **absolute** saving.
It localizes the average in [SelbergSharp](SELBERG_SHARP.md) to the
interval $[X/2,2X]$ at each scale. [QuadraticSelbergWindow](Analysis/QuadraticSelbergWindow.lean)
uses the hypothesis `Expansion`, discharged under RH by
[QuadraticSelbergExpansion](Analysis/QuadraticSelbergExpansion.lean).

Put $L=\log 2$, $X=2^j$, $Y=\log X$, $j\ge1$ and write $\gamma_E$
for Euler's constant. With Dirichlet convolution define

$$
\begin{aligned}
\Lambda_2(n)&=\Lambda(n)\log n+(\Lambda*\Lambda)(n),\\
w_X(n)&=\max(0,\min(2-X/n,2X/n-1)),\\
R_j&=\frac{\sum_{X/2\le n\le2X} w_X(n)\Lambda_2(n)
 -2XL(Y-\gamma_E+3L/2-1)}{\sqrt X\,Y}.
\end{aligned}
$$

There is an exact three-term formula for the numerator before centering.
If $A(x)=\sum_{1\le n\le x}\Lambda_2(n)(1/n-1/x)$, then

$$
\sum_{X/2\le n\le2X}w_X(n)\Lambda_2(n)
= X\big(2A(2X)-3A(X)+A(X/2)\big).
$$

Indeed the coefficient of $\Lambda_2(n)$ cancels for $n\le X/2$,
equals $2-X/n$ for $X/2<n\le X$ and equals $2X/n-1$ for $X<n\le 2X$.
This cancellation is exact, including at integer endpoints.

**Claim under RH.** Summing once over each distinct zero of both signs gives

$$
R_j=\sum_{\rho} m_\rho(m_\rho-1)
\frac{3-2\sqrt2\cos(\gamma L)}{1/4+\gamma^2}
\cos(j\gamma L)+o(1).
\tag{1}
$$

There is no minimum-spacing or reciprocal derivative hypothesis.

### Mellin calculation

Let $K(t)=2e^{-|t|/2}-e^{|t|/2}$ for $|t|\le L$, zero elsewhere.
This is the autocorrelation of $e^{u/2}\mathbf1_{[0,L]}(u)$.
Write $F(z)=\int_0^L e^{(z+1/2)u}\,du$ and
$W(z)=F(z)F(-z)=\int K(t)e^{zt}\,dt$.
Then $W$ is entire with $W(z)=O((1+|\Im z|)^{-2})$ on fixed vertical
strips. Direct evaluation gives

$$
W(1/2)=L,\quad W'(1/2)=3L^2/2-L,\quad
W(i\gamma)=\frac{3-2\sqrt2\cos(\gamma L)}{1/4+\gamma^2}.
$$

The identity $w_X(n)=\sqrt{X/n}\,K(\log(n/X))$ shows why there is
no separate endpoint term. For $\Re s>1$, differentiating the logarithmic
derivative and squaring the absolutely convergent von Mangoldt series gives
$D(s)=\zeta''(s)/\zeta(s)=\sum\Lambda_2(n)n^{-s}$. Mellin inversion
on $\Re s=2$ gives the weighted sum as

$$
\frac1{2\pi i}\int_{(2)}D(s)X^s W(s-1/2)\,ds .
$$

For $Y>4$ move to $\Re s=1/2+a$, $a=1/Y$. Only $s=1$ is crossed.
The Laurent terms $2/(s-1)^2-2\gamma_E/(s-1)$ give precisely the
subtracted main term. After division the remaining integral is

$$
\frac{ae}{2\pi}\int_{\mathbb R}D(1/2+a+it)W(a+it)e^{itY}\,dt .
\tag{2}
$$

### Uniform tail control

For the classical Hadamard product and zero counting estimates used here
see E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed.,
revised by D. R. Heath-Brown (1986), Chapters II and IX.

We include the uniformity argument because termwise residues at nearly
coincident zeros could introduce uncontrolled simple-pole coefficients.
For integer $|k|\ge 10$ and $k\le t\le k+1$, remove from $\zeta'/\zeta$
all poles $1/(s-\rho)$ with $|\gamma-k|\le 3$, counting multiplicity.
The remainder and its first derivative are $O(\log(2+|k|))$ on
$1/2\le\Re s\le2$ in this box. Indeed, subtract the logarithmic derivative
of the Hadamard product for $\xi$ at $2+ik$. Each remaining paired
difference is $O((1+|\gamma-k|)^{-2})$, as is the differentiated
summand. The unit-interval zero count bounds both sums by
$O(\log(2+|k|))$. The removed terms evaluated at the reference point
satisfy the same bound. The elementary and gamma factors obey it by
Stirling's formula and $\zeta'/\zeta(2+ik)$ is bounded by absolute
convergence. This also gives the decay needed on the horizontal sides
for each fixed $a>0$.

Using $D=(\zeta'/\zeta)'+(\zeta'/\zeta)^2$, Cauchy–Schwarz on the
$O(\log(2+|k|))$ local terms, and
$\int_{\mathbb R}a/(a^2+u^2)\,du=\pi$, we get

$$
a\int_k^{k+1}|D(1/2+a+it)|\,dt\ll \log^2(2+|k|).
$$

Thus the tail of (2) beyond $U\ge 10$ is
$O(\log^2(2+U)/U)$ uniformly in $a$. The proposed zero series has
the same absolute tail bound since the sum of squares of multiplicities
in a unit interval is at most the square of its total count.

### Local poles and the open inequality

Fix a compact interval with endpoints away from the ordinates and isolate
its finitely many distinct zeros in disjoint neighborhoods. At each zero

$$
D(s)W(s-1/2)=
\frac{m_\rho(m_\rho-1)W(i\gamma)}{(s-\rho)^2}
+ O_\rho(|s-\rho|^{-1}).
$$

The local error in (2) is $O_\rho(a\log(1/a))$ and the compact complement
costs $O_U(a)$. Extending each double-pole integral to the full line
costs $O_\rho(a)$. Fourier inversion of $x e^{-ax}\mathbf1_{x>0}$ gives
$\int_{\mathbb R}e^{iuY}(a+iu)^{-2}\,du=2\pi Ye^{-aY}$.
The multiplier $ae/(2\pi)$ therefore leaves coefficient one.
First let $j\to\infty$, then $U\to\infty$. Taking real parts proves
(1) with the stated uniform finite-sum approximation.

Every weight in (1) is nonnegative and $3-2\sqrt2>0$. If a given
root has charge $q=m_\rho(m_\rho-1)W(i\gamma)>0$, choose a finite
approximation containing that root with eventual error below $q/4$.
Simultaneous recurrence on the finite torus gives a fixed $H$ so that
for each sufficiently large $k$ some $1\le r\le H$ makes all the
cosines at $kr$ at least $1/2$. Thus $R_{kr}>q/4$.
This is `forced_reading`.

Consequently, under RH the requested strict boundary estimate is
equivalent to the following finite arithmetic condition, via
`localized_iff_boundary` and (1).

$$
\forall\epsilon>0\ \forall H,J\in\mathbb N\ \exists k>J\
\forall 1\le r\le H,\quad R_{kr}\le\epsilon.
$$

This only requires one common late row of dilations for each tolerance
and row length. If all roots are simple then (1) gives $R_j=o(1)$,
which proves this direction. The missing direction of the research
program is to establish the displayed arithmetic condition independently
of simplicity from RH and GRH. A fixed upper constant for $G_b(T,0)$
or small readings along an arbitrary subsequence do not provide it.

## Formalization of the localized Mellin expansion

[QuadraticSelbergExpansion](Analysis/QuadraticSelbergExpansion.lean)
proves (1) with RH as the only mathematical hypothesis. The Lean proof
uses the actual Dirichlet series and its analytic multiplicities. Its two
main declarations are
`expansion_of_RH` and `mellin_expansion`. The proof of (1) uses
no spacing, GRH, form-factor or simplicity hypothesis.

### Normalizations

Write $Y=\log X$, $a=1/Y$, $s=1/2+a+it$. The function
`dyadicWeight s` is $W(s-1/2)$, with both removable values filled in.
The contour integrand includes $e^{sY}$. The measure on the vertical
line becomes $dt/(2\pi)$, and the normalization is $\sqrt X\,Y$.
`density j t` includes all three factors. Each pole contributes

$$
P_{j,\rho}(t)=
\frac{q_\rho e^{(a+it)Y}}{2\pi Y(a+i(t-\gamma))^2},
\qquad
q_\rho=m_\rho(m_\rho-1)W(i\gamma).
$$

For every finite set $S$ of distinct nontrivial zeros and $Y>2$,
`residual_exact` gives the equality

$$
R_j-\sum_{\rho\in S}q_\rho\cos(\gamma Y)
=\Re\int_{\mathbb R}\Big(d_j(t)-\sum_{\rho\in S}P_{j,\rho}(t)\Big)\,dt ,
$$

where $d_j$ denotes the density just defined.
`remainder_L1` bounds the integral of the **absolute value** of the
difference. For each $\epsilon>0$ this integral is below $\epsilon$
for all sufficiently large finite $S$ in the inclusion order and then
all sufficiently large $j$, where the latter threshold may depend on $S$.
`summable_charge` controls the tail of the cosine sum uniformly in $j$.

### How the formal proof obtains the uniform tail

The following table records the actual proof route. The disk and Cauchy
estimates replace the Hadamard argument in the informal derivation above.

| Step | Lean source and result |
| --- | --- |
| Finite arithmetic identity | [Scales](Analysis/QuadraticSelbergScales.lean) proves `three_scales` and `residual_three_scales` |
| Series and termwise integration | [Series](Analysis/QuadraticSelbergSeries.lean) proves `hasSum_lambdaTwo` and `lambdaTwo_vertical_integral` |
| Window weight | [Mellin](Analysis/QuadraticSelbergMellin.lean), [Main](Analysis/QuadraticSelbergMain.lean) and [Decay](Analysis/QuadraticSelbergDecay.lean) give the transform, its analytic continuation, derivative and strip bound |
| Exact inversion | [Inversion](Analysis/QuadraticSelbergInversion.lean) and [Integral](Analysis/QuadraticSelbergIntegral.lean) give `arithmetic_integral` |
| Pole coefficients | [Poles](Analysis/QuadraticSelbergPoles.lean) and [Main](Analysis/QuadraticSelbergMain.lean) compute the principal parts, including the simple-pole coefficient at one |
| Contour shift | [Growth](Analysis/QuadraticSelbergGrowth.lean), [Rectangle](Analysis/QuadraticSelbergRectangle.lean), [Vertical](Analysis/QuadraticSelbergVertical.lean), [Shift](Analysis/QuadraticSelbergShift.lean) and [Contour](Analysis/QuadraticSelbergContour.lean) give `residual_integral` under RH |
| Individual double poles | [PoleIntegral](Analysis/QuadraticSelbergPoleIntegral.lean) and [Modes](Analysis/QuadraticSelbergModes.lean) give `integral_mode` with the cosine phase |
| Local error | [Local](Analysis/QuadraticSelbergLocal.lean), [Deflation](Analysis/QuadraticSelbergDeflation.lean), [Compact](Analysis/QuadraticSelbergCompact.lean) and [Remainder](Analysis/QuadraticSelbergRemainder.lean) give `compact_error` |
| Uniform tail of the density | [Disk](Analysis/QuadraticSelbergDisk.lean), [Majorant](Analysis/QuadraticSelbergMajorant.lean), [Unit](Analysis/QuadraticSelbergUnit.lean) and [Tail](Analysis/QuadraticSelbergTail.lean) give `density_tail` |
| Absolute convergence and uniform pole tails | [Summability](Analysis/QuadraticSelbergSummability.lean) and [ModeTail](Analysis/QuadraticSelbergModeTail.lean) give `summable_charge` and `mode_tail_uniform` |

On an interval $|t-k|\le1/2$ at high ordinate, the local disk proof
subtracts the zero terms of $\zeta'/\zeta$ first, then differentiates
the analytic remainder on a smaller disk. Writing $B=C\log(|k|+3)$
for a sufficiently large absolute constant, the resulting bound is

$$
a|D(s)|\le B^2+B\sum_{\rho\in S_k}
m_\rho\frac{a}{a^2+(t-\gamma)^2},\qquad
\sum_{\rho\in S_k}m_\rho\le B .
$$

Integrating each Poisson kernel costs at most $\pi$, independently
of $a$. The weight gives an integrable tail after summing over the
unit intervals. For the finite pole sums, the individual norm integral
is $e q_\rho/2$. Summability handles distant zeros while the tails of
each fixed finite group shrink as $j$ increases.

### Sharp threshold

The upper estimate and simultaneous phase return give

$$
\limsup_{j\to\infty}R_j=
\sum_{\rho}q_\rho .
$$

The theorem `peak` gives the eventual upper bound and arbitrarily
late readings within each positive tolerance from below. For every real
$B$, `sharp_threshold` identifies the dilation cap at $B$ with
$\sum_\rho q_\rho\le B$. All the terms are nonnegative, so a proof
at $B=0$ must exclude even one double root.

### A single positive-part mean

[Excess](Analysis/QuadraticSelbergExcess.lean) and
[Expansion](Analysis/QuadraticSelbergExpansion.lean) show under RH that
simplicity is also equivalent to

$$
\forall\epsilon>0,\quad
\exists\text{ arbitrarily large }n\quad
\sum_{0\le j<n}\max(R_j,0)\le\epsilon n .
$$

Lean defines the value at $j=0$ using its convention for division by
zero. The value is zero and the condition is unchanged if the sum starts
at one. To see why the one-sided mean suffices, suppose that for each
$k>N$ at least one reading $R_{kr}$ with $1\le r\le H$
exceeds $\epsilon$. Summing the positive parts over
$N<k<\lfloor n/H\rfloor$ and $1\le r\le H$ counts each index at most $H$
times. Thus every sufficiently long prefix has a positive average bounded
away from zero. The theorem `repeated_forces_mean` gives that conclusion
for a single multiple root. Conversely, simplicity makes every spectral charge zero,
so the expansion gives $R_j\to0$.

The theorem `simple_of_localized` gives the derivative formulation of
simplicity from RH and the arithmetic cap. The latter hypothesis is
**open**. No proof of it from RH and GRH is claimed.

## Separate observation on fixed progressions

This observation is informal. The checked zeta expansion and criterion
above do not invoke any extension to nonprincipal characters.

Under Dirichlet GRH the same contour argument applies to
$L''(s,\chi)/L(s,\chi)$ for each character of a fixed modulus $q$.
The Dirichlet coefficients are $\chi(n)\Lambda_2(n)$. Only the principal
character contributes the pole at one. Its extra Euler factors are
nonzero on $\Re s\ge 1/2$, and its critical zeros are exactly those
of zeta. In summing over characters the arithmetic weight becomes
$\varphi(q)\mathbf1_{n\equiv1\bmod q}$. The spectral coefficients at
all the critical zeros are nonnegative. Conjugate characters pair the
two signs, and a central zero, if present, contributes a constant.

The finite simultaneous return argument therefore retains at least the
entire principal-character excess in this progression. Merely replacing
the original sum by this average cannot reduce the charge of a repeated
zeta zero. This argument concerns this specific use of GRH only.
