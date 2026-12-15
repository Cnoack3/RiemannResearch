# Full dyadic GUE₂ with a nonnegative spectral test

The comparison can use a nonnegative weight everywhere and the uncentered
zero sum on the entire region $|\xi|\ge1$. The sharp upper bound for this
power remains open. The estimates and equivalences below use the actual
zeta zeros without assumptions on their real parts, multiplicities or
spacings.

## Normalization

Use the [exact unfolding and covariance](EXACT_ZETA_COVARIANCE.md).
Count every occurrence in $T<\gamma_i\le2T$, set $D=N(2T)-N(T)$,
$x_i=\vartheta(\gamma_i)/\pi$ and $I=(U(T),U(2T)]$ with
$U=\vartheta/\pi$. Put

$$
\begin{aligned}
S_T(\xi)&=\sum_i e^{-2\pi i\xi x_i},&
Z_T(\xi)&=S_T(\xi)-\int_I e^{-2\pi i\xi x}\,dx,\\
R_T&=|S_T|^2/D,& P_T&=|Z_T|^2/D,\qquad F(\xi)=\min(|\xi|,1),\\
t_r(u)&=(r-|u|)_+,&
A_r(\xi)&=\widehat t_r(\xi)=r^2\operatorname{sinc}^2(\pi r\xi).
\end{aligned}
$$

Here $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero. The
factorial statistic is $\mathcal P_T(f)=D^{-1}\sum_{i\ne j} f(x_j-x_i)$.
The exclusion is by label. In particular, $m$ occurrences at one height
contribute $m(m-1)$ ordered pairs at zero gap.

## The sharp comparison still needed

Fix **any one** constant $4<c<16$, for example $c=8$. Write

$$
Q_{c,r}=cA_r-A_{2r}=(c-4\cos^2(\pi r\xi))A_r\ge0.
$$

[The power criterion](Analysis/PositivePowerCriterion.lean)
proves `dyadicGUE2_iff_powerUpper`. For every positive rational $r$,
every $\varepsilon>0$ and every real $L$, there must exist
$B\ge\max(1,L)$ such that for all sufficiently large $T$,

$$
\boxed{
\int_{|\xi|<1} Q_{c,r} P_T\,d\xi+
\int_{1\le|\xi|<B} Q_{c,r} R_T\,d\xi
\le
\int_{|\xi|<B} Q_{c,r} F\,d\xi+\varepsilon.}
$$

Full dyadic GUE₂ is equivalent to this one-sided comparison. The two
integrals on the left are nonnegative. The bound allows them to share the
same right side. It does not require a separate upper comparison on every
subinterval.

### Why the reverse dilation works

Let $\Delta_T(r)$ denote the pair triangle with the original linear scale
minus the sine-model triangle. By the covariance transfer, at each fixed
width the integral of $Q_{c,r}(P_T-F)$ over the line differs from
$c\Delta_T(r)-\Delta_T(2r)$ by $o(1)$.
[ReverseTriangleDilation](Analysis/ReverseTriangleDilation.lean) uses the
unconditional quadratic upper envelope and the quartic lower envelope.
Assume for this paragraph the proposed upper comparison. For each fixed
integer $n\ge0$, the two directions of iteration yield

$$
\begin{aligned}
\limsup_{T\to\infty}\Delta_T(r)
  &\le (4/c)^n C(r+r^2),\\
\limsup_{T\to\infty}(-\Delta_T(r))
  &\le (c/16)^n\pi^2 r^4/18 .
\end{aligned}
$$

The upper estimate uses widths up to $2^n r$. The lower estimate goes down
to $2^{-n}r$. Each iteration uses finitely many fixed widths, so there is
no exchange of a uniform height limit with the iteration. Both factors
are $1/2$ at $c=8$. Letting $n$ grow forces the full triangle law.
[PositiveSpectralDilation](Analysis/PositiveSpectralDilation.lean)
proves the transfer and the exact trigonometric factorization.

### A single bound for every integer cutoff

Write $Y_T(c,r,B)$ for the left side of the boxed inequality and
$G(r)=\int_{\mathbb R} t_r(x)(1-\operatorname{sinc}^2(\pi x))\,dx$.
[IntegerPowerTests](Analysis/IntegerPowerTests.lean) proves that one may
use the same right side for every integer $n\ge1$,

$
M_c(r)=c(r+G(r)-r^2)-(2r+G(2r)-4r^2)
      =\int_{\mathbb R} Q_{c,r}F\,d\xi.
$

More precisely, full dyadic GUE₂ is equivalent to

$
\forall r\in\mathbb Q_{>0},\ \forall n\in\mathbb N_{\ge1},\
\forall\varepsilon>0,\ \exists T_0,\ \forall T\ge T_0,
\qquad Y_T(c,r,n)\le M_c(r)+\varepsilon .
$

For necessity, increase the upper cutoff in the nonnegative integral
until the retained comparison applies. For sufficiency, choose an integer
so large that the omitted model integral is smaller than half the
tolerance.

**An unconditional range.** [SmallWidthPower](Analysis/SmallWidthPower.lean)
proves $Y_T(8,r,B)\le K B r^2$ with one constant and one height threshold
for all $B\ge1$. Since $M_8(r)\ge 2r$ for $0\le r\le1/2$, there exists
$\delta>0$ such that for every sufficiently large $T$,

$
0\le r,\quad 1\le B,\quad Br\le\delta
\quad\Longrightarrow\quad
Y_T(8,r,B)\le \tfrac12 M_8(r).
$

This includes cutoffs above one and allows $B$ to grow as $r$ shrinks.
The comparison here uses the full model integral. It leaves open the
range of arbitrarily large cutoffs at each fixed positive width.
The proof supplies an existential constant, with no numerical value for
$\delta$.

## Unconditional control above the plateau threshold

[Raw power](Analysis/UnfoldedRawSpectrum.lean) separates exactly the
self-pairs and keeps the distinct-label cosine sum,

$$
R_T(\xi)=1+\frac{1}{D}\sum_{i\ne j}
 \cos(2\pi\xi(x_j-x_i)).
$$

For $|\xi|\ge B\ge1$ the reference amplitude is at most $1/(\pi|\xi|)$.
Write $V=aA_r+bA_{2r}$. The [integrated replacement](Analysis/RetainedBandEstimate.lean)
gives, on any measurable $s\subseteq\{|\xi|\ge B\}$,

$$
\int_s |V(P_T-F)-V(R_T-1)|\,d\xi
  \le \frac{K(|a|+|b|)}{B^2\sqrt D}.
$$

The constant and height threshold work simultaneously for all $r\ge0$,
coefficients, cutoffs and subsets. The [retained integral](Analysis/HighBandPairCriterion.lean)
uses $P_T-F$ below one and $R_T-1$ on $1\le|\xi|<B$. Its difference from
the full centered integral is bounded in absolute value by
$K'(|a|+|b|)(B^{-1}+D^{-1/2})$. This applies both to the new weight and
to the original signed test $W_r=A_{2r}-\tfrac32 A_r$.

A second unconditional bound is local in frequency.
[Translation](Analysis/TranslatedTentPower.lean) gives

$$
\int_{\mathbb R} A_r(\xi-u)R_T(\xi)\,d\xi
=r+\mathcal P_T(t_r(x)\cos(2\pi ux))
\le r+\mathcal P_T(t_r).
$$

It follows that $\int_u^{u+1}R_T\le C$ uniformly in $u$ for every
sufficiently large $T$. On any subset of one such interval with $|\xi|\ge B$,
[the absolute error](Analysis/SpectralUnitBands.lean)
$\int_s |V(P_T-F)|$ is at most $C'(|a|+|b|)/B^2$.
The entire exterior still has the $O(1/B)$ absolute bound.

## What a band entirely above one can detect

For $1\le A\le B$ define

$$
\begin{aligned}
H_T(r;A,B)&=\int_{A\le|\xi|<B} W_r(\xi)(P_T(\xi)-1)\,d\xi,\\
J_T(r)&=\mathcal P_T(t_{2r}-\tfrac32t_r),\\
N_T(s)&=\mathcal P_T(\mathbf 1_{[-s,s]}),\qquad E_T=N_T(0).
\end{aligned}
$$

All of the following estimates hold for all sufficiently large $T$ with
one height threshold for **all** widths $r\ge0$ and endpoints $1\le A\le B$.
[The inner bound](Analysis/HighBandClosePairs.lean) uses a tent of width
$1/(2A)$ and gives $\int_{|\xi|<A}|W_r(P_T-F)|\le K A r^2$.
Combining it with the exterior bound and the finite-interval covariance
terms gives the [uniform estimate](Analysis/ReciprocalFrequencyBands.lean)

$$
\boxed{\left|H_T(r;A,B)-J_T(r)\right|\le K'(Ar^2+B^{-1}).}
$$

The physical comparison has explicit constants,

$$
\frac r2 N_T(r)\ \le\ J_T(r)\ \le\
r N_T(2r)-\frac r2 E_T .
$$

Indeed the physical weight is $(r+|x|)/2$ for $|x|\le r$,
$2r-|x|$ on $r<|x|\le2r$, and zero outside. In particular the upper
bound counts a tie with its exact coefficient $r/2$.

### Which limit comes first

* **Fix the height.** Finiteness lets one resolve the distinct positions.
  With $A=1$ and $B=r^{-2}$, the [tie theorem](Analysis/HighBandTies.lean)
  gives $\lim_{r\downarrow0}2H_T(r;1,r^{-2})/r=E_T$ for every sufficiently
  large fixed $T$. There is no uniform lower bound assumed for a positive
  gap. The condition `HighTieUpper` allows the width to depend on $T$ and
  is equivalent to $E_T\to0$.
* **Fix the test.** For every $\varepsilon>0$ and every $L$, ask for
  a positive rational $r$ and finite $B\ge A\ge\max(1,L)$ with
  $Ar\le\varepsilon$, $1/B\le\varepsilon r$, such that
  $H_T(r;A,B)\le\varepsilon r$ for all sufficiently large $T$.
  This is `FarBandUpper`. The three choices are made before taking the
  height limit.

By `farBandUpper_iff`, the second condition is exactly

$$
\forall\eta>0,\ \exists d>0,\ \exists T_0,\ \forall T\ge T_0,
\qquad N_T(d)\le\eta.
$$

In one direction use the lower bound for $J_T$ and divide by $r$.
In the other, take $2r\le d$ and make both $Ar$ and $1/(Br)$ small.
This detects concentration from positive gaps tending to zero as well as
exact ties. The fixed-height limit alone cannot justify the fixed-test
condition.

Finally, `dyadicGUE2_iff_pcc_farBandUpper` proves that full dyadic GUE₂
is equivalent to positive-gap PCC together with this fixed-band condition.
The necessity uses the full spectral upper comparison and the absolute
inner and outer bounds. Sufficiency uses $E_T\le N_T(d)$.
Neither the positive-gap law nor the required smallness of $N_T(d)$ is
established here. The nonnegative power inequality at the start of this
guide would settle both.
