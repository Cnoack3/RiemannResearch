# Dyadic loss for the actual zeta zeros under RH

The [dyadic reduction](FZDyadicFejer.md) asks for a lower bound on
$Q_T(r)=4H_T(r/2)-H_T(r)$ for every fixed $r\ge1$. The endpoint
$r=1$ follows from RH. For larger radii the estimates below give
partial lower bounds. The required assertion for all $r>1$ remains open.

Write $L=\log T$, $D=TL/(2\pi)$, $v_{ij}=L(\gamma_i-\gamma_j)$
and $S(u)=\sin(\pi u)/(\pi u)$ with $S(0)=1$. Each index ranges
over all occurrences of a zero with $0<\gamma_i\le T$. Define

$$
U_T(x)=\frac2D\left|\sum_i e^{ixL\gamma_i}\right|^2,\qquad
H_T(r)=\frac{r^2}{D}\sum_{i,j} S(rv_{ij}/(2\pi))^2
      =\int_0^r(r-x)U_T(x)\,dx.
$$

The kernel for $Q_T(r)$ is $16\sin^4(rv/4)/v^2$ for $v\ne0$, and
zero at $v=0$. This cancels equal ordinates even for distinct copies.
All the bounds below use RH alone as a mathematical hypothesis on the
zeros. No simplicity or random-matrix law enters.

## The lower triangular integral

Fix $0<b<r<1$ and $\eta>0$. Put

$$
a=L^{-2},\quad w=(4T^r L)^{-1},\quad y_n=(\log n)/L,\qquad
J(z)=\int_{-z}^z S(t)^2\,dt .
$$

For $2\le n\le T^b$ the intervals $[y_n-w,y_n+w]$ eventually lie in
$[a,r]$. Throughout each interval $|e^{Lx}-n|<1/2$, so the intervals
are disjoint. Whenever $\Lambda(n)\ne0$, $n$ must be the nearest
prime power. The real-base Landau theorem of
[Ford, Meng and Zaharescu, Lemma 1](https://arxiv.org/abs/1511.06814)
is available in the repository as `fmzRealLandauFormula_unconditional`.
Freezing the exponential weight in the reverse direction gives the
following inequality on the cell, with $A(x)=\sum_i e^{ixL\gamma_i}$,

$$
R_n(x)=\frac{\Lambda(n)}{2\pi\sqrt n}
   \left|\int_0^T e^{it(Lx-\log n)}\,dt\right|
 \le |A(x)|+E,\qquad E=C T^{r/2}L^2 .
$$

The sign convention in the phase does not affect its norm. In
particular $E^2/D\to0$ for fixed $r<1$. The cell integral is exact,

$$
\int_{y_n-w}^{y_n+w}(b-y_n)R_n(x)^2\,dx
   =D J(Dw)(b-y_n)\frac{\Lambda(n)^2}{nL^2}.
$$

Let $B_T$ denote the sum of the coefficients on the right after
removing $D J(Dw)$. The repository's weighted Mangoldt-square estimate
gives $B_T\to b^3/6$. Use $0\le b-y_n\le r-x\le1$ on each cell,
square the Landau estimate with slack $\eta$, and sum to obtain

$$
2J(Dw)B_T \le (1+\eta)\int_a^r(r-x)U_T(x)\,dx
  +2(r-a)(1+1/\eta) E^2/D.
$$

For the central interval let $F$ denote the flat reference amplitude,
$|F(x)|^2=D^2 S(Dx)^2$, and
$Z_T=D^{-1}\int_{-a}^a|A(x)-F(x)|^2\,dx$. The existing central residual
estimate gives $Z_T\to0$. Squaring $|F|\le |A|+|A-F|$ gives

$$
J(Da)\le(1+\eta)\int_0^a U_T(x)\,dx+(1+1/\eta)Z_T .
$$

Both $Da$ and $Dw$ diverge, and $J(z)\to1$ by Fourier inversion.
Use the exact decomposition

$$
H_T(r)=H_T(a)+(r-a)\int_0^a U_T(x)\,dx+\int_a^r(r-x)U_T(x)\,dx .
$$

Discard only $H_T(a)\ge0$. The resulting lower limit for
$(1+\eta)H_T(r)$ is at least $r+b^3/3$. Take $b\uparrow r$ and
$\eta\downarrow0$. Together with the existing upper bound this gives
$H_T(r)\to r+r^3/3$ for $0<r<1$.

## The exact endpoint and a chord bound

Convexity and $Q_T(2)\ge0$ imply
$H'_T(1)\le H_T(2)-H_T(1)\le3H_T(1)$. Consequently

$$
(1-3(1-t))H_T(1)\le H_T(t)\le H_T(1),\qquad 0<t<1 .
$$

Take the height limit first and then let $t\uparrow1$. This gives
$H_T(1)\to 4/3$ and **$Q_T(1)\to5/6$**. No uniform error at the
boundary of the Landau range is needed.

For $1\le r\le2$, interpolation between $1$ and $2$ gives
$H_T(r)\le (3r-2)H_T(1)-(r-1)Q_T(2)$. Hence

$$
\liminf_{T\to\infty}\big[Q_T(r)-(r-1)Q_T(2)\big]\ge (2-r)^2(r+4)/6 .
$$

## A strictly positive floor up to radius four

Let $r=4c$ and take $0<h$ with $2h\le c\le1-2h$. Define

$$
\Delta_T=H_T(c+2h)-2H_T(c+h)+2H_T(c-h)-H_T(c-2h).
$$

Every argument is in $[0,1]$, so $\Delta_T\to4h^3$ by the cubic
formula. Write $W_h(v)=h^2 S(hv/(2\pi))^2$. The summand of
$\Delta_T$ before division by $D$ is exactly

$$
-4\sin(cv)\sin(hv)W_h(v).
$$

Apply $4\delta^3 z\le3\delta^4+z^4$ to
$z=-\sin(cv)\sin(hv)$ and use $0\le v^2W_h(v)\le4$. The resulting
inequality also holds at $v=0$ by direct substitution. Summing gives

$$
Q_T(4c)\ge4\delta^3\Delta_T-12\delta^4 H_T(h).
$$

The limiting right side is maximized at
$\delta=h^2/(1+h^2/3)$. Thus for $0<r<4$ one can take
$h=\min(r,4-r)/8$ to get

$$
\liminf_{T\to\infty}Q_T(r)\ge\frac{4h^9}{(1+h^2/3)^3}>0.
$$

At $r=2$ this gives $27/1882384$. Substitution into the chord gives
the following explicit improvement on the entire first interval,

$$
\liminf_{T\to\infty} Q_T(r)\ge
\frac{(2-r)^2(r+4)}6+(r-1)\frac{27}{1882384},\quad 1\le r\le2 .
$$

`dyadic_first_interval` checks both the constant and the substitution.
The required value is $1-(2-r)_+^3/6$, in particular $1$ at $r=2$.
The bounds leave a quantitative gap above one. For $r\ge4$ the symmetric
third difference no longer fits in $[0,1]$.

## Verification map

* [Reverse Landau estimate](../Analysis/FZCappedResonance.lean)
  and [disjoint intervals](../Analysis/FZResonanceCells.lean)
* [Integrated lower estimates](../Analysis/FZTentLower.lean)
* [Exact endpoint and chord bound](../Analysis/FZDyadicEndpoint.lean)
* [Third difference and positive floor](../Analysis/FZDyadicInterior.lean)

The endpoint equivalence removes only $r=1$ from the open hypothesis
in the conditional proof of positive-gap pair correlation.
