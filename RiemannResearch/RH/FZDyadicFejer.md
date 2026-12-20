# A one-sided test for positive-gap pair correlation

The result is conditional. Under RH, a lower estimate on a single family
of nonnegative gap weights implies positive-gap PCC. The November estimates
give an upper estimate on the same statistic. A Fourier example below
distinguishes the directions even if the predicted spectrum holds through
frequency two.

## The exact test

Write $L=\log T$, $D=TL/(2\pi)$, $u_{ij}=L(\gamma_i-\gamma_j)/(2\pi)$ and
$S(u)=\sin(\pi u)/(\pi u)$, extended at zero. Index every occurrence
with $0<\gamma_i\le T$, including multiplicities. Put

$$
H_T(r)=\frac{r^2}{D}\sum_{i,j} S(ru_{ij})^2,\qquad
M(r)=\begin{cases}r+r^3/3&0<r<1,\\r^2+1/3&r\ge1.\end{cases}
$$

With $U_T(x)=|\sum_j e^{ixL\gamma_j}|^2/D$, the exact triangular identity
is $H_T(r)=2\int_0^r(r-x)U_T(x)\,dx$. The change under doubling is

$$
\begin{aligned}
Q_T(r)&=4H_T(r/2)-H_T(r)\\
&=\frac{2r^2}{D}\sum_{u_{ij}>0} S(ru_{ij}/2)^2\sin^2(\pi ru_{ij}/2).
\end{aligned}
$$

The double-angle identity gives the equality. The second line combines
the two orientations. Every tie contributes zero, including ties between
different copies. The Lean identity uses both orientations.

**Open estimate.** For every fixed $r\ge1$, prove

$$
\liminf_{T\to\infty} Q_T(r)\ \ge\
4M(r/2)-M(r)=1-\frac{(2-r)_+^3}{6}.
$$

In particular the threshold is exactly one at every $r\ge2$. No error
uniform in $r$ is needed.

## Why a lower estimate suffices

Set $E_T=H_T-M$. The estimate says
$E_T(r)\le4E_T(r/2)+o(1)$ for each fixed $r\ge1$.
The repository's subunit RH bound gives $\limsup E_T(r)\le0$
below one. Finitely many halvings give the same upper estimate everywhere.

Conversely, positivity and the indexed diagonal give
$H_T(s)\ge s^2N(T)/D$ and $M(s)\le s^2+1/3$. For $r\ge1/2$ iterate
upwards to $2^nr$ at each **fixed** $n$. First pass to the height limit
to get $\liminf E_T(r)\ge-4^{-n}/3$, then let $n$ tend to infinity.
This establishes convergence for every $r\ge1/2$. In particular no
simplicity or pair correlation hypothesis was used to value the diagonal.

The slopes of $H_T$ are cumulative masses of $2U_T$. Taking secants
bounds the mass on $[a,b]$ by $2(b-a)+7d+o(1)$ when $0<d\le1/4$,
$a\ge1-d$ and $b\ge1$. Take $a=1-d,b=1$ for the left endpoint
estimate, and fixed $1\le a<b$ for the high-frequency bound.
The existing filtered-window and positive-gap theorems complete the
conditional deduction, with uniformity on every compact interval of
positive gap widths as in [GLSS, §4](https://arxiv.org/pdf/2503.15449).

## How the November estimates enter

The following two external inputs are left explicit in Lean.

* [Montgomery](https://public.websites.umich.edu/~hlm/paircor1.pdf) with
  the endpoint estimate in [BGSTB, Theorem 1](https://arxiv.org/pdf/2306.04799)
  gives $2\int_0^1(r-x)F_T(x)\,dx=2r-2/3+o(1)$ under RH. Here $F_T$
  includes the Cauchy weight $4/(4+(\gamma_i-\gamma_j)^2)$. The spike
  contributes $r$, since $2L\int_0^1 (r-x)e^{-2Lx}\,dx=r+O_r(1/L)$.
  The ramp contributes $r-2/3$.
* Use $F_T(x)\ge3/2-(1-A)x-o(1)$ uniformly on $[1,B]$. The general
  calculation covers both [Aquila, Theorem 2](https://hexagonmath.org/pdf/2611.01021v1)
  and [Rezvanian and Shah Hosseini, v2, Theorem 1.2(i)](https://hexagonmath.org/pdf/2611.01245v2).
  The latter preprint reports $A=44548373832351069542440/10^{27}$
  and $B=500000/499973$. No numerical certificate from either preprint
  is assumed to have been kernel checked.

The squared-sinc test is nonnegative. Inserting the Cauchy weight
can only decrease $H_T$, so $H_T(r)\ge2\int_0^r(r-x)F_T(x)\,dx$.
Integrating the lower line on $[1,r]$ and using the subunit estimate
at $r/2$ gives, for $1\le r\le B$ and $r<2$,

$$
\limsup_T \big(Q_T(r)-4M(r/2)+M(r)\big)
\le (1/2-A)(r-1)^2+(1-A)(r-1)^3/3 .
$$

The improvement over the classical line $A=0$ is exactly
$A((r-1)^2+(r-1)^3/3)$. At the second preprint's endpoint the right
side is below $1.459\cdot 10^{-9}$. This is an **upper** bound.
It gives no matching lower estimate for $Q_T$.

## An explicit obstruction at radius three

A Fourier example isolates the limitation of the two-point data. On the
physical and frequency sides keep the unit atoms unchanged. Modify the
continuous parts by

$$
\begin{aligned}
g(u)&=1-S(u)^2+\cos(6\pi u)\big(S(u)^2-S(u/2)^2\big),\\
K(x)&=(1-|x|)_+-4(1/2-|x|)_+,\\
C(x)&=(K(x+3)+K(x-3))/2,\\
f(x)&=\min(|x|,1)+C(x).
\end{aligned}
$$

The correction to $g$ is integrable and its ordinary cosine transform
with frequency $2\pi x$ is $C$. In particular these are compatible
two-point profiles. The identity $S(u)=S(u/2)\cos(\pi u/2)$ gives
$g(u)\ge1-S(u/2)^2\ge0$. Also $K\ge-1$, and $C=0$ on $[-2,2]$,
so $f\ge0$. The frequency density agrees with the prediction throughout
the region of every November lower estimate above. Nevertheless
$g(1)=1-4/\pi^2$, and by continuity some interval of positive gaps has a
different mass. Moreover $f(3)=1/2$.

The effect on $H(r)$ is $J(r)=2\int_0^r(r-x)C(x)\,dx$. We have
$J(3/2)=0$ and

$$
J(3)=\int_0^1 t(1-t)\,dt-4\int_0^{1/2} t(1/2-t)\,dt=1/12 .
$$

Thus the profile gives $Q(3)=11/12$ in place of one. This example
excludes a deduction from the limiting low-band data, the stated
one-sided improvements, Fourier duality and nonnegativity alone.
It is not a construction of zeta zeros or a claim of point-process
realizability. Further arithmetic information can still force the
desired bound for zeta.

## Lean declarations

* [FZDyadicFejer](../Analysis/FZDyadicFejer.lean) contains
  `dyadicLoss_eq`, `dyadic_tent_upper` and `dyadic_tent_lower`.
* [FZFejerSecants](../Analysis/FZFejerSecants.lean) proves
  `edge_of_dyadic`, `high_of_dyadic` and `positiveGapPCC_of_dyadic`.
  The last theorem takes exactly RH and `DyadicLossLower`.
* [FZFejerNovember](../Analysis/FZFejerNovember.lean) proves
  `loss_upper_of_line`, `november_loss_upper` and the rational endpoint
  check `november_cost_endpoint`. The two analytic inputs are explicit.
* [FZPairProfile](../Analysis/FZPairProfile.lean) proves
  `cosine_transform`, `band_unchanged`, `gap_nonneg`, `spectral_nonneg`,
  `gap_at_one`, `value_three` and `dyadic_change` for the example.
