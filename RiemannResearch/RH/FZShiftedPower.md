# What the shifted tests control under RH

Write $L=\log T$, $D=TL/(2\pi)$, $v_{ij}=L(\gamma_i-\gamma_j)$ and
$$
F_T(x)=\frac{2}{D}\left|\sum_{0<\gamma\le T} e^{ixL\gamma}\right|^2,
\qquad
Q_T(r,c)=\frac1D\sum_{i,j}\cos(cv_{ij})\operatorname{sinc}^2(rv_{ij}/2).
$$
Here $\operatorname{sinc}(t)=\sin(t)/t$ with value one at zero.
Every occurrence is retained, including equal ordinates. The only
analytic hypothesis of `shifted_average_of_RH` is RH. Eventually,
simultaneously for all real $a\le b$, it gives

$$
\boxed{\int_a^b F_T(x)\,dx\le 2.641433(b-a)+3.77.}
$$

The bound also applies to moving endpoints. It improves the leading
coefficient $8/3$ in the [unit tile estimate](FZEdgeSpectrum.md).
For short intervals the older bound can be smaller. The [new estimate](../Analysis/FZShiftUpper.lean)
still permits a limiting mean of $1.3207165$ for $F_T/2$ along
intervals whose lengths tend to infinity.

## Relation to the two open statements

For $H_{r,c}(x)=(1-|x-c|/r)_+$ the exact integral is
$\int H_{r,c}F_T=2rQ_T(r,c)$. Under RH,
[`shifted_low_of_RH`](../Analysis/FZShiftBalance.lean) gives
$Q_T(r,c)\le c+o(1)$ for fixed $0<r\le c$ with $c+r\le 1$.
The hat vanishes at its left endpoint even when it meets the atom at zero.

**Open.** `ShiftedPairUpper` asks for $Q_T(r,c)\le1+o(1)$ at
**each** fixed $0<r<1$ and $c\ge1$. Under RH this is equivalent to
`HighZeroPowerUpper`, the bound $2(b-a)+o(1)$ at each fixed
$1\le a<b$. The [forward implication](../Analysis/FZEdgeTiles.lean)
uses a fine fixed mesh. For the [converse](../Analysis/FZShiftBalance.lean)
split each interval at one, use the proved upper density $2x\le2$ below
one and the proposed upper density $2$ above one, then integrate the hat.
This proves `shifted_iff_high`. The open estimates cannot establish
one another without further input. Neither simplicity, PCC nor GUE
is used in the bounds here.

## A strict pointwise gain for high centers near one

The [dyadic endpoint results](FZDyadicEndpoint.md) establish the
triangular limit $H_T(u)=u^2Q_T(u,0)\to u+u^3/3$ on $0\le u\le1$.
Write $J(x)=|x|+|x|^3/3$ and
$
A_r(c)=\frac{J(c+r)-2J(c)+J(c-r)}{2r^2}.
$
The [second difference](../Analysis/FZShiftSecond.lean) computes
$2r^2 Q_T(r,c)$ exactly as
$H_T(|c+r|)-2H_T(|c|)+H_T(|c-r|)$, including at equal ordinates.
It follows that $Q_T(r,c)\to A_r(c)$ whenever $|c|+r\le1$.
In particular $A_r(0)=U=1/r+r/3$ and $A_r(c)=c$ for $r\le c\le1-r$.

Fix $r>0$ and $1\le c<2(1-r)$. Set $h=1-r$ and $d=2h-c>0$.
Abbreviate $Q_T(r,x)$ to $Q(x)$. The [reflection identity](../Analysis/FZShiftReflection.lean)
at any real $t$ is
$
Q(0)-Q(c)+t^2[Q(0)-Q(d)]-2t[Q(h)-Q(c-h)]
=\frac2D\sum_{i,j}\left(\sin(cv_{ij}/2)+t\sin(dv_{ij}/2)\right)^2
\operatorname{sinc}^2(rv_{ij}/2).
$
Both $h$ and $c-h$ are on the ramp, so the linear coefficient
uses the exact limiting difference $d$. Since $Q(c)\ge0$, a
nonpositive $U-A_r(d)$ would contradict the identity at a sufficiently
large fixed $t$. Taking $t=d/(U-A_r(d))$ proves

$
Q_T(r,c)\le U-\frac{d^2}{U-A_r(d)}+o(1).
$

This is a strict improvement over $U$. For $d\ge3/5$ the denominator
is $U-d\le1/r$, giving $Q_T(r,c)\le 1/r-2r/75+o(1)$.
For instance at $r=1/5$, $c=1$, the stronger formula gives
$5011/1005$ in place of $76/15$. The target at that center is $1$.
All parameters are fixed before taking the limit.

## Keeping signed translates

The Fourier optimization method of [Carneiro, Milinovich and Ramos](https://arxiv.org/abs/2310.01913)
motivates the construction. Their Montgomery function contains a Cauchy
weight in the ordinate difference. We work directly with the finite
unweighted sum above. No external numerical bound enters the proof.

For a finite integer list $w$ form $b_0=\sum_j w_j^2$ and
$b_k=2\sum_j w_j w_{j+k}$ for $k>0$, with missing entries zero.
The [cosine polynomial](../Analysis/FZShiftLags.lean)
$P(t)=\sum_k b_k\cos(kt)=|\sum_j w_j e^{ijt}|^2$ is nonnegative.
Write $Q(c)=Q_T(r,c)$,
$C=\sum_k b_k Q(kr)$ and $S(c)=\sum_k b_k[Q(c+kr)+Q(c-kr)]$.
The [exact loss](../Analysis/FZShiftPacket.lean) is

$$
2C-S(c)=\frac2D\sum_{i,j}(1-\cos(cv_{ij}))
\operatorname{sinc}^2(rv_{ij}/2) P(rv_{ij})\ge0.
$$

Take $r=1/m$ for a positive integer $m$. Use the low bound at
$1\le k<m$ and the radius-$r$ bound $m+1/(3m)+o(1)$ at the
other nodes. Each $Q(c)$ is nonnegative by the hat identity, so
negative coefficients may be dropped when estimating $C$ from above.
The [price](../Analysis/FZShiftPrice.lean) is

$$
p=\sum_k (b_k)_+\begin{cases}3k & 0<k<m,\\3m^2+1 & \text{otherwise}.\end{cases}
$$

For any fixed $w,m$ and $\varepsilon>0$, eventually $3m S(c)\le2(p+\varepsilon)$
for **every** real $c$. The left side retains all signs.

## Summing the shifted estimates

Write $R(a,n)=\sum_{0\le j<n} Q(a+jr)$ and
$U(a)=\int_{a-r}^a (1+(x-a)/r)F_T(x)\,dx$.
[Telescoping](../Analysis/FZShiftRows.lean) gives
$$
2r R(a,n)+U(a+nr)=\int_a^{a+nr} F_T+U(a).
$$
The exact shift difference is
$R(a+kr,n)-R(a,n)=R(a+nr,k)-R(a,k)$.
[The boundary estimate](../Analysis/FZShiftBoundary.lean) bounds
$2R(a,k)$ by $2.67 f_m(k)$, where $f_m(0)=0$, $f_m(k)=m+k+1$ for
$0<k<m$ and $f_m(k)=k+2m$ otherwise. For the middle case a centered
unit hat scaled by $1+d$ majorizes an interval of length $d=(k+1)/m\le1$.
For the last case use $\lfloor k/m\rfloor+1$ unit tiles.

Let $M=\sum b_k>0$ and $E=\sum |b_k| f_m(k)$. For $\lambda>p/(3mM)$,
[`row_upper_of_price`](../Analysis/FZShiftAverage.lean) gives
$$
2M R(a,n)\le 2n\lambda M+2.67E .
$$
Using $\lfloor m(b-a)\rfloor+1$ tiles gives an integral bound with
slope $2\lambda$ and intercept $(4\lambda+2.67E/M)/m$.

## Exact integer certificate

For the [299 integer coefficients](../Analysis/FZShiftCertificate.lean)
with $m=64$, the kernel checks
$$
M=1000000002006000001006009,\qquad
p=253577506515167395457895521,\qquad
E=88311922310612807682526608.
$$
The search optimized sampled cosine constraints, factored the polynomial
numerically and rounded the real coefficients to integers. Positivity
for all real arguments follows from the exact sum of squares.
The final rational comparison takes $\lambda=1.3207165$ and intercept
$3.77$. The loss still to be controlled is the signed cancellation at
one prescribed high center, even when the radius is arbitrarily small.
