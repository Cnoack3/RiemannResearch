# Height-one Dirichlet zeros and a mixed moment for TP-06

Mixed paper-4417, continuing paper-4394. [Lean module](Analysis/DirichletHeightOne.lean)
in namespace `RiemannResearch.Analysis.DirichletHeightOne`.
See the [original two-endpoint and height-one arguments](THEOREM_CATALOG_DIRICHLET_BLOCK_GRAM_20261227.md).

The [logarithmic-height continuation](THEOREM_CATALOG_DIRICHLET_LOG_HEIGHT_20261227.md)
keeps the bandwidth fixed and brings the prime conductor down to linear size.

**Status.** The height-one tail estimate for actual L-function zeros follows from
Dirichlet GRH. The Fourier lower bound, odd inversion estimates and mixed
moment gap are proved in Lean. The reduction to a cofinal moment inequality
uses a window-specific explicit formula. Its application is given below on
paper. Strict positivity for arbitrarily large blocks is open.

## What the off-diagonal entry measures

For integer $X\ge3$, write $I=(X,2X]\cap\mathbb N$ and let
$A_h(n)=1_{\mathbb P}(n+h)$. The target is

$$
G_X(0,2)=\sum_{n\in I} A_0(n)A_2(n).
$$

The sum counts starts, so the companion index can reach $2X+2$.
All reconstructions include both extra positions.
The matrix is a Gram matrix. Its strict positive definiteness would still
allow zero off-diagonal entry, as happens with two nonempty disjoint masks.

## Height-one data and exact tail control

Let $L=\log X$, $R=3L/8-2$, $M=\lfloor X^{7/4}\rfloor$, and take a prime
$2M<q<4M$ for large $X$. Define

$$
H(t)=\frac{\cos^2(R\sqrt{t^2-1})}{\cosh^2 R}
       \left(\frac{\sin t}{t}\right)^4,\quad
B(u)=\frac{1}{2\pi}\int_{\mathbb R} H(t)e^{-iut}dt,\quad
b_n=\frac{B(\log n-L)}{\sqrt n}.
$$

The real definition uses the hyperbolic cosine inside $[-1,1]$ and sets
$\sin t/t$ to 1 at zero. For each odd character modulo $q$ use the entry

$$
Z_\chi=\sum_{|\gamma|\le1}m_\chi(\gamma)H(\gamma)e^{iL\gamma}
$$

of the two-frequency Gram matrix. The code uses the actual zero set of the
regularized L-function and analytic multiplicities. For odd characters the
principal correction is absent. Let $W_\chi$ include all heights.

`kernel_bound`, `finite_tail` and `uniform_tail` prove absolute summability
of the omitted terms and a bound, uniform in $q,R,L$,

$$
|W_\chi-Z_\chi|\le E=D\log(4q)/\cosh^2 R.
$$

Indeed, for $k=\lfloor|t|\rfloor$, $|t|>1$, the kernel has absolute value
at most $4/((k+1)^2\cosh^2 R)$. The GRH zero-slice estimate in
`GRHProgressions.Growth` bounds the multiplicity of each bucket by
$4K\log(2q(k+2))$. Summing with the weighted tail bound in
`GRHProgressions.ZeroSum` gives $D=48K$. This estimate holds for every finite
subset before passage to the sum. It needs no zero-spacing hypothesis.

## Explicit formula input (paper argument)

All odd characters are primitive at this prime level. Use the primitive
Guinand–Weil formula in [Chirre, Pereira Júnior and de Laat, equation (2.1)](https://arxiv.org/pdf/2005.02393#page=3)
with $h(t)=H(t)e^{iLt}$. The even cosine power series removes the
square-root branch. For $z=x+iy$,
$|\Im\sqrt{z^2-1}|^2\le 1+y^2$ by $|z^2-1|\le |z|^2+1$.
Consequently $|H(z)|\ll_R (1+|z|)^{-4} e^{(2R+4)|y|}$. Moving the contour
down for positive $u$ and up for negative $u$ in $B(u)$ shows it vanishes
for $|u|>2R+4=3L/4$. The test has fourth-power decay on every fixed strip.
The two prime transforms are $2\pi B(\log m-L)$ and $2\pi B(-\log m-L)$.
The latter is zero, and the former vanishes for $m>M$.
The archimedean terms are common to the odd characters. Thus

$$
W_\chi=c-\sum_{m=2}^M\chi(m)b_m\Lambda(m).
$$

This is `Formula`, written over the residue image of $[2,M]$. The map
from integers is injective there and the least representatives are the
original integers. For sufficiently large $X$, Bertrand's postulate gives
the required $q$, $2X+2\le M$, and $\log(4q)\le3L$. Together these are
`bandFormula`. This application of the formula and the existence of the
family are the analytic inputs left to formalize.

## Uniform signal margin

For every $X<n\le2X+2$, $|\log n-L|\le6/5$. By evenness the numerator
in the following identity is the unnormalized positive-half-line
cosine integral.

$$
b_n=\frac{\int_0^\infty \cosh^2 R\,H(t)\cos((\log n-L)t)\,dt}
{\pi\cosh^2 R\sqrt n}.
$$

The code splits this integral
at 1. On $(0,1]$ the oscillating cosine is at least $1/4$. On $0<t\le a\le1$
with $Ra^2\le1$, $R\ge1$, one also has
$\sin t/t\ge1/2$ and $R\sqrt{1-t^2}\ge R-1$. Beyond 1 the absolute
integrand before normalization is bounded by $t^{-2}$. Hence

$$
b_n\ge
\frac{a\cosh^2(R-1)/64-1}{\pi\cosh^2 R\sqrt n}.
$$

`central_lower`, `outer_bound`, `weight_lower`, `frequency` and `margin`
supply the quantitative bound. `signal_growth` and `calibrated` take
$a=1/L$ and prove that eventually $b_n>0$ and $E\le b_n\log n/16$
uniformly over the extended block at the stated radius.
The conservative width $1/L$ suffices for the margin.

## Joint moment without a preliminary primality decision

Define the odd inversion and normalized amplitude

$$
D_n(Z)=\frac1{\varphi(q)}\sum_{\chi\bmod q}
  (\overline{\chi(-n)}-\overline{\chi(n)})Z_\chi,\qquad
y_n=\left|\frac{\Re D_n(Z)}{b_n\log n}\right|.
$$

`sites`, `row_mass`, `odd_stability` and `readout` exclude aliases, prove the
absolute coefficient sum is one and recover the uniform bound
$|\Re D_n(Z)-b_n\Lambda(n)|\le E$. Even characters make zero contribution.
The signed threshold $3b_n\log n/4$ recovers the entire shifted matrix.

For the raw moment, primes satisfy $15/16\le y_n\le17/16$ and every
composite satisfies $0\le y_n\le9/16$, including proper prime powers.
Set

$$
P_d(X)=\sum_{X<n\le2X}\left(\frac43 y_n y_{n+2}\right)^d.
$$

`moment_gap` proves both directions of a quantitative separation.

| Case | Bound |
| --- | --- |
| At least one twin start | $P_d(X)\ge(75/64)^d$ |
| No twin start | $P_d(X)\le X(4/5)^d$ |

Indeed $(4/3)(15/16)^2=75/64$, whereas $(4/3)(17/16)(9/16)=51/64<4/5$.
Choose any $d$ with $X(4/5)^d<1$. An even degree makes this a polynomial
in the real parts of the projected zero readings. For instance
$d=2\lceil 3\log X\rceil$ works since $\log(5/4)\ge1/5$. `height_one` proves all
shifted entries agree with the prime Gram and $P_d(X)\ge1$ exactly when
the block contains a twin start. `cofinal_moment` proves the corresponding
unbounded-block equivalence under GRH and eventual `bandFormula`.
All the new theorems are guarded against additional transitive axioms.

**Remaining sign problem.** Prove $P_d(X)\ge1$ for arbitrarily large
admissible blocks using arithmetic of the actual characters. Expanding
the even moment creates mixed terms with signs. Positivity of the
per-character Gram matrices gives no license to discard those terms.
A lower bound on each individual column norm also allows disjoint support.
The estimates above remove truncation as a potential source of ambiguity
but leave this two-point lower bound outstanding.
