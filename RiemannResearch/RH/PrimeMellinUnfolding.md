# Two scales for the prime Mellin projection

## Conclusions and scope

Take the actual finite prime dictionary of [PrimeCellMellinLaw](PrimeCellMellinLaw.lean).
The growth parameter $X$ is a prime cutoff, the rank is $\pi(X)$,
and the center $Y$ is uniform on $[T,2T]$. Put $L=\log X$.

* **Own scale.** Under RH, $L=(\log T)^2$ gives local trace-norm convergence in
  mean to the one-sided sine projection at scale $L/(2\pi)$. Switching to
  the exact center intensity gives convergence in probability. A phase
  change gives the usual real sine kernel. The annealed Mellin Laplace
  functionals converge to those of the sine process.
* **Common zero scale.** At $\log T/(2\pi)$, no deterministic choice of
  prime cutoff gives local trace-norm convergence in probability to sine,
  even allowing a phase. Polynomial cutoffs have a dip at every nearby
  zeta zero. Large cutoffs have too much local mass.
* **Actual zeros.** Neither conclusion identifies the law of the zeros.
  Equality of the two limiting Laplace functionals on the two different
  scales remains an arithmetic conjecture. The obstruction concerns this
  kernel comparison and does not disprove GUE.

[PrimeMellinUnfolding.lean](PrimeMellinUnfolding.lean) proves the finite
multiplier, trace and nuclear norm bounds, the passage from actual hits to
a positive expected clipped error under RH, the two zero-count Laplace
estimates in Section 6, and a sufficient Gram estimate
for trace-norm convergence. Sections 2–4 and the large-cutoff argument in
Section 5 are paper proofs. GRH and simplicity are unnecessary here.

## 1. Conventions and exact identities

Use the complexification of the space of sequences with squared norm
$\sum_{n\ge1}|f(n)|^2/(n(n+1))$. The map

$$
 h_f(u)={\bf1}_{u\ge0} e^{-u/2} f(\lfloor e^u\rfloor)
$$

is isometric by integrating over each cell. Fourier transform uses
$e^{-itu}$ and measure $dt/(2\pi)$. Write $H_X$ for the physical span of
$h_{g_p}$ with $g_p(n)=\{n/p\}$, $p\le X$, and $P_X$ for its projection.
Let $K_X(t,s)=\sum_j\widehat h_j(t)\overline{\widehat h_j(s)}$ for an
orthonormal basis. For $D>0$ the operator kernel relative to $dx$ is

$$
 A_{D,Y}(x,z)=D^{-1}K_X(Y+2\pi x/D,Y+2\pi z/D).
$$

The comparison kernel $S_-(x,z)=\int_0^1 e^{-2\pi i(x-z)v}\,dv$
equals $e^{-\pi i(x-z)} S(x,z)$ where $S(x,z)=\operatorname{sinc}(\pi(x-z))$
and $\operatorname{sinc}(v)=\sin(v)/v$ with value one at zero.
Conjugation by $e^{\pi i x}$ sends $S_-$ to $S$ and commutes with spatial
multipliers. The phase cancels in every determinantal statistic.
The Lean comparison uses $S_-$.

The phase matters for literal operator convergence. Every positively
rescaled unmodulated Mellin subspace lies in the Fourier image of the
physical half-line. If the ungauged operators converged locally in trace
norm to $S$, testing compactly supported functions and using density would
give $S\le P_-$, the negative-frequency projection. The frequency interval
$(0,1/2)$ rules this out.

On the whole line put $q(u)=e^{-u/2}\{e^u\}$, so
$|q(u)|\le e^{-|u|/2}$. The exact physical and frequency identities are

$$
 \sqrt p\,h_{g_p}=q(\cdot-\log p)-p^{-1/2}q,\qquad
 F(t)=\widehat q(t)=-\frac{\zeta(1/2+it)}{1/2+it}.
$$

The first follows by subtracting the fractional part of $e^u$ divided
by $p$, including on $u<0$. The second follows by integrating
$\{x\}x^{-s-1}$, splitting at one and continuing the floor integral
$\zeta(s)/s$ from $\Re s>1$. In particular every feature vanishes at
each critical zero.

## 2. A uniform upper estimate and the evaluation rows

For $f=\sum_{p\le X}a_pg_p$ of norm one, the exact readout
$a_p=f(1)-f(p)+f(p-1)$ follows by taking a first difference. Each
coordinate has modulus at most $\sqrt{n(n+1)}$, hence
$\sum|a_p|\ll X^2$ and $\sup|f|\ll X^2$.
Let $R_X(t)\in H_X$ represent evaluation $\widehat h(t)$, using the
inner product linear in the second slot. Write

$$
 E_t(u)=L^{-1/2}{\bf1}_{[0,L]}(u)e^{itu}.
$$

For any $T$ with $\log(2+T)=o(L)$,

$$
 \sup_{|t|\le3T}\|R_X(t)/\sqrt L-P_X E_t\|_2=o(1).                 \tag{1}
$$

Here is a proof controlling the entire tail. In the coordinate $x=e^u$
the bracket $f(\lfloor x\rfloor)$ is exactly

$$
 c+\sum_{p\le X}a_p\left[B(x/p)-p^{-1}B(x)\right],\qquad
 B(x)=\{x\}-1/2,\quad c=\tfrac12\sum a_p(1-p^{-1}).
$$

Fix $\epsilon>0$ and $M=X^{1+\epsilon}$. For either a smooth test
$\chi$ compactly supported in $(1,2)$ or a smooth cutoff zero up to
one and one from two onwards, integrate the bracket against
$x^{-3/2-it}\chi(x/M)\,dx$. Its centered part is

$$
 O_{k,\chi}\!\left(X^2 M^{-1/2}\big((1+|t|)X/M\big)^k\right).
$$

Indeed $B$ has bounded periodic mean-zero primitives of every order,
obtained by subtracting the mean at each integration. At scale $p$ the
$k$-th primitive costs $O_k(p^k)$. The $L^1$ norm of the differentiated
test is $O_{k,\chi}((1+|t|)^kM^{-1/2-k})$. All boundary terms vanish.
Take $k>4/\epsilon$. A nonnegative nonzero compact test at $t=0$ has
pairing $O(1)$ by Cauchy–Schwarz in $u$, so $|c|/\sqrt M=O(1)$.
The smooth tail pairing is consequently $O(1)$ uniformly.
The rest above $X$ costs at most $\sqrt{\epsilon L+\log 2}$ by
Cauchy–Schwarz using a cutoff between zero and one. Divide by $\sqrt L$
and let $\epsilon$ decrease to zero to obtain (1). A rough all-frequency
bound follows by splitting at $4L$ in $u$,

$$
 \sqrt{K_X(t,t)}\le 2\sqrt L+O(1).                                \tag{2}
$$

## 3. Prime synthesis at moving heights

The following elementary estimate also supplies the needed derivative
mean square without an additional zeta moment theorem. For $j=0,1$,
$q_j(u)=u^j q(u)$ and $0<h<1/4$,

$$
 \|q_j(\cdot+h)-q_j\|_2^2\ll h(1+|\log h|)^{2j+1}.              \tag{3}
$$

To see this, cut at $U=\log(1/h)$. The tail contributes
$O(h(1+U)^{2j})$. On $u<-h$ the derivative is square integrable.
In $[-h,U]$ remove $[\log n-h,\log n]$ for $n\le e^{U+h}$.
These intervals together cost at most
$O(h\sum_{n\le e^{U+h}}(1+\log n)^{2j}/n)$ by the pointwise envelope.
Elsewhere use the derivative bound $O((1+|u|)^j e^{u/2})$ on each
smooth piece. Squaring and integrating costs $O(h^2 e^U(1+U)^{2j})$.
By Plancherel with $h=1/T$, since $|e^{it/T}-1|$ is bounded below
for $T/2\le t\le3T$,

$$
 \int_{T/2}^{3T}|F'(t)|^2\,dt\ll T^{-1}\log^3 T.                 \tag{4}
$$

Use the RH prime-gap bound of
[Carneiro, Milinovich and Soundararajan](https://arxiv.org/abs/1708.04122).
For large $v$ one may choose measurably a preceding prime with
$0\le v-\ell(v)\ll e^{-v/3}$, where $\ell(v)=\log p(v)$.
For $b$ supported in $[a,L]$, $a$ large, the vector

$$
 \int b(v)\big[q(\cdot-\ell(v))-e^{-\ell(v)/2}q\big]\,dv
$$

is a finite prime combination. Its $L^2$ distance from $q*b$ is
$O(\|b\|_1 e^{-a/8})$ by (3), Minkowski and the exact correction term.
The phase remains inside the cell integrals.

Take $L=(\log T)^2$ and fix $w\in C_c^\infty(0,1)$ with support
in $[\delta,1-\delta]$. Put $b_t(u)=L^{-1/2}w(u/L)e^{itu}$.
The rounding estimate with $a=\delta L$ costs less than $T^{-N}$
for each fixed $N$ once $T$ is large. By Plancherel,

$$
 \|q*b_t-F(t)b_t\|_2^2
 =\int_{\mathbb R}|F(t+v/L)-F(t)|^2|\widehat w(v)|^2\frac{dv}{2\pi}.
$$

Let $t=Y+2\pi x/L$ for $x$ in a fixed compact interval. Average over
$Y$. For $|v|\le LT/4$, integrate $F'$ along a segment, apply
Cauchy–Schwarz and use (4) on every translate. The mean square
difference of multipliers is $O((v/L)^2 T^{-2}\log^3 T)$.
For larger $v$ use $|F|\le\|q\|_1$ and rapid decay of $\widehat w$.
Thus uniformly in such $x$,

$$
 \mathbb E_Y\,\mathrm{dist}(F(t)b_t,H_X)^2
 \ll_w \frac{\log^3 T}{T^2 L^2}+O_{w,N}(T^{-N}).
$$

By [Selberg's central limit theorem](https://arxiv.org/abs/1509.06827),
$|\zeta(1/2+it)|\ge(\log T)^{-1/4}$ outside a set of relative
measure $o(1)$. The standardized threshold tends to $-\infty$.
Bounded shifts of the sampling interval affect this by $O(1/T)$.
On the good set divide by $|F(t)|^2\gg T^{-2}(\log T)^{-1/2}$.
On its complement use $\mathrm{dist}(b_t,H_X)\le\|w\|_2$. The mean
squared distance of $b_t$ from $H_X$ tends to zero. Now let $w$
approximate $\mathbf1_{[0,1]}$ in $L^2$. By (1) and best approximation,

$$
 \sup_{x\in I}\mathbb E_Y\|R_X(Y+2\pi x/L)/\sqrt L-E_{Y+2\pi x/L}\|_2^2
 \longrightarrow0.                                                     \tag{5}
$$

To pass from this supremum of expectations to a uniform kernel bound,
observe that $E_{Y+2\pi x/L}$ is $2\pi$-Lipschitz in $x$ in norm, and
so is its orthogonal projection. By (1) this gives the same modulus for
the first row up to a uniform $o(1)$. Apply (5) to a fixed finite mesh
and then decrease the mesh size. The expected squared uniform row error
also tends to zero, hence the uniform Gram error tends to zero in
probability by (2). This supplies the paper input to the sequential
Lean criterion `spatial_limit_of_rows` along paths with uniform convergence.
For a fixed regular center the same conclusion follows directly from the Plancherel identity and dominated
convergence since $F(Y)\ne0$ there.

## 4. Trace norm and Laplace functionals on the prime scale

On a bounded interval $I$, use the two vector fields of (5) as rows of
operators $U,V$ from physical $L^2$ to $L^2(I)$. Thus $(Uh)(x)$ is
the inner product of the first row with $h$, and likewise for $V$.
Their Gram operators are $A_{L,Y}|_I$ and $S_-|_I$ respectively.
Parseval and Fubini give $\mathbb E\|U-V\|_{\rm HS}^2\to0$.
The exact difference is $(U-V)U^*+V(U-V)^*$, so

$$
 \|UU^*-VV^*\|_1\le(\|U\|_{\rm HS}+\|V\|_{\rm HS})\|U-V\|_{\rm HS}.
$$

Both factor norms are bounded by (2). This gives convergence in mean
local trace norm. At $x=0$, (5) gives $d=K_X(Y,Y)/L\to1$ in probability.
For $D=dL$ the kernel is $d^{-1} A_{L,Y}(x/d,z/d)$.
On $1/2<d<2$, compression to $I/d$ costs at most the error on a fixed
larger interval. The rescaled sine kernel tends to sine in trace norm
by the same factor bound applied to its plane waves on $[0,1]$.
This proves convergence in probability on the exact intensity scale.
Zero-intensity centers form a null set for nonempty dictionaries
by analyticity of a nonzero feature.

For $f\ge0$ continuous of compact support, put $m=\sqrt{1-e^{-f}}$.
The conditional Laplace functional is $\det(I-m A_{D,Y}m)$ by the
finite projection formula. Trace-norm continuity of the Fredholm
determinant, commutation with the gauge, and boundedness in $[0,1]$
give on either prime scale

$$
 \mathbb E_Y \det(I-m A_{D,Y}m)\longrightarrow \det(I-m S m).        \tag{6}
$$

Juxtaposition with a function denotes multiplication.
For the determinantal process framework see
[Soshnikov](https://arxiv.org/abs/math/0002099).

### Centering at a fixed simple zero

At a fixed simple critical zero $Y$ on the $D=L$ scale the limit changes.
The center intensity is zero there. Apply the physical unitary change
$h\mapsto\sqrt L e^{-iYLv}h(Lv)$. The target rows become
$e_x(v)=\mathbf1_{[0,1]}e^{2\pi ixv}$. Write $Q_L$ for the transformed
$P_X$. Equation (1) and vanishing give $\|Q_Le_0\|\to0$.
On the other hand $L(q*b_Y)$ is approximable by the prime span with
$o(1)$ error by (3) and the same rounding bound. Under the unitary
change its Fourier transform in $v$ is $L F(Y+\xi/L)\widehat w(\xi)$,
converging in $L^2$ to $F'(Y)\xi\widehat w(\xi)$ since $F'$ is
bounded by $\|u q\|_1$. As $F'(Y)\ne0$, every $w'$ of this form is
approximable. These derivatives are dense among mean-zero functions on
$[0,1]$, since an orthogonal function has distributional derivative zero
on $(0,1)$. Therefore $Q_L e_x\to e_x-\langle e_0,e_x\rangle e_0$.
Equation (1), dominated convergence and the factor bound give the local
trace-norm limit after phase correction,

$$
 S(x,z)-S(x,0)S(0,z).
$$

This is the reduced Palm kernel of sine. The calculation uses one
fixed simple zero and makes no statistical assertion about consecutive zeros.

## 5. Obstruction on the common zeta scale

Set $D=\log T$. All trace bounds below survive conjugation by arbitrary
unit-modulus multiplication operators.

### Bounded logarithmic ratio

Index primes from zero and write $p_n$ for the first omitted prime at
rank $n$. Write $w=4\log(p_n+1)$. If $u$ is a critical zero ordinate,
the pointwise estimate proved in Lean is

$$
 K_X(t,t)\le 2\big(2|u-t|w\sqrt w+16\big)^2.
$$

In detail, for any real vector $f$ of the prefix bounded in absolute
value by $B$, cutting the physical variable at $M\ge1$ gives

$$
 |\widehat h_f(t)-\widehat h_f(u)|
 \le 2\|f\|\,|u-t|(\log M)^{3/2}+4B/\sqrt M .
$$

The first term is Cauchy–Schwarz applied to the critical phase difference.
The second pays both full tails. Take $M=(p_n+1)^4$, use the existing
finite-space bound $B=2(2p_n+1)\sqrt{p_n}\|f\|$ and vanishing at $u$.
Represent the real and imaginary evaluations separately to get the factor
two. These are the results from `cutoff_difference` through `prime_at_pin`.

Suppose $w\le CD$ for fixed $C>0$. This holds for $X\le T^{400}$,
for example with $C=1610$ eventually by Bertrand's postulate. Fix
$0<r\le1$ with $4\pi r C\sqrt C\le1/4$. If
$u=Y+2\pi z/D$ is a critical ordinate and $\sqrt D\ge64$, then

$$
 A_{D,Y}(x,x)\le1/2\quad (|x-z|\le r).
$$

Thus the trace difference on $[z-r,z+r]$ is at least $r$.
The Lean result `nuclear_deficit` gives this lower bound on the
nuclear norm for the actual spatial Gram operator, with any continuous
phase, against the unit-band sine operator.
By [zeroHit_positive](../Analysis/MellinMovingHeight.lean) the probability
of a zero with $z\in(0,1]$ stays bounded below. Under RH these are
critical zeros. Any such subinterval lies in $J=[-r,1+r]$. For the
trace norm error $E(Y)$ on $J$, contractivity under compression and
$|\mathrm{Tr}\,B|\le\|B\|_1$ give

$$
 \mathbb E\min(r,E(Y))\ge r\,\mathbb P(\text{hit})\gg r.
$$

The Lean result `moving_deficit` proves the conclusion for every
nonnegative error dominating all these signed interval defects with
integrable truncation. The specialization by trace-class compression
is on paper. This rules out convergence in probability, even if the
cutoff varies within this range.

### Large prime cutoffs

Here is a separate argument avoiding any extrapolation in the constant
$C$. Suppose $X\ge T^{400}$ and first work with $X_0=T^{400}$.
Let $R=100\log T$, $J_0=[R,4R]$ and $I_0=[1.2T,1.8T]$.
Choose a smooth real $w$ supported inside $(0,3)$, between zero and
one, identically one on $[1,2]$. Use the functions

$$
 h_j(v)=R^{-1/2}w((v-R)/R)e^{2\pi i j(v-R)/R},
 \quad 2\pi j/R\in[1.3T,1.7T].
$$

Their number is $m\sim0.4RT/(2\pi)$. The squared norm of a combination
lies between $\sum|c_j|^2$ and $3\sum|c_j|^2$ by integrating over the
central period and all three periods. In particular they are independent.
Outside $I_0$, integration by parts gives
$|\widehat h_j(t)|\ll_k\sqrt R(1+R|t-2\pi j/R|)^{-k}$.
Consequently every unit combination has Fourier norm outside $I_0$
of size $O_N(T^{-N})$ for any fixed $N$ by Cauchy–Schwarz and integration.

Let $B\subset I_0$ be the set where $|\zeta(1/2+it)|<T^{-1}$.
Selberg's theorem gives $|B|=o(T)$. Restriction of the Fourier transform
from $L^2(J_0)$ to $L^2(B,dt/(2\pi))$ has squared Hilbert–Schmidt
norm $3R|B|/(2\pi)=o(m)$. On the span above discard singular directions
with singular value exceeding $1/2$. This discards $o(m)$ dimensions.
Every remaining unit vector $h$ has at least half its squared Fourier
mass in $I_0\setminus B$ for large $T$. There $|F(t)|\gg T^{-2}$.

It follows that $\|q*h\|_2\gg T^{-2}$ and its Fourier norm off $I_0$
is $O_N(T^{-N})$. Apply the linear rounding map of Section 3 on $J_0$.
The image lies in $H_{X_0}$ and differs from $q*h$ in norm by
$O(\sqrt{3R}e^{-R/8})=o(T^{-2})$. The map is injective on the retained
span, and every unit image vector has $1-o(1)$ of its squared Fourier
mass on $I_0$, uniformly. Complete an orthonormal basis of the image
to one of $H_{X_0}$. Positivity gives

$$
 \int_{I_0} K_{X_0}(t,t)\,\frac{dt}{2\pi}\ge(1-o(1))m .
$$

By averaging over $Y$, the expected trace of the $D=\log T$ unfolding
on $[0,1]$ is at least $(1-o(1))2\pi m/(TD)=40-o(1)$.
Indeed for each $t\in I_0$ all centers from $t-2\pi/D$ to $t$
are in the sampling interval. The trace is bounded by an absolute
constant at $X_0$ by (2). Thus the probability of trace at least two
is bounded below. Increasing $X$ only enlarges the projection, so the
same probability lower bound holds for all $X\ge X_0$. Sine has trace
one there. Together the two ranges cover every deterministic cutoff.

## 6. What the Laplace comparison would have to prove

For the positive regime of Section 4 the missing estimate, for every
$f\in C_c^+(\mathbb R)$, is precisely

$$
 \frac1T\int_T^{2T}
 \exp\!\left[-\sum_\gamma f\!\left(\frac{\log T}{2\pi}(\gamma-y)\right)\right]dy
 -\mathbb E_Y\det(I-m A_{L,Y}m)=o(1).                            \tag{7}
$$

Here zeros are counted with multiplicity. In view of (6), (7) is
equivalent to the sine point-process limit by the Laplace criterion.
See [Arias de Reyna and Rodgers](https://arxiv.org/abs/2311.13441)
for the distinction between point-process and correlation limits.
Convergence of unbounded factorial statistics would also require
appropriate moment control.

The Lean theorems `fine_laplace`, `log_squared_laplace` and `ordinary_laplace_gap`
give a direct test on actual zeros. Define
$N_b=\#\{\gamma:Y<\gamma\le Y+2\pi b/\log T\}$ counting multiplicity. Then

$
 \mathbb E e^{-N_{1/\log T}}\to1,\qquad
 \limsup_T\mathbb E e^{-N_1}<1.
$

For the first limit, bound $1-e^{-N_b}$ by the count on any larger
fixed interval $(0,\eta]$ and use first intensity, then let $\eta$
decrease to zero. For the second, $1-e^{-N_1}\ge\frac12\min(1,N_1)$.
The first window is exactly a unit interval for $D=(\log T)^2$.
In contrast, for the prime process (6) on that unit interval with the
indicator test has limit at most
$\exp(-(1-e^{-1}))<1$, since $1-\lambda\le e^{-\lambda}$ and the
sine compression has trace one. Formula (6) applies to bounded
nonnegative measurable compactly supported tests by the same operator
argument.

Putting the actual zeros on the **prime** scale instead cannot establish
(7). If the test has support in $[-B,B]$, each zero contributes a set
of centers of length at most $4\pi B/L$. The Riemann–von Mangoldt count
gives hit probability $O_B(\log T/L)=o(1)$ there. The resulting zero
Laplace functional tends to one, whereas (6) is strictly below one
for nonzero $f$ by positivity and positive trace. Equation (7) compares
different microscopic resolutions. Neither Fourier uniqueness nor
transport of a closed subspace supplies that comparison.
