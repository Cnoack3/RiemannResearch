# Translated character Parseval and the shift-two threshold

This continues [PrimorialProjection.md](PrimorialProjection.md). The finite
statements in [PrimorialParseval.lean](PrimorialParseval.lean) use the
Dirichlet GRH of [Progression.lean](../NumberTheory/GRHProgressions/Progression.lean),
including the trivial modulus and imprimitive characters. The Parseval
strategy comes from the user. The asymptotics, smoothing, selection of
moduli and comparison argument below are paper proofs. No prime-pair
asymptotic or zero-spacing law is assumed.

## 1. An exact identity with translation

For integers $X\ge2$, $1\le q\le X/2$ and $0\le h\le X$, put
$I=(X,2X]\cap\mathbb Z$, $I_a=\{n\in I:n\equiv a\bmod q\}$,
$N_a=|I_a|$, $M=X/q$, $A=q/\varphi(q)$ and $L=\log(6qX)$.
Write $L_h(n)=\Lambda(n+h)$, $T_h(a)=\sum_{n\in I_a}L_h(n)$,
$F_h(a)=A\,1_{(a+h,q)=1}$, $E_h(a)=T_h(a)-M F_h(a)$.
Use empirical means $P$, inner product $X^{-1}\sum_I$ and $D_h=PL_h-F_h$.

For $\Psi_\chi(t)=\sum_{n\le t}\chi(n)\Lambda(n)$ put
$Z_\chi(t)=\Psi_\chi(t)-1_{\chi=1}t$ and
$U_h(\chi)=Z_\chi(2X+h)-Z_\chi(X+h)$. Then

$$
\sum_{(a+h,q)=1}|E_h(a)|^2
=\frac1{\varphi(q)}\sum_{\chi\bmod q}|U_h(\chi)|^2. \tag{1}
$$

Indeed $b=a+h$ permutes the residues. On units the discrepancy is
$\psi(2X+h;q,b)-\psi(X+h;q,b)-X/\varphi(q)$.
Its transform with kernel $\chi(b)$ is $U_h(\chi)$ since every
character vanishes on nonunits. Expanding its squared norm uses
$\sum_\chi\overline{\chi(b)}\chi(c)=\varphi(q)1_{b=c}$ on units.
Primitivity is nowhere required. Restricting the original $a$ to units
before translation would be incorrect.

The extracted theorem `GoldbachProgression.twisted_error` gives
$|Z_\chi(N)|\le C\sqrt N\log^2(2qN)$ for all $N\ge2$ with one $C$.
Thus $|U_h|\le B=4C\sqrt X L^2$. On a nonunit fiber any nonzero
weight has to be a power of a fixed prime dividing $(a+h,q)$.
Two powers differ by a factor at least two and the lower endpoint is
open. Its sum is at most $\log(2X+h)$. Consequently

$$
\sum_a E_h(a)^2\le B^2+q\log^2(2X+h).
$$

One may replace $q$ in the last summand by $\omega(q)$ on paper,
since each prime divisor supplies at most one power in the entire interval.

## 2. Actual sizes and the signed term

With $\Delta_a=N_a-M$, one has $|\Delta_a|\le1$ and $N_a\ge M/2$.
The exact identities are

$$
\|D_h\|^2=\frac1X\sum_a\frac{(E_h(a)-\Delta_aF_h(a))^2}{N_a},
\qquad
\langle D_0,D_2\rangle
=\frac1X\sum_a\frac{(E_0-\Delta_a F_0)(E_2-\Delta_a F_2)}{N_a}.
$$

Here and below the second row at shift two is used for $X\ge2$.
Since $\sum_a F_h(a)^2=qA$, the squared norm satisfies

$$
\|D_h\|^2\le\frac{4q}{X^2}
 (B^2+q\log^2(2X+h)+qA)\ll\frac{qL^4}{X}. \tag{2}
$$

Indeed $A=\prod_{p\mid q}(1-p^{-2})^{-1}\prod_{p\mid q}(1+p^{-1})
\le\zeta(2)\sum_{d\mid q}1/d\le\zeta(2)(1+\log q)$.
The bound $2|\langle D_0,D_2\rangle|\le\|D_0\|^2+\|D_2\|^2$
therefore costs only one power of $q$.

Write $Q_q=\langle PL_0,PL_2\rangle$, $S(q)=q^{-1}\sum_a F_0(a)F_2(a)$.
Projection fixes class functions on $I$, so

$$
Q_q=\langle L_0,F_2\rangle+\langle F_0,L_2\rangle-
\langle F_0,F_2\rangle+\langle D_0,D_2\rangle. \tag{3}
$$

For even squarefree $q=2m$, inclusion-exclusion for the first term gives
$A X^{-1}\sum_{d\mid m}\mu(d)\sum_{n\in I,\ n\equiv-2\bmod d}\Lambda(n)$
up to $O(A\log(3X)/X)$ from powers of two. For the second term use
$n+2$ in the interval translated by two and residue $+2\bmod d$.
All classes here are reduced, including $d=1$. The two main terms
are each $A\prod_{p\mid m}(1-1/(p-1))=S(q)$, where
$S(q)=2\prod_{p\mid m}(1-(p-1)^{-2})\le2$.
Each error is $O(A\,2^{\omega(m)}L^2/\sqrt X)$ by the endpoint
bounds. The third term differs from $S(q)$ by at most $qS(q)/X$
by summing $\Delta_a F_0F_2/X$. A sharper alternative is
$O(A^2\,2\cdot 3^{\omega(m)}/X)$ by expanding the two excluded classes
at each odd prime, the single one at two, and using CRT and a rounding
error at most one per summand.

## 3. Residual and sharp-cutoff schedules

Let $1-b(n)=\Lambda(n)+u(n)$ with $|u|\le e$ on $(X,2X+2]$.
Use $u_h(n)=u(n+h)$, $r_q=\langle(1-P)b_0,(1-P)b_2\rangle$,
and let $W_X$ be the sum of $\log p\log(p+2)/X$ over actual twin
starts in $I$. Put $\mathcal L_X=X(\langle L_0,L_2\rangle-W_X)$.
With $R=1-P$ one has the signed equality

$$
r_q=W_X+\mathcal L_X/X-Q_q+
 \langle Ru_0,RL_2\rangle+\langle RL_0,Ru_2\rangle+
 \langle Ru_0,Ru_2\rangle. \tag{4}
$$

Expansion before and after projection bounds the last three terms together by
$2e(X^{-1}\sum_I(L_0+L_2)+e)=O(e+e^2)$ by Chebyshev, positivity
and preservation of sums. Using the proper-power estimate from
[TwinPowerTransfer](TwinPowerTransfer.lean) gives

$$
r_q=W_X-S(q)+
 O\left(e+e^2+\frac{\log X}{\sqrt X}+
 \frac{A2^{\omega(m)}L^2}{\sqrt X}+\frac{qL^4}X\right). \tag{5}
$$

For the existing smooth spectral band $e=O(1/X)$. The same schedules
work for $e\ll X^{-1/2}\log^k X$ with fixed $k$. Since
$A\,2^{\omega(m)}\ll_\varepsilon q^\varepsilon$ by absorbing large
prime factors separately, $q\le X^{1/2+o(1)}$ gives
$O_\varepsilon(X^{-1/2+\varepsilon})$ for every $\varepsilon>0$.
For one fixed small $\varepsilon>0$ the explicit power budget permits
$q\ll X^{1/2+\varepsilon}/\log^4 X$. For vanishing error it suffices that
$q=o(X/\log^4 X)$.

## 4. A wider schedule by positivity

This step estimates $Q_q$ directly. Let $X^{-1}\le\eta<1/8$.
Convolve the indicators of $[1+\eta,2-\eta]$ and $[1-\eta,2+\eta]$
with a fixed nonnegative smooth probability bump rescaled to $[-\eta,\eta]$.
The resulting $w_-,w_+$ bracket $1_{(1,2]}$ pointwise, including
both endpoints. Their masses are $m_\pm=1\pm2\eta$.

For either weight $w$, $0\le h\le X$, and $g(v)=w(v-h/X)$, the uniform
smooth estimate is

$$
\sum_{k\ge1}\Lambda(k)\chi(k)g(k/X)
=1_{\chi=1} X\int w + O(\sqrt X\,L\log(2/\eta)). \tag{6}
$$

To see this, $\widehat g(s)=\int_0^\infty g(v)v^{s-1}\,dv$ satisfies,
on $9/20\le\sigma\le2$ and with $u=1+|\Im s|$,
$|\widehat g(s)|\ll\min(1,u^{-1},\eta^{-1}u^{-2})$.
The support stays inside $[3/4,13/4]$. The first two derivative
$L^1$ norms are $O(1)$ and $O(1/\eta)$, by differentiating the
two endpoints of the convolution. Integrate by parts zero, one or
two times. Mellin inversion on $\sigma=2$ against $-L'/L(s,\chi)X^s$
and a shift to $9/20$ give the principal pole and the nontrivial zeros
with their orders. The good horizontal lines and left-line bounds in
[ZeroSum.lean](../NumberTheory/GRHProgressions/ZeroSum.lean)
(`dirichlet_contour_bounds`, `uniform_dirichlet_zero_slice`)
give $O(\log^2(2q(2+|t|)))$ horizontally, $O(\log(2q(2+|t|)))$
on the left and the latter bound for zero counts per unit interval.
These apply using the uniform log derivative control from Progression.
The horizontal integrals vanish at fixed $X,q,\eta$. The zeros have real
part $1/2$ and omitted imprimitive Euler factors have zeros on real part
zero. Bounding the zeros and the left integral absolutely costs at most

$$
O\left((\sqrt X+X^{9/20})\sum_{j\ge1}\log(2q(j+2))
  \min(j^{-1},\eta^{-1}j^{-2})\right).
$$

Splitting at $\eta^{-1}\le X$ proves (6).

Set $T_h^w(a)=\sum_{n\equiv a\bmod q}w(n/X)\Lambda(n+h)$,
summing over all positive integers. Write $\mu=\int w$.
By (1) applied to the smooth discrepancy and (6),

$$
\sum_a |T_h^w(a)-M\mu F_h(a)|^2
 \ll X L^2\log^2(2/\eta)+\omega(q)\log^2(4X).
$$

For the last term there are boundedly many powers of each prime on
the support because its endpoints have bounded ratio. Expand
$J_w=qX^{-2}\sum_a T_0^w(a)T_2^w(a)$ about $M\mu F_h$. The two
linear terms are bounded as in (3), now using (6) and character
inversion in each reduced class. The quadratic term is bounded by
the displayed sum of squares times $q/X^2$. Thus, for $t=qL^2/X$,

$$
J_w=\mu^2S(q)+O_\varepsilon\left(
 X^{-1/2+\varepsilon}+t\log^2(2/\eta)\right).
$$

Here $q\le X/2$, $\eta\ge1/X$, and the factor $\log(2/\eta)$
in the linear terms has been absorbed into $X^\varepsilon$.
All weights are nonnegative. Crucially the same original denominators
are used on both sides, even for points of the upper weight outside $I$.

$$
\frac{J_{w_-}}{1+q/X}\le
 Q_q=\frac1X\sum_a\frac{T_0(a)T_2(a)}{N_a}
 \le\frac{J_{w_+}}{1-q/X}.
$$

If $t<1/8$, take $\eta=t$. Then

$$
|Q_q-S(q)|\ll_\varepsilon X^{-1/2+\varepsilon}
 +t\log^2(2/t). \tag{7}
$$

In particular $q=o(X/\log^2 X)$ suffices for $o(1)$ residual error
for the band. Solving (3) for the signed quadratic remainder gives
the same right-hand side as (7) for $|\langle D_0,D_2\rangle|$, since
the first orders have subpolynomial modulus cost and $q/X\le t$.
The argument uses positivity of the uncentered product. The two
sharp squared norms require a separate estimate.

To estimate the norm, sandwich $E_h(a)$ instead. Its absolute value
is at most the sum of both absolute smooth discrepancies plus
$2\eta M F_h(a)$. Using $\sum_aF_h^2=qA$ in the fiber inequality gives

$$
\|D_h\|^2\ll t\log^2(2/\eta)+A\eta^2+A(q/X)^2
 +q\omega(q)\log^2(4X)/X^2 .
$$

Taking $\eta=\sqrt{t/A}$ for small $t$ gives vanishing energy if
$t\log^2(2A/t)\to0$, in particular for every fixed $B>2$ when
$q\le X/\log^B X$. Conversely $\|PL_0\|^2\ge
\sum_I\Lambda(n)^2/(X(M+1))\ge(1-o(1))q\log X/(X+q)$
by positivity and the prime number theorem, whereas
$\|F_0\|^2\le(1+q/X)A$. If $q\log X/(XA)\to\infty$, the squared
row error diverges by the reverse triangle inequality. This lower
bound concerns one row and does not constrain the sign of (3).

## 5. Choosing a primorial

For $q=\prod_{p\le y}p$, the exact test uses $\vartheta(y)=\log q$.

| Guarantee for the band | Sufficient condition |
| --- | --- |
| $O_\varepsilon(X^{-1/2+\varepsilon})$ for every $\varepsilon>0$ | $\vartheta(y)\le(1/2+o(1))\log X$ |
| Sharp Parseval error $o(1)$ | $\log X-\vartheta(y)-4\log\log X\to+\infty$ |
| Positive product error $o(1)$ | $\log X-\vartheta(y)-2\log\log X\to+\infty$ |

One may take the largest primorial at most $\sqrt X$ or
$X/(\log^2 X\,H(X))$ with $H\to\infty$ and $\log H=o(\log X)$.
The corresponding last primes are asymptotic to $\tfrac12\log X$
and $\log X$ by the prime number theorem. Substituting $y$ for
$\vartheta(y)$ inside the additive tests is unjustified. These
are sufficient schedules, with no claim of optimality.

For example the last prime under the cap $X/\log^B X$, $B>3$,
is $y\sim\log X$. With $S_\infty=2C_2$, partial summation of the
prime number theorem gives
$\sum_{p>y}(p-1)^{-2}\sim1/(y\log y)$, so
$S(q)-S_\infty\sim S_\infty/(y\log y)$. The bound in (7) is then
$o(1/(y\log y))$. Even the test $r_q>-S_\infty$ would demand at
least $(S_\infty-o(1))X/(\log^3 X\log\log X)$ twins in that block.
The sign of this small bias matters.

### An adaptive extension with a primorial divisor

If a squarefree multiple of a growing primorial is allowed, the
Barban–Davenport–Halberstam theorem gives a further selection result.
Use [Lewko and Lewko, Theorem 1](https://arxiv.org/pdf/1111.6190#page=1)
for the classical mean-square estimate. Suppose
$X/\log^4 X\le Q=o(X/\log X)$ and choose a primorial $P_*$ tending
to infinity so slowly that $P_*^2 Q\log X/X\to0$. There are
$\gg Q/P_*^2$ squarefree $q=P_*k\in[Q,2Q]$ with $k\equiv1\bmod P_*$.
Indeed, of $Q/P_*^2+O(1)$ candidates the number divisible in $k$
by some $p^2$, $p\nmid P_*$, is at most
$(Q/P_*^2)\sum_p p^{-2}+O(\sqrt{2Q/P_*})$ by CRT.
The series is bounded above by $\zeta(2)-1<1$.

Apply the mean-square theorem with modulus cutoff $2Q$ separately
at $X,2X,X+2,2X+2$ (exponent 5 suffices). Subtract endpoints and
use the translated unit permutation. The sum over moduli of both
unit energies is $O(XQ\log X)$. One candidate thus has combined
unit energy $O(P_*^2X\log X)$. The nonunit and rounding terms of
(2) still tend to zero after normalization, using the $\omega(q)$
version for nonunits. Hence both squared row errors vanish.
The first orders in (3) use GRH as before, and $S(q)\to S_\infty$
by the growing primorial divisor. This does not pick out any prescribed
primorial or prove a lower bound for a single shift.

## 6. A signed average in the range of very large moduli

There is a direct way to see what averaging can remove. Here use
$U(n)=1_{n\ {\rm prime}}\log n$, $U_h(n)=U(n+h)$ and set
$B_q=\langle P U_0,P U_2\rangle$, $R_q=W_X-B_q$.
Take an integer $K\ge4$, a primorial $m$ containing all primes
through $K$, and $mK=X^{o(1)}$. Average uniformly over *all*
$q=m\ell$ in $[X/K,2X/K]$, allowing repeated factors. Write
$N_q(n)=|I\cap(n+q\mathbb Z)|$, $H(n)=\operatorname{Avg}_q 1/N_q(n)$.
Then under GRH

$$
\operatorname{Avg}_q R_q =
\frac1X\sum_{n\in I}(1-H(n))
  \left(U(n)U(n+2)-S(m)\right)+O(X^{-1/2+o(1)}). \tag{8}
$$

To prove this, expand $B_q$ as
$X^{-1}\sum_{n\in I}U(n)\sum_{|j|\le K}
1_I(n+jq)U(n+jq+2)/N_q(n)$. The $j=0$ term gives the
exact pair weight times $H(n)$. For each $j\ne0$ and fixed $n$,
the weight $1_I(n+jm\ell)/N_{m\ell}(n)$ is constant on $O(K)$
integer intervals in $\ell$. Indeed each condition $n+im\ell\in I$,
$|i|\le K$, changes at most twice. On an interval of length $s$
with nonzero weight the arguments form $s$ consecutive terms of one
progression modulo $d=|j|m$, in either order. Replace $U(n+jm\ell+2)$
in that sum by $d\,1_{(n+2,d)=1}/\varphi(d)$, with total error
$O(\sqrt X\log^2(6dX))$ per piece by subtracting the GRH endpoint
bounds and removing higher powers. One may take the endpoints to
be the largest argument and the smallest minus $d$. Both have
size comparable with $X$. A nonunit progression has no primes here.
Dividing by $\asymp X/(Km)$ choices, summing over $j$, and taking
the $U(n)$-weighted mean costs $X^{-1/2+o(1)}$.

Return to fixed $q,j$. The same weight has $O(K)$ pieces in $n$.
On each piece replace $U(n)d\,1_{(n+2,d)=1}/\varphi(d)$ by its
mean $S(d)=S(m)$, by applying the endpoint estimate to each
class modulo $d$ and using the fact that $d$ has exactly the prime
divisors of $m$. All factors in $K,d$ cost $X^{o(1)}$ in total.
The nonzero $j$ weights sum to $1-1/N_q(n)$ exactly. This proves (8).

In particular $1-H(n)\ge1/2$. If $K\to\infty$ then
$H(n)=O(1/K)$ uniformly. The average can reach $q\asymp X/K$ for
arbitrarily slowly growing $K$. It prices the distinct positions
while retaining the original pair term at the same position.
The conclusion concerns the signed average alone. Individual moduli
and absolute deviations require further control.

## 7. What remains for TP-01, TP-02 and TP-06

Write $\lambda_X=\log^2 X/X$. The block contains a twin start
if and only if $W_X>\lambda_X/2$, since one pair contributes
at least $\lambda_X$. Equation (4) gives

$$
Z_q=r_q+Q_q-\mathcal L_X/X,\qquad
|Z_q-W_X|\le 2e\left(X^{-1}\sum_I(L_0+L_2)+e\right).
$$

This is the finite test in `corrected_hit_iff` when the right side is
strictly below $\lambda_X/2$. For the existing band it is $O(1/X)$
uniformly in $q$, hence eventually small enough. Even the crude
elementary bound $2e(2\log(2X+2)+e)$ suffices for that conclusion.
The Lean declarations `band_hit_eventually` and `twins_iff_band` give
the eventual test for every modulus and the cofinal equivalence for any
positive modulus schedule. They use the existing band theorem without a
zero-line assumption. The actual projected product must be retained
or controlled to the same precision. The bound $O(\log X/\sqrt X)$ on the absolute
normalized leakage is also too large, so use the exact correction
in [leakage_exact](TwinPowerTransfer.lean).

For prime-only rows the criterion is just
$R_q>-B_q+\lambda_X/2$. In (8) the weighted hit contributes
at least $\lambda_X/2$ before the error. The error budget there
is much larger. Moreover, refining a modulus $q\mid q'$ only moves
mass between $R_q$ and $B_q$. In exact arithmetic
$R_{q'}-R_q=-\langle(P_{q'}-P_q)U_0,(P_{q'}-P_q)U_2\rangle$,
because the two projections are nested. Thus forming differences
of these signed tests eliminates $W_X$ identically.

Here is a limitation of using only the sizes of character twists.
In the comparison from [PrimorialProjection.md](PrimorialProjection.md)
orient every twin edge with start $p>3$ by an independent fair sign,
doubling one endpoint weight and zeroing the other. Edges are disjoint
by reduction modulo three. Leave other values, including all higher
prime powers, unchanged. At a prefix $N$, a character twist changes by
a signed sum with coefficients

$$
c_p=1_{p\le N}\chi(p)\log p-1_{p+2\le N}\chi(p+2)\log(p+2).
$$

Chebyshev gives $\sum |c_p|^2\le 2\sum_{p\le N}\log^2p\ll N\log(2N)$.
The exponential moment bound $\cosh v\le e^{v^2/2}$ applied to real
and imaginary parts gives probability at most
$4\exp(-cD^2\log^2(2qN)/\log(2N))$ for a change exceeding
$D\sqrt N\log(2qN)$. Choose $D$ sufficiently large. The sum over
$N\ge2$, $q\ge1$ and at most $q$ characters per modulus converges.
There is a single orientation obeying this bound simultaneously, after
enlarging the constant for finitely many exceptions. Partial summation
preserves the bound for the smooth weights above since their total
variations are bounded. All sufficiently large prime-pair products in
this model vanish. This comparison changes the prime weights. It
does not supply another von Mangoldt function or decide the logical
consequences of the zero hypotheses for the actual Euler products.

The estimates give no cofinal positive lower bound for the TP-01
inverse Fourier statistic $E_d(X)$ in its own normalization. They
control the TP-02 baseline and quadratic correction, while the
one-sided inequality for the true residual is still open. No
equivalence of a fixed positive limiting margin with TP-06 is used.
A fixed positive margin would demand order $X/\log^2 X$ twin starts
on a subsequence, far more than one.
