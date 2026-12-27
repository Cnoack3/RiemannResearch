# Majority coefficients, Fourier precision and one-pair detection

This note continues [Mellin window majority](MELLIN_WINDOW_MAJORITY.md)
and [inverse-square detection](MELLIN_INVERSE_SQUARE.md). The goal is
infinitely many twin starts (Mixed TP-06). All logarithms are natural.
The user supplied the derivative proposal. The earlier window note already
has the equivalent collected formula and leading mass asymptotic. The
finite two-sided bounds, optimization and one-pair comparisons below
separate those statements from what the arithmetic would have to supply.

## 1. Finite identities and bounds

Write $B_k^*(r)=B_{2k+1}(r)$ for the strict binomial majority,
$C_k=\binom{2k}k$, $D_k=\binom{2k+1}k$,
$g(r)=r(1-r)$ and $q(r)=4g(r)$. In particular
$(k+1)D_k=(2k+1)C_k$ and $C_{k+1}=2D_k$.
By the product rule, the two differentiated parts of consecutive
binomial terms cancel, leaving the term at the lower boundary.
Equivalently differentiate the exact two-trial increment inductively.
Thus
$$
(B_k^*)'(r)=(2k+1)C_k g(r)^k,\qquad
B_k^*(r)=\sum_{j=0}^k c_{k,j}r^{k+1+j},\qquad
c_{k,j}=(-1)^j\frac{(2k+1)C_k\binom{k}j}{k+1+j}.
$$
Indeed, expand $(1-r)^k$ and integrate from zero, where the polynomial
vanishes. This identity holds for every real $r$. Factorial cancellation
gives the earlier $\binom{2k+1}{k+1+j}\binom{k+j}k$ for the magnitude.

The absolute mass is exactly
$$
A_k=\sum_{j=0}^k|c_{k,j}|=(2k+1)C_k
\sum_{j=0}^k\frac{\binom{k}j}{k+1+j}
=(-1)^{k+1}B_k^*(-1).
$$
The last equality uses alignment of every monomial at $-1$. Substitution
in $B^*_{k+1}-B^*_k=D_k(2r-1)g(r)^{k+1}$ gives
$$
 A_0=1,\qquad A_{k+1}+A_k=6\,2^k D_k.
$$
In particular
$$
\boxed{\frac23\,2^kD_k\le A_k\le\frac43\,2^k C_k
\le\frac{4\,8^k}{3\sqrt{3k+1}}.}
$$
For induction the lower bound at $k$ gives the upper at $k+1$.
The upper at $k$ gives the lower at $k+1$ by
$4D_{k+1}+4C_k\le18D_k$. Multiplying the slack by $(k+2)(2k+1)$
gives $(14k+4)D_k$. Both claims hold at zero. Similarly
$(3k+1)C_k^2\le16^k$ follows from $C_{k+1}/C_k=2(2k+1)/(k+1)$
and $16(k+1)^2(3k+1)-4(3k+4)(2k+1)^2=4k$.
The two bounds squeeze $A_k/(2^k C_k)$ to $4/3$. Stirling gives
$A_k\sim4\,8^k/(3\sqrt{\pi k})$. The exponential rate and the leading
constant are sharp. For the sharper finite upper bound one can use
Jensen on $1/(k+1+J)$, $J\sim\mathrm{Bin}(k,1/2)$, to get
$A_k/(2^kC_k)\ge (4k+2)/(3k+2)$. Inserting this at $k-1$ in the
recurrence bounds the same ratio at $k\ge1$ by $(8k-3)/(6k-2)$.

One distinction affects comparisons. The old **bound** $3^{2k+1}$
is exponentially larger. The actual uncollected sum
$\sum_{i=k+1}^{2k+1}\binom{2k+1}i2^{2k+1-i}$ starts at $2^kD_k$,
and successive terms have ratios $(2k+1-i)/(2(i+1))\le1/2$.
Each fixed ratio from the start tends to $1/2$, so dominated convergence
gives an asymptotic $2^{k+1}D_k\sim3A_k$. Thus collection itself saves
an asymptotic factor of three over an exactly costed uncollected sum.

For $0<b<1/3$ write $e_k=B_k^*(b)$, $s=1-2b$, $g=g(b)$, $q=q(b)$.
[Paper-328's contraction](https://github.com/Cnoack3/RiemannResearch/commit/31c975c19ce75a555fff142b8eb53e8ba87e54f4)
and the exact deficit imply
$$
 e_k\le bq^k,\quad
 \Delta_k=e_k-e_{k+1}=sD_k g^{k+1},\quad
 \frac{\Delta_k}{s^2+q/(2k+4)}\le e_k\le\frac{\Delta_k}{s^2}.
$$
Indeed $\Delta_{i+1}/\Delta_i=q(1-1/(2i+4))$ increases to $q$.
Sum the two geometric comparisons from $i=k$ to infinity, using $e_i\to0$.
The upper bound also follows directly from $(1-q)e_k\le\Delta_k$.
Consequently
$$
e_k\sim\frac{2g}{s}\frac{q^k}{\sqrt{\pi k}},\qquad
b=7/64:\quad q=399/1024,\quad 2g/s=399/1600.
$$
Zero response gives zero exactly. Monotonicity and reflection give
$|B_k^*(r)-a|\le e_k$ whenever $r\in[0,1]$, $a\in\{0,1\}$ and $|r-a|\le b$.

## 2. Which degree buys the most precision?

Let $P=[X,9X/8]\cap\mathbb P$, $w_p=\log p$, $M=\sum_Pw_p$,
$D=\sum_Pw_p^2$, and $T=\sum_{q=p+2}w_pw_q$ on this window. Put
$$
 r_{pq}=\operatorname{sinc}^4\!\left(\frac{\pi}2(X\log(q/p)-2)\right),
\qquad F_j=\sum_{p,q\in P}w_pw_q r_{pq}^j,\qquad
 E_k^*=\sum_{j=0}^k c_{k,j}F_{k+1+j}.
$$
Here $\operatorname{sinc}(z)=\sin(z)/z$ with value one at zero.
These are ordered pairs. The box integral for $F_j$ uses the $4j$-fold
convolution of $2\mathbf1_{[-1/4,1/4]}$, multiplied by
$\cos(4\pi\xi)|\sum_P w_p p^{2\pi iX\xi}|^2$. Its angular cutoff is
$2\pi Xj$ and the integration measure in angular variables is $dt/(2\pi X)$.

For $\widetilde F_j=F_j+u_j$, write $a_{pq}=\mathbf1_{q=p+2}$
and $z_{pq}=|r_{pq}-a_{pq}|$. The signed equality is
$$
 \widetilde E_k^*-T
 =\sum_{p,q}w_pw_q(1-2a_{pq})B_k^*(z_{pq})
 +\sum_{j=0}^kc_{k,j}u_{k+1+j}.
$$
If $|u_j|\le\varepsilon$, $z_{pq}\le b=7/64$, the absolute error is at most
$$
 J_k=W e_k+\varepsilon A_k,\qquad W=M^2 .
$$
The second term is attained by errors with the coefficient signs. These
are separate adversarial absolute errors on *unnormalized* integrals.
Divide the budget and tolerances by the same normalization if using averages.
For a common perturbation of the spectral density, one instead integrates it
against the **collected** kernel. The earlier window note, equation (8),
gives $\|H_d\|_1=(2/\pi^2)\log d+O(1)$ before the cosine. There is no
exponential condition number implied for that model.

For any $W,\varepsilon>0$, choose the **first** integer $k\ge0$ such that
$$
 \varepsilon (A_{k+1}-A_k)\ \ge\ W\Delta_k .
$$
This is an exact global minimizer of this certificate, with a tie at
$k+1$ in case of equality. In fact $C_k\le D_k$ gives
$A_{k+1}\ge3A_k$ by the mass bounds and recurrence. Thus the mass increments
increase while the deficits decrease. The same test works at any $0<b<1/3$.
For $\varepsilon=0$ the infimum is zero, while $W=0$ makes $k=0$ optimal.

Conversely fix an allowed total error $\tau>0$. The largest certified
common tolerance at degree $2k+1$ is $(\tau-We_k)/A_k$ if the numerator
is nonnegative. Write $R_k=\Delta_k/(A_{k+1}-A_k)$ and $G_k=e_k+A_kR_k$.
For $W>0$ the first $k$ with $WG_k\le\tau$ maximizes this tolerance.
Cross multiplication shows the tolerance increases from $k$ to $k+1$
exactly when $WG_k>\tau$. Also
$G_k-G_{k+1}=A_{k+1}(R_k-R_{k+1})>0$, and $G_k\to0$.
These rules optimize a specified bound over majority degrees. They do
not assert an optimality theorem for all Fourier filters.

Put $H=\log(W/\tau)\to\infty$, $\alpha=-\log q$, $\beta=\log8/\alpha$.
Since $A_{k+1}/A_k\to8$, $\Delta_k/e_k\to1-q$, we have
$G_k/e_k\to1+(1-q)/7>1$. Hence at the optimizing index $We_k$ is
comparable to $\tau$ and bounded away from it on the low side. This gives
$$
 k=\frac{H-\tfrac12\log H}{\alpha}+O(1),\qquad
 \varepsilon_{\max}\asymp\tau(\tau/W)^\beta H^{(1+\beta)/2}.
$$
For fixed $\tau$ the prime number theorem gives $M\sim X/8$ and
$D\sim X\log X/8$. With $L=\log X$, the uniform comparison has
$d=2k+1=(4L-\log L)/\log(1024/399)+O(1)$.
The polynomial part of the admissible per-integral tolerance is
approximately $X^{-4.41256}$, compared with $X^{-4.66249}$ from $3^d$
at this same degree. The uniform argument loses the geometry of the window.

## 3. Window geometry changes the optimum

Let $U=9X/8$ and $L=\log X$. For the directed gap $h=q-p$ one has
$8|h|/9\le |X\log(q/p)|\le |h|$, with matching signs.
The diagonal vanishes. The window note bounds the maximum error by $1/12$
and the row and column sums of $z_{pq}$ by $1/6$. Consequently
$\sum w_pw_q z_{pq}\le D/6$ by $2w_pw_q\le w_p^2+w_q^2$.
There is a useful general strengthening of its equation (5). For
$0\le z\le b<1/3$,
$$
 B_k^*(z)\le z\frac{D_k}{1-2b}\,g(b)^k.
$$
This follows from the upper deficit bound since $g(z)\le z$ and
$g(z)\le g(b)$. Thus for absolute recovery one can replace $W e_k$
by $DD_k(11/144)^k/5$ using $b=1/12$. For fixed tolerance,
$k=(L+\frac12\log L)/\log(36/11)+O(1)$ suffices with a large enough
constant, compared with the original row bound $D(11/36)^k/6$.

For **infinitude** we can let a genuine hit provide its full logarithmic
scale. A twin contributes at least $(1-e_k(7/64))L^2\ge (57/64)L^2$.
It suffices to control the non-twin contribution $N_k$ when $T=0$.
At gap four the sinc argument lies in $[7\pi/9,\pi]$, so the maximum
response there is
$$
 a=\left(\frac{9\sin(2\pi/9)}{7\pi}\right)^4,\qquad
 \theta=4a(1-a),\qquad \alpha_4=\log(1/\theta).
$$
For the remaining nonzero non-twin gaps this argument has absolute value
at least $5$, so $r\le1/625<a$. Indeed $\sin(2\pi/9)>1/2$
and $\pi<22/7$. Thus $N_k\le DD_k g(a)^k/[6(1-2a)]$.
Without a sieve one may choose
$k=\lceil(L-\frac32\log L+C)/\alpha_4\rceil$.

A sharper comparison uses the localization in Mixed paper-238.
For $k\asymp L$ it gives
$$
 N_k\ll X\theta^k/k^{3/2}.
$$
Here is a derivation. For gap four set $t=U-q$. The repository's
[gapFour_window_variance](Analysis/MellinInverseSquare.lean) gives
$g(r)\le g(a)\exp(-128t/(27X))$. The deficit bound then gives
$B_k^*(r)\ll\theta^k\exp(-128kt/(27X))/\sqrt k$.
Split $t$ into slabs of length $H=X/k$. The total weight of prime pairs
of gap four in each slab is $O(H)$. To see uniformity in the translation,
apply [Green and Tao, Proposition 3.1(i),(iii)](https://arxiv.org/pdf/math/0405581#page=7)
to $n(n+4)$ with $N=\lceil2X\rceil$, $R=\lfloor H^{1/10}\rfloor$.
The forms are admissible and their discriminant is nonzero. Prime pairs
lie in the sifted set and their weights are $O(\log^2 R)$. Summing the
enveloping sieve over an interval costs $O(H+R^6)$ since each nonzero
reduced frequency with denominator $v\le R^2$ has coefficient $O(1)$
and an interval sum $O(v)$, with at most $v$ such frequencies per denominator.
Sum the exponentially decaying slab bounds. For the other gaps the row
estimate above at $b=1/625$ gives
$O(Dq(1/625)^k/\sqrt k)$, negligible since $q(1/625)<\theta$.
No lower-bound sieve input is used.

For the plain majority use
$$
 k=\left\lceil\frac{L-\tfrac72\log L+C}{\alpha_4}\right\rceil,\qquad
 A_k\varepsilon\le L^2/4 .
$$
Take $C$ sufficiently large to make $N_k\le L^2/4$ eventually.
An explicit asymptotic alternative is to replace $C$ by any slowly
diverging term such as $\log\log L$. A finite test requiring no implied
sieve constant is $D_k g(a)^k F_1\le (1-2a)L^2/4$ from the row inequality
applied only in the empty case. It also works with a certified upper bound
on $F_1$. For instance $F_1\le 7D/6$ even with twins, since the
off-target part is at most $D/6$ and the directed twin weights sum
to at most $D$ by the same two-squares inequality. With this bound,
take the first $k\ge0$ with
$
 14D D_k g(a)^k \le 3(1-2a)L^2 .
$
The left side decreases by a factor at most $\theta$ per step, while
$A_k$ increases. This is the smallest degree and largest admissible
per-integral tolerance for this particular equal error split and bound.
In either case
$$
 \boxed{\widetilde E_k^*>L^2/2\quad\Longleftrightarrow\quad T>0.}
$$
In fact the empty side is at most $L^2/2$ and the occupied side at least
$(57/64-1/4)L^2$. These are **absolute** thresholds and errors. The
localized schedule tolerates errors up to order
$X^{-\beta_4}L^{5/2+7\beta_4/2}$ where $\beta_4=\log8/\alpha_4$.

### A further saving from the signed adjacent degrees

Consider $S_k=E_{k+1}^*-\theta E_k^*$, the test of Mixed paper-328
with the endpoint cap in place of $(2/7)^4$. Its independent-error cost is
**exactly** $A_{k+1}+\theta A_k$, because subtraction makes overlapping
coefficients have matching signs. A twin contributes at least
$(57/64-\theta)L^2$. Every other summand is nonpositive. Its magnitude
gains another factor $1/k$ after summation, as follows.

For $r\le a$, put $y=q(r)$ and $m=\lfloor k/2\rfloor$, $h=k-m$.
The ratio of consecutive majority tails lies between $y(1-1/(2k+4))$
and $y$ by summing the deficit comparisons in section 1. Thus
$$
 0\le\theta B_k^*(r)-B_{k+1}^*(r)
 \le [(\theta-y)+y/(2k+4)] y^h B_m^*(r)
 \le \theta^{h+1}\left(\frac1{h+1}+\frac1{2k+4}\right) B_m^*(r).
$$
Use $(h+1)y^h(\theta-y)\le\theta^{h+1}-y^{h+1}$.
This also holds at $r=0$ without division. Summing and applying the
localized estimate at $m$ proves total negative magnitude
$O(X\theta^k/k^{5/2})$. Consequently
$$
 k=\left\lceil\frac{L-\tfrac92\log L+C}{\alpha_4}\right\rceil,\qquad
 (A_{k+1}+\theta A_k)\varepsilon\le L^2/4
$$
suffice for $\widetilde S_k>L^2/4\iff T>0$ eventually. Indeed one can
make the negative part at most $L^2/4$, and $57/64-\theta>3/4$.
The maximal degree used is $2k+3$. This gains a factor $L^{\beta_4}$
in admissible per-integral error over the previous plain majority schedule
up to multiplicative constants. Both schedules have leading slope
$2/\alpha_4\simeq0.505059$ and error exponent $\beta_4\simeq0.525121$.
These are sufficient bounds, with no assertion that gap-four pairs attain
the upper sieve estimate.

## 4. Comparisons for the full window

The slope is the coefficient of $\log X$ in the largest power used.
Lower-order terms and required error levels matter when interpreting it.

| Method | Target | Leading slope |
| --- | --- | ---: |
| [Majority note](MELLIN_WINDOW_MAJORITY.md), (2) | mass error $1/3$ | $8/\log(3/2)\simeq19.7304$ |
| Same, (3) | mass error $1/3$ | $4/\log(128/85)\simeq9.7709$ |
| Tilt (3) with PNT | fixed mass error | $2/\log(128/85)\simeq4.8854$ |
| Uniform contraction with PNT | fixed mass error | $4/\log(1024/399)\simeq4.2440$ |
| Row method (5) | fixed mass error | $2/\log(36/11)\simeq1.68688$ |
| [Inverse-square note](MELLIN_INVERSE_SQUARE.md) | $X^{-2}$ crossing | $42/25=1.68$ |
| Paper-238, localized | $X^{-2}$ crossing | $6/\alpha_4\simeq1.51518$ |
| Plain or signed majority, section 3 | one pair in any window | $2/\alpha_4\simeq0.50506$ |
| Paper-871, two raw moments | one pair in any window | $1/\log((57/64)/(16/2401))\simeq0.20428$ |
| Single raw moment below | cofinal detection only | $1/\log(1/a)\simeq0.18722$ |

The earlier [iterated cubic refinement](Analysis/MellinWindowRefinement.lean)
has error $\le M^2 2^{-2^n}/3$ at degree $3^n$, hence its fixed-error
schedule uses degree of order $L^{\log 3/\log 2}$.
For the inverse-square threshold, requiring $N_k=o(X^{-2})$ in
paper-238 gives $\alpha_4 k-3L+\tfrac32\log L\to+\infty$.
When comparing precision at fixed degree, independent errors consume
$3^d\varepsilon$ under the old bound and $A_k\varepsilon$ here.
The ratio of these bounds is asymptotic to
$(9/4)\sqrt{\pi k}(9/8)^k$. The same improvement does not follow for
the shared spectrum model.

**An infinitude-only alternative.** Paper-871 compares $F_{j+1}$
with $(16/2401)F_j$ using
$j=\lceil(L-\tfrac12\log L)/\log((57/64)/(16/2401))\rceil$.
If only cofinal detection is wanted, one can use just one raw integral.
Take
$$
 j=1+\left\lceil\frac{L-\log L}{\log(1/a)}\right\rceil,\qquad
 |\widetilde F_j-F_j|\le L^2/4 .
$$
In an empty window $F_j\le a^{j-1}D/6\le(1/48+o(1))L^2$.
At $X=p$ with $p,p+2$ prime, the window contains both for $p\ge16$ and
$0\le 2-X\log(1+2/X)\le2/X$ by integration. Hence
$1-r_{p,p+2}=O(X^{-2})$ and $r_{p,p+2}^j=1-o(1)$.
The one pair contributes $(1-o(1))L^2$ by itself. Therefore
$\widetilde F_j>L^2/2$ on unbounded windows is equivalent to infinitude.
The cost in the independent-error model is one. This argument allows the
reverse implication to select $X=p$ and does not give detection at
every location of a twin within a prescribed window.

## 5. The remaining sign

These estimates use no RH or GRH for detection. In particular, for
the signed test the exact inequality at a fixed window is that the twin
contribution exceed the magnitude of the aggregate non-twin contribution.
No precision estimate forces the existence of a twin contribution.

To see the obstruction at the scale of a single hit, use the GRH
projection from [the inverse-square note, section 3](MELLIN_INVERSE_SQUARE.md).
For any nonnegative weights equal to one on twins, let $W_0$ denote their
total and $L_0,L_2$ the respective prime marginals. Write $C$ for the
unweighted number of twins and assume the two variances are positive.
Exactly
$$
 C=\frac{L_0L_2}{W_0}
 +\frac{\sqrt{L_0L_2(W_0-L_0)(W_0-L_2)}}{W_0}\rho.
$$
Thus the missing inequality is the strict crossing
$$
 \rho>-\sqrt{\frac{L_0L_2}{(W_0-L_0)(W_0-L_2)}}
$$
on arbitrarily large windows. The projected marginal fractions tend
to $1/4$ in that argument. Even at the exact fractions $u,v$ with
$u+v\le1$, the four probabilities $(0,u,v,1-u-v)$ in the order
$(11,10,01,00)$ attain equality. This illustrates the limitation of
marginal information alone. The example only concerns two indicators. Whether RH and GRH imply
the required crossing for the actual primes remains unresolved. The gap between zero and
one hit in correlation units is of order $(\log X)^2/X$ here.
A fixed improvement over the limiting $-1/3$ asks for much more.
No Hardy–Littlewood asymptotic is required or assumed.

## Formal scope

In [MellinWindowCoefficients.lean](Analysis/MellinWindowCoefficients.lean),
namespace `RiemannResearch.Analysis.TwinMellinWindow`, the finite results are

* `majority_derivative`, `collected_powers`, `collectedMass_eq`,
  `collectedMass_eval`, `collectedMass_step`, `collectedMass_bounds` and
  `collectedMass_square` for the formula, recurrence and sharp-order estimates.
* `majority_tail_bounds`, `majority_399`, `collected_box`, `collected_stability`,
  `joint_budget` and `majorityCost_min` for the uniform error and global
  minimization from adjacent comparisons.
* `nontwin_response_cap`, `majority_hit_lower`, `majority_row_bound`,
  `majority_empty_bound` and `collected_detection` for the finite full-window
  criterion with first-moment and synthesis budgets.
* `adjacent_extremizer`, `majority_contraction_lower` and
  `majority_adjacent_gain` for sharpness of the signed synthesis cost and
  the scalar gain. The latter proves the bound with multiplier
  $2\theta^{h+1}/(h+1)$.

The Jensen refinement, asymptotics, localization, choice of schedules,
single-raw-moment comparison and GRH discussion are paper arguments.
Cofinal positivity for the actual primes remains open.
