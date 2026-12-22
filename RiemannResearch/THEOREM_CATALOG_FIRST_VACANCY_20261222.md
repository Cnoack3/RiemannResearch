# A logarithmic taper for the first Pareto vacancy

**22 December 2026 · Conditional reduction.** The sharp upper bound and
simplicity remain open under RH and GRH. The estimates below use RH for
zeta. None requires a Dirichlet character estimate, a simplicity assumption,
pair correlation, or a model for the locations of zeros.

## Results and dependencies

The target from *Pareto Holes*, §§13–14 (the supplied revision), is

$$
 \liminf_{N\to\infty}(\log N)q_N(1)\le c,\qquad
 c=\log\frac{27}{4\pi}-\gamma_E=0.1875969541335\ldots.
$$

The new sufficient estimate on paper is a **finite Möbius estimate**.
Put $M(x)=\sum_{d\le x}\mu(d)$ and extend
$m_Y(u)={\bf1}_{[0,Y]}(u)e^{-u/2}M(e^u)$ by zero to the real line. Set

$$
 Q(Y)=\int_{\mathbb R}|m_Y(u)|^2\,du+
 \sum_{j=0}^{\lceil4Y/\log 2\rceil}2^{j/2}
 \int_{\mathbb R}|m_Y(u+2^{-j})-m_Y(u)|^2\,du.
$$

It suffices to show

$$
 \boxed{\liminf_{Y\to\infty} Q(Y)/Y^3=0.}\tag{A}
$$

For fixed $Y$ these are finite elementary sums. Split at $0,Y,\log d$
for $d\le e^Y$ and their translates by $-2^{-j}$. On each resulting
interval the integrand is a constant times $e^{-u}$. In particular (A)
mentions neither the vacancy nor any zero. The price of this formulation
is control of increments as well as the usual Mertens second moment.
No necessity for (A) is asserted.

There are two routes to the simplicity conclusion. The first uses the
paper's simultaneous lower bound once the target is reached. The second,
used in the proof of sufficiency of (A), tests the tail at each fixed
zero **before** identifying the leading constant. This order avoids
assuming a linear rather than quadratic multiplicity in a mean square.

## Lean statements

[IntegerDPPSharpVacancy.lean](RH/IntegerDPPSharpVacancy.lean) uses
the namespace RiemannResearch.RH.Pareto.IntegerDPP.SharpVacancy.
The finite space at stage $n$ has conductors $2,\dots,n+1$. Thus
$\mathrm{cost}(n)=\log(n+1)q_{n+1}(1)$. All first-site vectors in the
module are unnormalized, with norm squared $1/2$.

| Declaration | Content | Inputs beyond definitions |
|---|---|---|
| trial_identity | Exact vacancy plus the squared distance to the best fit | Membership of the trial |
| upper_iff_gram | Cofinal upper bound iff strict finite signed Gram inequalities | None |
| upper_of_liminf, liminf_le | Convert between ordinary real liminf and the cofinal formulation | Cofinal boundedness in the first direction, to avoid a totalized unbounded real liminf |
| corrected_mem, corrected_value | Legality and exact floor formula, with the endpoint term | Size and positivity of conductors as specified |
| meanTrial_mem, upper_of_taper | Average of logarithmic Möbius trials and a sufficient split of the residual | The split estimate TaperWindows for the upper bound |
| one_zero_budget | A specified zero of order $m$ costs an extra $m(m-1)w_\rho$ | RH, FiniteLower, LinearMass, Upper |
| sharp_and_simple, sharp_and_simple_of_taper | Equality of the liminf and simplicity of every nontrivial zero | RH, FiniteLower, LinearMass, and GramWindows or TaperWindows at $c$ |

Here $w_\rho=2|(1-2^{-\rho})/\rho|^2>0$. FiniteLower requires, for
every finite set of distinct nontrivial zeros, the eventual lower bound
$\sum m_\rho^2 w_\rho\le\mathrm{cost}(n)+\epsilon$ for every positive
$\epsilon$. LinearMass is $\sum m_\rho w_\rho=c$, both signs included.
These are the analytic inputs from *Pareto Holes* (17)–(21). They
remain hypotheses of the Lean declarations. For any chosen zero, let the
finite sets increase while retaining that zero. Its extra charge survives
the limit. No density-one assertion can replace this argument.

For a finite signed trial with source $S$ and full tail energy $E>0$,
GramWindows asks for arbitrarily large $n$ with

$$
 2\log(n+1) E < (c+\epsilon)(S^2+2E)
$$

for every $\epsilon>0$. The reverse implication uses the actual inverse
Gram optimizer. All off-diagonal terms in $E$ are retained. This is an
exact reformulation. The construction below gives a different, sufficient
arithmetic condition. All steps from (A) to the split estimate are on paper.

## The legal trial and its exact head

Identify sequences with their lifts $f(\lfloor x\rfloor)$ on $[1,\infty)$
with measure $dx/x^2$. The norm is precisely the weighted sequence norm
with weights $1/[k(k+1)]$. Write $e={\bf1}_{[1,2)}$ and
$g_d(k)=\{k/d\}$, so $g_1=0$. For $y>0$, put $r=e^y$, $D=\lfloor r\rfloor$,
$K=2D$, $a_d=\mu(d)(y-\log d)$, and $V_r(s)=\sum_{d\le D}a_d d^{-s}$.
Take the legal vector

$$
 H_r=\sum_{d\le D}a_d(g_{2d}-g_d)+\tfrac K2(V_r(1)-1)g_K.
$$

The last term absorbs the drift exactly, independent of how well $V_r(1)$
approximates one. The identity checked in Lean works for arbitrary weights

$$
 H_r(k)=-\tfrac k2+
 \sum_{d\le D}a_d\left(\lfloor k/d\rfloor-\lfloor k/(2d)\rfloor\right)
 -\tfrac K2(V_r(1)-1)\lfloor k/K\rfloor.                         \tag{1}
$$

Put $\psi(x)=\sum_{n\le x}\Lambda(n)$, with zero below one.
The divisor identity $\sum_{d\mid n}a_d=y{\bf1}_{n=1}+\Lambda(n)$
for $n\le D$ follows by differentiating the Möbius convolution, or
by expanding $\log(n/d)$. Since $K\ge r$, for $1\le x<r$ equation (1)
becomes

$$
 H_r(\lfloor x\rfloor)=y e(x)+W(x),\qquad
 W(x)=\psi(x)-\psi(x/2)-\tfrac12\lfloor x\rfloor .                 \tag{2}
$$

This is the summatory von Mangoldt part of the construction. In particular
the head of the residual $e-H_r/y$ is exactly $-W/y$. The cutoff step at
$2$ is responsible for the factor $1-2^{-s}$.

## Two prefix limits under RH

Put $h(\rho)=(1-2^{-\rho})/\rho$ and let $\rho=1/2+i\gamma$ run
over distinct nontrivial zeros of both signs. Then

$$
 -\frac1y\int_1^{e^y} W(x)x^{-\rho-1}dx\longrightarrow m_\rho h(\rho),
 \qquad
 \frac2y\int_1^{e^y}|W(x)|^2\frac{dx}{x^2}\longrightarrow
 C_2=\sum_\rho 2m_\rho^2|h(\rho)|^2 .                          \tag{3}
$$

Indeed, for $u\ge\log 4$ the von Mangoldt explicit formula gives almost
everywhere
$e^{-u/2}W(e^u)=-\sum_\rho m_\rho h(\rho)e^{i\gamma u}+O(e^{-u/2})$.
Rounding the linear term changes the bounded unscaled error by at most
$1/2$. The series is taken by symmetric height truncation.

To justify both limits, majorize any unit interval by a translate of
one fixed nonnegative smooth compactly supported function. Squaring a
finite tail and integrating bounds its local squared norm by a constant
times $\sum_{j,k} b_j b_k (1+|j-k|)^{-2}$, where $b_j$ sums the absolute
coefficients in $[j,j+1)$. The local zero count with multiplicities gives
$b_j\ll\log(2+|j|)/(1+|j|)$. The displayed double sum is bounded by a
constant times $\sum b_j^2$ by convolution, and this tends to zero for
tails uniformly in the interval. The local $L^2$ limit agrees with the
explicit formula almost everywhere by subsequence extraction. Finite
exponentials have the asserted mean and mean square by integration.
Cauchy–Schwarz and the uniform local bound let the cutoff tend to infinity.
This argument groups coincident ordinates before squaring.

## Why the finite increments control the trial tails

Use the Fourier transform with phase $e^{-ivu}$. We first record
$\|m_Y\|_{H^{1/4}}^2\ll Q(Y)+O(e^{-Y})$ with the inhomogeneous norm.
For $|v|>1$ choose $j=\lfloor\log_2|v|\rfloor$, so
$|e^{iv2^{-j}}-1|$ is bounded away from zero and $2^{j/2}\asymp |v|^{1/2}$.
Plancherel gives the bound using the infinite series of increments, and
the ordinary squared norm covers $|v|\le1$. To truncate, both the supremum
and total variation of $m_Y$ are $O(e^{Y/2})$ by the trivial bound on $M$,
the exponential factors and the sum of jump sizes. Therefore
$\|\Delta_h m_Y\|_2^2\le 2\|m_Y\|_\infty h\,\mathrm{Var}(m_Y)\ll h e^Y$.
The discarded terms cost $O(e^{-Y})$.

Fix $0<\delta<1/4$, $\lambda=1/8$, $\sigma=1/2-\lambda=3/8$,
$s=\sigma+it$. Define the weighted squared tail

$$
 B_y=\int_{e^y}^\infty |H_{e^y}(\lfloor x\rfloor)|^2
                 (x/e^y)^{2\lambda}\frac{dx}{x^2}.
$$

We claim

$$
 \int_0^{(1-\delta)Y} B_y\,dy \ll_\delta 1+Q(Y).                  \tag{4}
$$

For $\Re s>1$, integrate the floors in (1), including $\lfloor x\rfloor$
in its first term. Since $H_r$ is a bounded sequence for each fixed $r$,
continuation to $\Re s>0$ gives

$$
 \int_1^\infty H_r(\lfloor x\rfloor)x^{-s-1}dx =
 \frac{\zeta(s)}s\left[(1-2^{-s})V_r(s)-\tfrac12
               -\tfrac12 K^{1-s}(V_r(1)-1)\right].              \tag{5}
$$

The bracket vanishes at one. In particular the full transform at any
nontrivial zero vanishes. Mellin–Plancherel bounds $B_y$ by the squared
$L^2(dt/(2\pi))$ norm of (5) times $e^{-2\lambda y}$, extending the
physical integral to all $x\ge1$. Under RH the functional equation and
Lindelöf bound at $5/8$ give
$|\zeta(s)/s|^2\ll (1+|t|)^{-3/2}$. The constant term is thus harmless.

For the main term, partial summation gives, for $0<y<Y$,

$$
 e^{(s-1/2)y}V_{e^y}(s)=
 \int_0^\infty e^{(s-1/2)u}(1+su)m_Y(y-u)\,du .
$$

Extend the convolution on the right to the whole real line in $y$.
Its Fourier multiplier is $(1/2+iv)/(\lambda+i(v-t))^2$.
After multiplication by $\zeta(s)/s$ and integration in $t$, the squared
multiplier is bounded by

$$
 C(1+v^2)\int_{\mathbb R}\frac{(1+|t|)^{-3/2}}
                {(\lambda^2+(v-t)^2)^2}\,dt \ll (1+v^2)^{1/4}.
$$

For large $|v|$, split at $|t|=|v|/2$. The inner part gains $O(|v|^{-4})$
inside the integral, the outer part gains $O(|v|^{-3/2})$.
Plancherel in $y$ proves the desired bound for this term.

Finally $K\le2e^y$ gives $e^{-\lambda y}K^{1-\sigma}\ll e^{y/2}$.
Under RH, $M(x)\ll_\eta x^{1/2+\eta}$ for every $\eta>0$. Thus the
Dirichlet series for $1/\zeta$ and its derivative at one give
$\sum\mu(d)/d=0$ and $\sum\mu(d)\log d/d=-1$. Partial summation of
the omitted terms yields the exact compensator

$$
 e^{y/2}(V_{e^y}(1)-1)=
 \int_0^\infty e^{-u/2}(u-1)e^{-(y+u)/2}M(e^{y+u})\,du .
$$

Replacing the last two factors by $m_Y(y+u)$ costs
$O_\delta((1+Y)e^{-\delta Y/4})$ for $y\le(1-\delta)Y$, using
$\eta=\delta/4$. The truncated convolution costs $O(\|m_Y\|_2)$ in
$L^2(dy)$ by the integrable kernel. This proves (4), including the drift.

## A finite average saves one logarithm

Take any sequence in (A) with $Y\to\infty$. Write $a=1-2\delta$,
$b=1-\delta$, $J=\lfloor\delta Y\rfloor$. For $0\le j<J$ choose
$y_j$ in the unit interval starting at $aY+j$ with $B_{y_j}$ at most
twice its integral on that interval. This also works for a zero integral.
By (4), $\sum_j B_{y_j}=o(Y^3)$. Put $r_j=e^{y_j}$ and
$N=2\lfloor e^{bY}\rfloor$. The average

$$
 f=J^{-1}\sum_j H_{r_j}/y_j
$$

is in the legal span through $N$. Write $e-f=p+t$ with

$$
 p(x)=-\frac{W(x)}{J}\sum_{j:x<r_j}\frac1{y_j},\qquad
 t(x)=-\frac1J\sum_{j:r_j\le x}\frac{H_{r_j}(\lfloor x\rfloor)}{y_j}.
$$

For each $x$, $\sum_{j:y_j\le\log x} e^{-2\lambda(\log x-y_j)}$
is uniformly bounded by a geometric series, since there is one point per
unit cell. Weighted Cauchy–Schwarz therefore gives

$$
 \|t\|^2 \ll \frac1{J^2(aY)^2}\sum_j B_{y_j}=o(1/Y).                \tag{6}
$$

This is why a cubic little-oh in (A) suffices. A bound for one selected
cutoff obtained by ordinary averaging would lose this extra factor of $J$.

There is a small distinction between continuous cutoffs and the step
Hilbert space. For the split in Lean, apply the orthogonal projection
onto step functions to $p,t$ after this calculation. The sum is unchanged
because $e-f$ is a step function. Both squared norms can only decrease.
For the Mellin test below use the original, unprojected $p,t$.

## Simplicity first, then the sharp cost

Fix any nontrivial zero $\rho$. By (5), the full Mellin value of $e-f$
at $\rho$ is $h(\rho)$ exactly. The value for $p$ tends to $m_\rho h(\rho)$
by (3), uniformly over the selected heights as their minimum tends to
infinity. For $t$ on $[1,e^{2Y}]$ the absolute value of the pairing is at
most $\sqrt{2Y}\|t\|=o(1)$ by (6). Beyond $e^{2Y}$ each trial is a sum
of bounded fractions, hence $\|H_{e^y}\|_\infty\ll e^y(1+y)^2$ by the
trivial coefficient bound. This last pairing is $O_\delta(Y e^{-\delta Y})$.
We conclude

$$
 (m_\rho-1)h(\rho)=0.
$$

Since $|2^{-\rho}|=2^{-1/2}<1$, this excludes every multiple zero. No
uniformity with respect to $\rho$ was needed.

Now $C_2=\sum_\rho m_\rho w_\rho=c$ by the linear mass computation in
*Pareto Holes*. Jensen's inequality and (3) give

$$
 2\log N\,\|p\|^2
 \le \frac{\log N}{J}\sum_j\frac{c+o(1)}{y_j}
 \le \frac{1-\delta}{1-2\delta}\,c+o(1).
$$

By (6) the scaled squared tail vanishes. For any tolerance choose
$\delta$ small first, then $Y$ large on the good subsequence. After
the step projection this gives TaperWindows at $c$. The projection
inequality proves the requested upper estimate. The simultaneous
lower bound from the paper gives equality.

## Why the power three is critical

There is an independent obstruction. A fixed zero $\rho$ on the critical
line of order $m$ forces, for every sufficiently large $Y$,

$$
 Q(Y)\ge\int_0^Y |M(e^u)|^2 e^{-u}du\gg_\rho Y^{2m-1}.          \tag{7}
$$

Here is a direct proof. Fix a smooth function $\chi$ on $[0,\infty)$
equal to one near zero and supported in $[0,1)$. Let

$$
 L(t)=e^{-\rho t}\big((1-\rho)\chi(t/Y)+Y^{-1}\chi'(t/Y)\big).
$$

Integrate $\sum_{n\le e^t} M(e^t/n)=1$ against $L(t)$ on $[0,Y]$. The
right hand side tends to $(1-\rho)/\rho\ne0$. The left hand side is
$\int_0^Y M(e^u) R(u)du$, where $R(u)=\sum_{n\ge1}L(u+\log n)$.
Euler summation and integration of the exact derivative of
$e^{(1-\rho)v}\chi((u+v)/Y)$ give

$$
 R(u)=L(u)-e^{-\rho u}\chi(u/Y)+
       \int_0^\infty\{e^v\}L'(u+v)\,dv .
$$

Taylor-expand each cutoff derivative about $u/Y$, retaining the total
powers $Y^{-j}$ for $j<m$. The coefficient of
$e^{-\rho u}\chi^{(j)}(u/Y)/(Y^j j!)$ is
$(-\partial_\rho)^j[(1-\rho)\zeta(\rho)]$. To see this, substitute the
formal exponential $e^{zv}$ for the translated cutoff in the expansion,
so differentiation of the cutoff contributes $z$. The resulting generating
function is $(1-\rho+z)\zeta(\rho-z)$ by
$\zeta(s)=s/(s-1)-s\int_0^\infty\{e^v\}e^{-sv}dv$.
All retained coefficients vanish. The Taylor remainder is uniformly
$O_\rho(e^{-u/2}Y^{-m})$ since all polynomial moments against $e^{-v/2}dv$
are finite. Cauchy–Schwarz gives (7). Even a single double zero would
require a positive cubic lower bound, so a big-O cubic estimate alone
would leave precisely this obstruction.

## Open arithmetic step and comparisons

The missing result is (A), or an independent construction of the signed
Gram windows. RH gives $M(x)\ll_\eta x^{1/2+\eta}$ at fixed $\eta$.
In logarithmic coordinates this allows exponential growth and does not
yield the cubic saving above. Applying GRH to characters includes the
principal character case and supplies no such saving in this argument.
Any proof invoking a finite inverse-derivative moment at all zeros must
first address how repeated zeros are handled.

- The supplied *Pareto Holes*, research note dated 21 December 2026,
  §§5, 13 and 14, gives the earlier upper estimate, the simultaneous
  Mellin lower estimate and the evaluated first-site constant.
- [Bettin, Conrey and Farmer](https://arxiv.org/abs/1211.5191) study the
  related Nyman–Beurling distance using a logarithmic taper under an
  additional inverse-derivative moment. This is motivation for the weights.
- [Ng](https://arxiv.org/abs/math/0310381) treats the summatory Möbius
  function under RH and an additional negative-moment hypothesis. Condition
  (A) above includes a finite increment term and uses a cofinal cubic scale.
  The quoted papers do not provide (A) here.
