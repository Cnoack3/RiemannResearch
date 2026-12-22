# Continuous Möbius energy, multiplicity and signed cancellation

We use RH throughout the zero analysis. The diagonal is unconditional.
All limits in $k$ run over the positive integers, with the height $H>0$
fixed first. This extends the [finite grid argument](THEOREM_CATALOG_HANKEL_STRICT_20261221.md).
No simplicity or spacing hypothesis enters the asymptotic.

## Statement

Put $L=k^2$, $I_k=(e^{L/2},e^{3L/2}]$ and
$$
 a_{k,n}=\frac{\mu(n)}{k\sqrt n}
 e^{-8(\log n-L)^2/L}\mathbf{1}_{I_k}(n),\quad
 A_k(t)=\sum_n a_{k,n}n^{-it},\qquad
 J_H(k)=k\int_0^H |A_k(t)|^2\,dt .
$$
These are exactly the weights in [HankelMobiusGrid](Analysis/HankelMobiusGrid.lean).
Write $D_k=k\sum_n a_{k,n}^2$. With $K_H(v)=\sin(Hv)/v$ for $v\ne0$
and $K_H(0)=H$, let
$$
 S_H(k)=k\sum_{n\ne m}a_{k,n}a_{k,m}K_H(\log(n/m)).
$$
The sum is ordered. Expansion, pairing the two orientations and integration give
$$
 J_H(k)=H D_k+S_H(k),\qquad S_H(k)\ge -H D_k. \tag{1}
$$
Keep the factor $k$ on both terms.

Suppose $H$ is not an ordinate. For each distinct positive ordinate
$\gamma<H$, set $\rho_\gamma=1/2+i\gamma$ and $m_\gamma=\operatorname{ord}_{\rho_\gamma}\zeta$.
Define $M=\max(\{1\}\cup\{m_\gamma:0<\gamma<H\})$ and $d=4(M-1)$. Then
$$
 \boxed{\frac{J_H(k)}{k^d}
 = C_H+O_H(k^{-2}),\qquad
 C_H=\frac{\pi^{3/2}}2
 \sum_{\substack{0<\gamma<H\\m_\gamma=M}}
 \left|\frac{M}{\zeta^{(M)}(\rho_\gamma)}\right|^2.} \tag{2}
$$
If the interval is empty the energy is exponentially small. If all its
zeros are simple the error in (2) is exponentially small as well.
Independently,
$$
 \boxed{ D_k=D+O(e^{-k^2/4}/k),\qquad D=\frac{3}{2\pi^{3/2}}.} \tag{3}
$$

## Uniform residue calculation

Extend $A_k$ to all positive integers at a cost $O(k^{-1}e^{-5L/4})$,
uniformly in $t$. Below the lower cutoff use
$\sum_{n\le x}n^{-1/2}\le2\sqrt{x}$ and the Gaussian bound $e^{-2L}$.
Above the upper cutoff use $e^{-2L}(n/e^{3L/2})^{-8}$ and sum the
resulting convergent power tail. Fourier inversion of a Gaussian on a
vertical line and the absolutely convergent reciprocal Dirichlet series
([DLMF §27.4](https://dlmf.nist.gov/27.4)) give, with $B=\sqrt{2\pi}/4$,
$$
 A_k(t)=\frac{B}{2\pi i}\int_{\Re w=1}
 \frac{\exp(Lw+Lw^2/32)}{\zeta(1/2+it+w)}\,dw+O(k^{-1}e^{-5L/4}).
$$
Indeed inversion of the numerator against $n^{-w}$ gives
$4e^{-8(\log n-L)^2/L}/\sqrt{2\pi L}$ before multiplication by $B$.
The Gaussian and $\sum n^{-3/2}<\infty$ justify the exchange.

Take a fixed non-ordinate $T>H+8$. Cut at $\Im(1/2+it+w)=\pm T$ and
move to $\Re w=-1/4$. In the $s=1/2+it+w$ plane the three moved sides
are compact and independent of $t$. Under RH the reciprocal is bounded
on them and extends with a zero at $s=1$. The real exponent divided by
$L$ is $\sigma+(\sigma^2-\tau^2)/32$ for $w=\sigma+i\tau$.
It is at most $-127/512$ on the left and $-31/32$ on the horizontals.
The original vertical tails obey the same exponential saving by Gaussian
integration and absolute convergence. All these bounds are uniform on
$[0,H]$. Only the finitely many nontrivial zeros with $|\gamma|<T$ are
crossed. There is no zero at $1/2$ since the alternating eta series is
strictly positive there and $1-\sqrt2\ne0$.

Write $c_{-\ell}$ for the Laurent coefficients of $1/\zeta$ at such a
zero of order $m$. Its residue contribution, including $B$, is exactly
$$
 B e^{iL\Delta-L\Delta^2/32} P_\gamma(L,\Delta),\qquad \Delta=\gamma-t,
$$
$$
 P_\gamma(L,\Delta)=\sum_{\ell=1}^{m} c_{-\ell}
 \sum_{b=0}^{\lfloor(\ell-1)/2\rfloor}
 \frac{L^{\ell-1-b}(1+i\Delta/16)^{\ell-1-2b}}
 {32^b\,b!\,(\ell-1-2b)!}. \tag{4}
$$
Here $c_{-m}=m!/\zeta^{(m)}(\rho_\gamma)$ by Taylor expansion.
For the zeros outside $[0,H]$ the distance to the interval is positive.
Their contributions, with all polynomial factors, are $O_H(e^{-c_H L})$
for some $c_H>0$ which can decrease from line to line. The product
of distinct Gaussian amplitudes has the same bound because
$(t-\gamma)^2+(t-\gamma')^2\ge(\gamma-\gamma')^2/2$ and the set is finite.
This only uses separation of distinct points in a fixed finite set.

Uniformly for $0\le t\le H$, with $b_\gamma=m/\zeta^{(m)}(\rho_\gamma)$,
$$
 L^{1-m}P_\gamma=b_\gamma(1+i\Delta/16)^{m-1}+O_H(L^{-1}).
$$
The squared modulus of the parenthesis to power $m-1$ is
$(1+\Delta^2/256)^{m-1}$. In particular the linear term cancels.
After division of the squared amplitude by $k^d=L^{2(M-1)}$, all
orders $m<M$ are $O_H(L^{-2})$ times their Gaussian. Thus with
$$
 p_k(t)=\frac\pi8\sum_{m_\gamma=M,\ 0<\gamma<H}|b_\gamma|^2
 e^{-L(t-\gamma)^2/16}
$$
we obtain the explicit remainder estimate
$$
 \left|k^{-d}|A_k(t)|^2-p_k(t)\right|
 \ll_H e^{-c_H L}+
 \sum_{0<\gamma<H}\big((t-\gamma)^2+L^{-1}\big)e^{-L(t-\gamma)^2/16}. \tag{5}
$$
The right side is uniformly $O_H(k^{-2})$. Its integral against $k\,dt$
is also $O_H(k^{-2})$, by using $x=k(t-\gamma)$ **before** dropping the
Gaussian. Each leading integral tends exponentially fast to
$\int_\mathbb R e^{-x^2/16}\,dx=4\sqrt\pi$, proving (2). For $M=1$
the surviving polynomials are constant, so all errors are exponentially
small. If $H$ is an ordinate the same calculation with $M$ taken through
$H$ counts a leading endpoint with half weight. No lattice phase occurs.

### An exponentially accurate polynomial for the whole energy

There is a closed form retaining **every** lower-order term. For each zero set
$$
 B_\gamma(x)=\sum_{r=0}^{m_\gamma-1}c_{-r-1}(\rho_\gamma)\frac{x^r}{r!},
 \qquad X_L=L+\sqrt{L/32}\,Z,\quad Z\sim N(0,1).
$$
Then the exact polynomial part is
$$
 J_H(k)=\frac{\pi^{3/2}}2\sum_{0<\gamma<H}\mathbb E|B_\gamma(X_L)|^2
 +O_H(e^{-c_H L}). \tag{2a}
$$
Indeed, after discarding exponentially small cross terms, extend each
single-peak integral to the whole real line. Every tail is a Gaussian
times a fixed polynomial in $L$ and $\Delta$ and starts a fixed positive
distance from its center. The normalized Gaussian in $\Delta$ has variance
$8/L$. Take the generating function from (4) in a formal variable $u$
and its conjugate in an independent formal variable $v$.
Integration of their product gives
$$
 e^{L(u+v)+L(u^2+v^2)/32}\,
 \mathbb E_{\Delta\sim N(0,8/L)}e^{iL\Delta(u-v)/16}
 =e^{L(u+v)+L(u+v)^2/64}
 =\mathbb E e^{(u+v)X_L}.
$$
Only finitely many coefficients are needed. Extracting $[u^rv^s]$
gives $\mathbb E X_L^{r+s}/(r!s!)$, proving (2a) after multiplication
by the Gaussian mass and the Laurent coefficients. The right-hand main
term is a real polynomial in $L$ of degree $2(M-1)$ when the cutoff is
nonempty. Its constant term is $\pi^{3/2}\sum |c_{-1}|^2/2$.
For example an order-two pole contributes, apart from $\pi^{3/2}/2$,
$$
 |c_{-2}|^2(L^2+L/32)+2L\,\Re(c_{-2}\overline{c_{-1}})+|c_{-1}|^2.
$$
In particular a multiple zero also forces
$S_H(k+1)-S_H(k)\sim d C_H k^{d-1}$, while under simplicity this
difference is exponentially small. This polynomial identity is on paper.

## The squarefree diagonal

For a positive integer $r$ let $Q_r(x)=\sum_{n\le x,(n,r)=1}\mu(n)^2$.
The square-divisor identity and elementary inclusion-exclusion give
$$
 Q_r(x)=\sum_{\substack{d\le\sqrt x\\(d,r)=1}}\mu(d)
 \sum_{\substack{j\le x/d^2\\(j,r)=1}}1
 =\frac6{\pi^2}\prod_{p\mid r}\frac{p}{p+1}\,x+O(\tau(r)\sqrt{x}).
 \tag{6}
$$
The inner count is $(\varphi(r)/r)x/d^2+O(\tau(r))$. Extending the
$d^{-2}$ sum costs $O(\sqrt{x})$, and its Euler product gives (6).

Set $a=e^{L/2}, b=e^{3L/2}$, $f(x)=x^{-1}e^{-16(\log x-L)^2/L}$ and
$E(x)=Q_1(x)-6x/\pi^2$. Partial summation, including both endpoints, gives
$$
 D_k=\frac6{\pi^2 k}\int_a^b f(x)\,dx+
 \frac{f(b)E(b)-f(a)E(a)-\int_a^b f'(x)E(x)\,dx}{k}.
$$
On $[a,b]$ one has $|xf'(x)|\le17 f(x)$. Consequently the error is
$O(a^{-1/2}/k)$. Substitution $x=\exp(L+ky)$ in the main term leaves
$(6/\pi^2)\int_{-k/2}^{k/2}e^{-16y^2}\,dy$. The omitted tails are
$O(e^{-4k^2}/k)$ and the whole integral is $\sqrt\pi/4$. This proves (3).

## The global equivalence

For a fixed regular height,
$$
 S_H(k)=
 \begin{cases}
 C_H-HD+O_H(e^{-c_Hk^2})&M=1,\\
 C_H k^{4(M-1)}(1+O_H(k^{-2}))&M\ge2 .
 \end{cases} \tag{7}
$$
In the second case $C_H>0$ as the sum contains the nonzero leading
coefficient of at least one pole. Thus each of the following is
equivalent under RH to simplicity of every nontrivial zero.

* For every regular $H>0$, $\sup_{k\ge1}|S_H(k)|<\infty$.
* For arbitrarily large regular $H$, $J_H(k)$ is bounded as $k\to\infty$.
* For arbitrarily large regular $H$, $\liminf_{k\to\infty} S_H(k)/k^4=0$.

The last condition can equally use $\le0$ by (1) and (3). Equivalently
one can ask for arbitrarily large $k$ with $S_H(k)\le k^3$ at each
of a cofinal collection of fixed heights. One multiple zero forces the
second line of (7) at every larger regular height. Conjugation accounts
for negative ordinates. No bound uniform in $H$ is asserted.

## Independent arithmetic cancellation on a growing range

The following estimate for part of the **same sharp signed sum** uses
RH through a bound for the ordinary Mertens function. It uses neither
(2) nor any information about multiplicities.

Fix $\eta>0$. For all sufficiently large $k$ put
$$
 R_k=\exp\!\left(\frac{(\log k)^2}{(\log\log k)^{5+\eta}}\right),
 \qquad W_k=k^{3/2}(\log k)^{5/4+\eta}.
$$
Let $S_H^{\rm rem}(k)$ be the part of (1) restricted to the pairs satisfying
$$
 |\log n-L|,\ |\log m-L|\le W_k,\qquad
 \frac{\max(n,m)}{\gcd(n,m)}>R_k. \tag{8}
$$
Then for every $\epsilon>0$,
$$
 \boxed{\quad |S_H(k)-S_H^{\rm rem}(k)|
       \ll_{H,\eta,\epsilon} k^\epsilon.\quad} \tag{9}
$$
In particular the quartic lower-limit test is unchanged when restricted
to (8). Estimate (9) makes no boundedness assertion about the removed
part. Its error is small at the quartic scale.

### Reduction by the common divisor

First retain the full original window and restrict to $n=gu,m=gv$ with
$(u,v)=1$ and $u,v\le R=R_k$. Include the diagonal temporarily.
With $z=\log(u/v)$ and $B_{uv}=L-\tfrac12\log(uv)$ the exact contribution
for one reduced ordered ratio, including $K_H$, is
$$
 \frac{\mu(u)\mu(v)}{\sqrt{uv}}K_H(z)e^{-4z^2/L}
 \frac1k\!\!\sum_{\substack{a/\min(u,v)<g\le b/\max(u,v)\\(g,uv)=1}}
 \frac{\mu(g)^2}{g}\exp\!\left(-\frac{16(\log g-B_{uv})^2}{L}\right).
$$
This follows by completing two squares and using
$\mu(gu)\mu(gv)=\mu(u)\mu(v)\mu^2(g)\mathbf{1}_{(g,uv)=1}$.
The endpoints in logarithmic coordinates are $B_{uv}\pm(L-|z|)/2$.
By (6) and the same partial summation as for (3), the factor starting
with $1/k$ is
$$
 D\prod_{p\mid uv}\frac p{p+1}
 +O\!\left(\frac{\tau(uv)\sqrt R}{k}e^{-L/4}+e^{-cL}\right)
$$
uniformly. Here $\log R=o(L)$ keeps the Gaussian tails exponentially
small. Summing all errors still gives $O_H(e^{-c'L})$, since $R=e^{o(L)}$.
Subtracting the ratio $1/1$ at the end removes $HD_k=O_H(1)$.

### Cancellation in the two reduced variables

Write $b(u,v)=\mathbf{1}_{(u,v)=1}\mu(u)\mu(v)\prod_{p\mid uv}p/(p+1)$.
The two-variable Euler factor at $p$ is $1-\frac p{p+1}(X+Y)$.
Factoring out $(1-X)(1-Y)$ gives
$$
 G_p(X,Y)=1+\frac{(X+Y)/(p+1)-XY}{(1-X)(1-Y)} .
$$
As a coefficient identity this says
$b(u,v)=\sum_{r\mid u,s\mid v}g(r,s)\mu(u/r)\mu(v/s)$, where $g$
has local generating series $G_p$. For $\sigma=1/2+1/\log R$,
$$
 \sum_{r,s\le R}\frac{|g(r,s)|}{\sqrt{rs}}
 \le e^2\prod_p\left(1+\frac{2p^{-\sigma}/(p+1)+p^{-2\sigma}}
 {(1-p^{-\sigma})^2}\right)\ll (1+\log R)^C .
$$
Indeed the logarithm of the product is at most a constant times
$1+\sum_p p^{-2\sigma}\le1+\log\zeta(2\sigma)$, and
$\zeta(2\sigma)\le1+(2\sigma-1)^{-1}$.

Use [Soundararajan, Theorem 1](https://arxiv.org/abs/0705.0723) with
the sharpened exponent in [Balazard and de Roton, p. 1](https://arxiv.org/pdf/0810.3587).
For any $\nu>0$, RH gives
$$
 |M_\mu(x)|=\left|\sum_{n\le x}\mu(n)\right|
 \ll_\nu \sqrt x\,E_\nu(x),\qquad
 E_\nu(x)=\exp\!\big(\sqrt{\log x}(\log\log x)^{5/2+\nu}\big)
$$
for $x$ sufficiently large. Enlarge the majorant monotonically at small
$x$. By partial summation, for $1\le U\le R$ and every real $t$,
$$
 \left|\sum_{n\le U}\frac{\mu(n)}{n^{1/2+it}}\right|
 \ll_\nu (1+|t|)(1+\log R)E_\nu(R).
$$
Applying this to each variable after convolution gives
$$
 \left|\sum_{u,v\le R}\frac{b(u,v)}{\sqrt{uv}}e^{it\log(u/v)}\right|
 \ll_\nu (1+|t|)^2(1+\log R)^{C+2}E_\nu(R)^2. \tag{10}
$$
Averaging (10) against $t\in[0,H]$ and an independent centered Gaussian
of variance $8/k^2$, and taking real parts, inserts exactly
$K_H(z)e^{-4z^2/L}$. This average uses Lebesgue measure in $t$ and
probability measure for the Gaussian, so the frequency moment costs
$O_H(1)$. With $0<\nu<\eta/2$ the logarithm of the right-hand bound
after integration is $o(\log k)$. This proves the required cancellation
for all reduced pairs through $R_k$, which eventually exceeds every fixed
power of $k$.

### Removing the outer part of the logarithmic window

Let $A_k^0$ retain just $|\log n-L|\le W_k$. For any subinterval
$U$ of the original logarithmic support, partial summation against
$M_\mu$ bounds its amplitude by
$$
 \ll_{H,\nu} k^{-1} E_\nu(b)
 \left(2\sup_U G+\int_U((1+H)G+|G'|)\,du\right),
 \quad G(u)=e^{-8(u-L)^2/L}.
$$
The two omitted intervals have $\sup G\le e^{-8W_k^2/L}$ and total
variation at most twice that bound. The integral of $G$ there is at
most $L e^{-8W_k^2/L}$. Thus $A_k$ and $A_k^0$ are $O_H(k E_\nu(b))$
and their difference gains $e^{-8W_k^2/L}$. Since
$\log E_\nu(b)\ll k(\log k)^{5/2+\nu}$ and $\nu<\eta/2$, expanding the
two squares shows that the change of $J_H(k)$ decays faster than every
power of $k$. The discarded diagonal has the same property by the
harmonic sum bound. This proves the assertion for all outer pairs.
For their intersection with the reduced pairs, take absolute values in
the exact common-divisor sum. At least one original Gaussian contributes
$e^{-8W_k^2/L}$ and $\sum_{g\le b}1/g\le1+\log b$. The resulting bound is
$O_H(kR e^{-8W_k^2/L})$. Inclusion-exclusion now proves (9).

## What is missing

The remaining arithmetic target is
$$
 \liminf_{k\to\infty} k^{-4}S_H^{\rm rem}(k)\le0
$$
at cofinally many fixed regular heights. It is sufficient and necessary.
The partial Mertens estimates at $e^{k^2}$ still allow factors
$\exp(O_\nu(k(\log k)^{5/2+\nu}))$. They do not separate a bounded
sequence from quartic growth. Character and Dedekind zero-location
hypotheses add no unit-order bound in this argument. In particular a
bound with an unspecified dependence on $\sigma-1/2$ for $1/\zeta(\sigma+it)$
cannot be specialized at the boundary to exclude an order-two pole.
No logical independence claim is made. The full cancellation and global
simplicity remain open here.

## A second sufficient arithmetic estimate

Put $R(x)=\sum_{n\le x}\mu(n)(1-n/x)$ and $F(u)=e^{-u/2}R(e^u)$.
A pointwise $R(x)=o(\sqrt{x}\log x)$ implies the following mean-square condition. Under RH, simplicity follows if
$$
 \boxed{\liminf_{Y\to\infty}\frac{1}{Y^3}\int_Y^{4Y}|F(u)|^2\,du=0.}
 \tag{11}
$$
Here $Y$ is a logarithmic variable. The estimate is a sufficient condition,
with no claim of a converse. For the related pointwise criterion see
[Inoue, Relations among some conjectures on the Möbius function and the Riemann zeta-function](https://arxiv.org/abs/1705.00853).

### Why averaging the scale works

Write $D_u=d/du$. Each term of $F$ is a translate, multiplied by
$\mu(n)/\sqrt n$, of $(e^{-v/2}-e^{-3v/2})\mathbf{1}_{v\ge0}$.
This continuous function has a unit jump in its first derivative at zero.
Consequently
$$
 (D_u+1/2)(D_u+3/2)F=\sum_{n\ge1}\mu(n)n^{-1/2}\delta_{\log n}.
$$
Apply this identity to $G(u)e^{-itu}$ on $(L/2,3L/2]$ by two integrations
by parts, taking right limits of $F'$ at both ends. With
$G(u)=e^{-8(u-L)^2/L}$ the resulting expression is
$$
 k A_k(t)=\int_{L/2}^{3L/2} F(u)e^{-itu}
 \left[G''(u)-(2+2it)G'(u)+(1/2+it)(3/2+it)G(u)\right]\,du
 +O_H(e^{-5L/4}).
$$
For $\phi=G e^{-itu}$ the exact boundary term is $[(F'+2F)\phi-F\phi']_{L/2}^{3L/2}$. The endpoints use $|F|+|F'|\ll e^{u/2}$ and $G=e^{-2L}$. On the support
$|G'|+|G''|\ll G$. Expanding the bracket as a polynomial in $t$,
using $|t|\le H$ and applying Plancherel to each coefficient yields
$$
 J_H(k)\ll_H k^{-1}\int_{L/2}^{3L/2}G(u)^2 |F(u)|^2\,du
       + k^{-1}e^{-5L/2}.
$$
Sum $kJ_H(k)$ for $2Y\le k^2\le 8Y/3$. All integration intervals
are contained in $[Y,4Y]$, and $\sum_k G(u)^2\ll1$ uniformly there,
since $|u-k^2|/k\ge|\sqrt{u}-k|$. By (2), a zero of order $M\ge2$
of maximal order below a fixed regular $H$ would force
$\int_Y^{4Y}|F|^2\gg_H Y^{2M-1}$ for every large $Y$. This contradicts
(11). There is even an $L^1$ test. At a highest-order zero, (4) gives
$|A_k(\gamma)|\gg_H k^{2M-2}$. Taking absolute values in the integral
for $kA_k(\gamma)$ and summing over the same $k$, now using
$\sum_k G(u)\ll1$, gives $\int_Y^{4Y}|F(u)|\,du\gg_H Y^M$.
Thus $\liminf Y^{-2}\int_Y^{4Y}|F|=0$ would also suffice.

## What Lean proves

* [HankelMobiusEnergy](Analysis/HankelMobiusEnergy.lean) proves the integral
  identity, the logarithmic kernel and the lower bound in (1).
* [SquarefreeDensity](NumberTheory/SquarefreeDensity.lean) proves the
  square-divisor formula and the natural density via a dominated series limit.
  [HankelMobiusDiagonal](Analysis/HankelMobiusDiagonal.lean) proves the limit
  in (3) without a zero hypothesis. The explicit exponential rate is on paper.
* [HankelMobiusProfile](Analysis/HankelMobiusProfile.lean) integrates the
  finite Gaussian profile. Its theorem `energy_limit` uses `UniformProfile`,
  the uniform $O_H(k^{-2})$ consequence of (5). The uniform bound suffices
  for convergence. The stronger integrated rate in (2) uses all of (5).
* [HankelMobiusBound](Analysis/HankelMobiusBound.lean) proves conditional
  convergence, divergence and the global boundedness equivalence. It also
  transfers the one-sided quartic test to any sum differing by $o(k^4)$.
  The identifications of such a sum in (8) and (9) are paper results.

**Open in Lean.** Supply `UniformProfile` from RH via the contour and
Laurent-polynomial proof, and formalize the restricted arithmetic estimate.
**Open in the mathematics here.** Establish the one-sided test on (8).

## Common divisor six and small additive gaps

The [gcd-six note](MOBIUS_GCD_SIX.md) gives the contour argument and its
compensated divisor truncation. The [short-gap proof](MOBIUS_GCD_SIX_SHORT_GAPS.md)
applies Matomäki and Radziwiłł's short-interval theorem and gives a smooth logarithmic ratio cutoff on paper.
The following declarations are in
`RiemannResearch.Analysis.HankelWindow.MobiusGrid` in
[HankelMobiusGCD](Analysis/HankelMobiusGCD.lean).

* **Unconditional.** `block_integral`, `block_nonneg`, `multiples_eq`,
  `gcd_inversion` and `compensation_exact` give the integral, nonnegativity
  of the separate blocks and exact finite signed formulas including the remainder.
  The kernel at the origin is included.
* **Unconditional.** `near_bound`, `near_limit` and `far_iff_six` remove every
  additive strip of width $o(k^2)$ on the quadratic scale via the sharp diagonal.
  This is strictly narrower than the paper estimate.
* **Conditional research reduction.** `quadratic_iff_of_profile`,
  `simple_iff_quadratic` and `five_iff_six` use explicit `DivisorProfile` inputs.
  The global equivalence also assumes RH. The predicate `QuadraticSaving`
  says that for every $c>0$ arbitrarily large $k$ satisfy $F(k)\le c k^2$.
  This uses the lower-limit condition even for unbounded quotients.
  `quadratic_transfer`, `relative_iff` and `compensated_iff_six` state the
  necessary error hypotheses in their types.
* **Open in Lean.** Supply the two concrete profiles and the compensated
  tail estimate under RH. Formalize the wider strip and logarithmic localization.
* **Open on paper.** Establish the saving outside the removed strip at arbitrarily
  large fixed regular heights, or prove inequality (2) in the gcd-six note.
  No proof of global simplicity is claimed.

## Prime pairs and Selberg samples on disjoint windows

See the [Mellin window proofs](MOBIUS_MELLIN_WINDOWS.md) and
[MellinWindows](Analysis/MellinWindows.lean).

* **Unconditional finite results.** In `RiemannResearch.Analysis.TwinMellinWindow`,
  `gap_two_excluded` rules out a raw gap of two in the gcd-six sum.
  `decomposition`, `leakage_bounds` and `detection_iff` give a fourth-power
  sinc test on a short interval of primes. `unbounded_twins` requires that
  the energy exceed the stated leakage bound on unbounded windows. Proving
  this strict inequality remains open.
* **Unconditional finite results.** In
  `RiemannResearch.Analysis.HankelWindow.MobiusGrid`,
  `kill_pole` and `wave_response` give the exact effects of the five
  coefficients $(4,-20,33,-20,4)$, and `series_floor` controls arbitrary
  translated sums including resonant frequencies.
* **Conditional results.** `block_floor` requires `DyadicApprox`.
  `simple_iff_sparseBlocks` also uses RH. The instantiation `selberg_iff_six`
  connects the sparse-block saving for `selbergExcess` to the original
  quadratic test given RH and both analytic profiles.
* **Unconditional recovery.** [MellinWindowRecovery](Analysis/MellinWindowRecovery.lean)
  proves `twin_loss`, `twin_energy_gt_two` and `unit_threshold` for
  $0\le\eta\le 1/4$. If $X>2$, $\log X\ge 2$ and the leakage budget
  $M^2(4\eta)^4\le1$, then $E_X>1$ detects exactly the occurrence of
  a twin in the window. The exact signed error `energy_error` subtracts
  attenuation on true pairs from leakage. In the full closed interval
  $[X,X+X^{3/5}]$, with $X=t^5$ and $t\ge2$, `power_bounds` proves
  $$
    -504\frac{\log^2 t}{t}\le E_X-\sum_{p,p+2\in P}\log p\log(p+2)
       \le 36864\frac{\log^2 t}{t^2}.
  $$
  `power_error_tendsto` gives absolute convergence of the error to zero.
  `power_detection` and `unbounded_iff_power` give the eventual unit
  threshold and its equivalence to unbounded twin pairs.
* **Unconditional wider windows.** [MellinWindowRefinement](Analysis/MellinWindowRefinement.lean)
  iterates $r\mapsto r^2(3-2r)$ on each response before summation.
  `refined_error_identity` retains the signed pair errors.
  `refined_error` bounds the absolute error by $M^2 2^{-2^n}/3$ for
  $\eta\le1/8$. For $[X,9X/8]$, $X>2$ and $\log X\ge2$,
  `wide_detection` gives the unit threshold whenever $(2X)^4\le 2^{2^n}$.
  `wide_depth_exists` provides a depth using only the center.
  The refined energy has a different kernel from the signed Fourier calculation.
* **Unconditional binomial recovery.** [MellinWindowMajority](Analysis/MellinWindowMajority.lean)
  proves `majority_sixth`, the signed error identity and
  `majorityEnergy_error` with budget $M^2(85/128)^d$ for odd $d$.
  For the full relative window, `majority_full_error`, `majority_degree_comparison`
  and `majority_detection` give absolute error at most $1/3$ and the unit
  threshold for logarithmic degree. `majority_synthesis` and
  `signedLift_bound` give the signed finite sum and its coefficient bound.
  The [Fourier analysis](MELLIN_WINDOW_MAJORITY.md), smaller row estimate
  and prime correlation bounds are on paper. **Open.** Supply an independent
  lower bound for the signed integral along unbounded windows.
* **Unconditional inverse-square test.** [MellinInverseSquare](Analysis/MellinInverseSquare.lean)
  separates the single gap-four site from the other errors in
  `inverse_square_leakage`. For odd degree at least $1.68\log X$ and
  $\log X\ge10^6$, `inverse_square_detection` detects twins at $X^{-2}$.
  For eventually odd $d\sim1.687\log X$, `unbounded_iff_inverse_square`
  proves the cofinal equivalence. `quarter_identity` and
  `inverse_square_of_quarter` give a finite signed criterion.
  [On paper](MELLIN_INVERSE_SQUARE.md) the all-window lower bound is
  $X^{-18}$, and GRH gives the two quarter-density marginals.
  **Open.** Prove the strict signed inequality on unbounded windows.
* **Conditional research reduction.** [SelbergBlockMultiplicity](Analysis/SelbergBlockMultiplicity.lean)
  assumes `DyadicApprox F`. The theorem `blockDelta_limit` identifies the
  limiting infimum $\delta$ of positive-part averages over $s,N\ge J$.
  `coeff_le_blockDelta` bounds each coefficient by $4\delta$.
  `multiplicity_block_bound` gives $m(m-1)\le18(1+\gamma^2)\delta$, and
  `simple_through_height` shows that $\delta<1/[9(1+H^2)]$ excludes
  multiplicity above one for each positive ordinate through $H$.
* **Open.** Establish cofinal unit-threshold crossings for the actual primes.
  The signed frequency decomposition with low-frequency limit $4/3$ under RH
  and the RH proof of `DyadicApprox selbergExcess` remain on paper.
  Prove the required small block cost directly for the Selberg samples.
