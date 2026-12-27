# The signed off-diagonal at finite scale

This continues [the three-halves integral](TwinLogIntegral.md). The
goal is a strict lower bound for the upper limit of the signed sum over
distinct occurrences of actual zeta zeros. The strict lower bound
remains open. We prove a pointwise strict lower bound with a margin
that tends to zero and give the exact arithmetic interpretation of a
fixed positive margin.

Throughout, $X$ is real, $X\ge16$, $L=\log X$, $k=\lceil3\log_2 X\rceil$,
and
$$
N_X=\#\{p\in(X,3X/2]:p,p+2\text{ prime}\},\qquad
c_0=\frac{25}{32}-\frac14\log\frac{17}{7}.
$$
Only RH is used. Dirichlet GRH may be added throughout. We count
multiplicities and require no hypothesis about simplicity or GUE.

## 1. The exact spectral expression

Let $w=w_X$ take values in $[0,1]$, vanish outside
$[\lfloor X\rfloor,\lfloor3X/2+2\rfloor+1]$, and equal one on
$[\lfloor X\rfloor+1,\lfloor3X/2+2\rfloor]$. Use monotone smooth ramps
in the two adjacent unit gaps. For example use
$r(v)=b(v)/(b(v)+b(1-v))$, with $b(v)=\exp(-1/v)$ for positive $v$
and zero otherwise, scaled and reflected at the endpoints. Put
$a(t)=w(e^t)e^{t/2}/t$ on its support and zero elsewhere. Its support
has diameter less than $\log 2$ because
$(3X/2+3)/(X-1)<2$ for $X\ge16$.

Write $\psi$ for the indicator of $[7/8,17/8]$ convolved with $k$
uniform probability densities on $[-1/(8k),1/(8k)]$. Then
$$
\widehat\psi(u)=e^{-3iu/2}W_k(u),\qquad
W_k(u)=\frac54\operatorname{sinc}(5u/8)
\operatorname{sinc}(u/(8k))^k
$$
in the convention $\widehat f(u)=\int f(t)e^{-iut}\,dt$.
Its support in physical coordinates is contained in $[3/4,9/4]$.

For each nontrivial zero $\rho$, let $m_\rho$ be its order and
$\gamma=\Im\rho$. Include both signs. Set
$$
Z_\rho(u)=\int a(t)e^{i(\gamma+Xu)t}\,dt,\quad
S(u)=\sum_\rho m_\rho Z_\rho(u),\quad
R(u)=\sum_\rho m_\rho Z_\rho(u)\overline{S(u)-Z_\rho(u)}.
$$
There are $m_\rho(m_\rho-1)$ terms from a single zero paired with
other copies of itself. Removing a whole equal-height block changes
the statistic when a zero has order greater than one.
The definition is
$$
Q_{\rm off}(X)=\frac1{2\pi}\int_\mathbb R W_k(u)\cos(3u/2)R(u)\,du.
$$
Indeed $R=|S|^2-\sum m_\rho|Z_\rho|^2$ is real and even by conjugation.
For each fixed $X$, integration by parts gives
$|Z_\rho(u)|\ll_{X,A}(1+|\gamma+Xu|)^{-A}$ for every positive
integer $A$. Summing over unit intervals at distance $j$ from $-Xu$
costs $O(\log(3+|Xu|+j))$ zeros per interval by the local zero count.
Thus $\sum m_\rho|Z_\rho(u)|\ll_X\log(3+|u|)$. Since
$W_k(u)\ll_k(1+|u|)^{-k-1}$, the integral of the absolute double
series is finite. This justifies the Fourier interchanges below.

For the plus-sign transform $F_f(s)=\int f(t)e^{ist}\,dt$ put
$f(t)=a(t)e^{iXut}$ and $f^*(t)=\overline{f(-t)}$. The transform of
$f*f^*$ is $|F_f|^2$ at real frequencies. The convolution vanishes
at $\pm\log n$ for $n\ge2$ by the support diameter. Thus its prime
term vanishes exactly. If $A(f)$ denotes the two pole terms and
gamma integral and $P(f)$ the prime-power term of the compact Weil
formula, then
$$
R(u)=|A(f)-P(f)|^2-A(f*f^*).
$$
The Lean declarations `off_actual` and `Qoff_eq_weil` prove this
substitution under RH for every narrow compact $C^2$ test. They use
the actual orders of vanishing of $\zeta$ and the repository's
[compact Weil formula](../RH/WeilExplicitFormula.lean).

## 2. Evaluation of the background on paper

We use the classical [von Mangoldt explicit formula, §13](https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf#page=200)
in distributional form on $x>1$ and the [RH estimate](https://arxiv.org/abs/2312.05628)
$\sum_{n\le x}\Lambda(n)=x+O(\sqrt x\log^2 x)$.
The next estimates through the comparison (4) are analytic arguments
on paper. In particular the integration over $u$ after absolute
convergence and the RH partial summation below are outside the Lean
proof of pointwise substitution.

Define
$$
dP=w(x)\frac{dx}{\log x},\quad
dU=\sum_{n\ge2}w(n)\frac{\Lambda(n)}{\log n}\delta_n,\quad
dA=K(x)dP,\quad K(x)=1-\frac1{x(x^2-1)}.
$$
Here $A$ denotes a measure, distinct from the functional in section 1.
For signed measures use
$B(V,W)=\iint\psi(X\log(x/y))\,dV(x)dW(y)$.
The explicit formula tested against $w(x)x^{iXu}/\log x$ gives
$S(u)=\int x^{iXu}d(A-U)$. Fourier inversion gives
$$
Q_{\rm off}+Q_{\rm diag}=B(A-U,A-U),                         \tag{1}
$$
where $Q_{\rm diag}$ integrates $\sum m_\rho |Z_\rho|^2$ with
the same weight. Although the physical kernel is oriented, for a
square the two orientations agree after swapping the variables.

In $B(U,U)$, every integer has only a bounded number of possible
neighbors in either orientation. This follows from
$|\log(x/y)|\le9/(4X)$ and $x,y\asymp X$. The number of proper
powers is $O(\sqrt X+X^{1/3}\log X)=O(\sqrt X)$ and all coefficients
have absolute value at most one. For the remaining pairs the plateau
and exterior calculation of [TwinLogSeparation](TwinLogSeparation.lean)
gives exactly $N_X$. Hence $B(U,U)=N_X+O(\sqrt X)$.

For the two mixed terms, the tests against $A-U$ are
$$
y\longmapsto\frac1X\int\psi(z)
 \left[\frac{xw(x)K(x)}{\log x}\right]_{x=y\exp(\pm z/X)} dz.
$$
Both their suprema and total variations are $O(1/L)$. The bracket
has supremum and variation $O(X/L)$ by the product rule, the two
monotone tapers and $K'(x)=O(X^{-4})$. Positive rescaling preserves
variation. On the taper support the cumulative mass discrepancy of
$U-P$ is $O(\sqrt X L)$ by partial summation against $w/\log x$,
whose supremum and variation are $O(1/L)$. Also
$\|P-A\|_{\rm TV}=O(X^{-2}/L)$. A second partial summation now gives
$B(A,A-U),B(A-U,A)=O(\sqrt X)$. Expanding (1) therefore yields
$$
Q_{\rm off}=N_X-B(A,A)-Q_{\rm diag}+O(\sqrt X).             \tag{2}
$$

Let $C(h)=\int a(t+h)a(t)\,dt$. Inverting each diagonal term gives
$\sum_\rho m_\rho\int C(h)\psi(Xh)e^{i\gamma h}\,dh$.
Apply the explicit formula in the variable $x=e^h$ with the test
$x^{-1/2}C(\log x)\psi(X\log x)$. It is at least $C^2$ since
$k\ge12$, and its support is compact in $(1,2)$. The prime-power
sum is zero. Consequently
$$
Q_{\rm diag}=\int C(h)\psi(Xh)
   \left(e^{h/2}-\frac{e^{-h/2}}{e^{2h}-1}\right)dh .
$$
This signed quantity can be negative. Put $h=z/X$, $x=ye^h$. The
sum $B(A,A)+Q_{\rm diag}$ is exactly
$$
\int\psi(z)\int
 \frac{w(y)w(x)}{\log y(\log y+h)}
 \frac{xK(y)K(x)+e^h-1/(e^{2h}-1)}{X}\,dy\,dz .
$$
On the support the last factor is $y/X-1/(2z)+O(1/X)$ uniformly,
since $3/4\le z\le9/4$. Replacing the two tapers by the sharp
interval $[X,3X/2]$ costs $O(1/L^2)$ by bounded endpoint widths.
Replacing $\log y+h$ by $\log y$ costs $O(1/L^3)$.
With $I_k=\int\psi(z)\,dz/z$ and $\int\psi=5/4$ this proves
$$
B(A,A)+Q_{\rm diag}=\frac X{L^2}C_k(L)+O(1/L^2),\qquad
C_k(L)=\int_1^{3/2}\frac{5t/4-I_k/2}{(1+\log t/L)^2}\,dt.  \tag{3}
$$
In particular, for $q_X=L^2 Q_{\rm off}/X$ and $n_X=L^2N_X/X$,
$$
|q_X-n_X+C_k(L)|=O(L^2/\sqrt X)\le1/(48L)                  \tag{4}
$$
eventually. The last inequality uses $L^3/\sqrt X\to0$. This
is the precise comparison used below.

## 3. Two-sided finite-scale estimates

Write $I=\log(17/7)$, $b=7/8$, $d=17/8$ and let $Y$ be a sum
of $k$ independent centered uniforms of radius $1/(8k)$. By reflection
and integration of the reciprocal,
$I_k=\mathbb E\log((d-Y)/(b-Y))$. For $|y|\le1/8$ set
$r=((d-y)/(b-y))/(d/b)$ and $m=1/b-1/d$. The inequalities
$1-1/r\le\log r\le r-1$ give
$$
\frac{y^2}{4}\le\frac{my^2}{d-y}\le
\log r-my\le\frac{my^2}{b-y}\le2y^2.
$$
Since $\mathbb E Y=0$ and $\mathbb E Y^2=1/(192k)$,
$$
\frac1{768k}\le I_k-I\le\frac1{96k}.
$$
[TwinOccurrenceMoment](TwinOccurrenceMoment.lean) proves this for
the actual iterated convolution by averaging the two quadratic
polynomials, with no independence assumption in its statement.

Let $F(t)=5t/4-I/2$. On $[1,3/2]$, $1/2\le F(t)\le2$,
$\int F=c_0$ and $2(t-1)/3\le\log t\le1/2$. For $L\ge1$,
$r=\log t/L$ satisfies $r\le1-(1+r)^{-2}\le2r$.
The difference of the two integrands is
$$
F(t)[1-(1+r)^{-2}]+\frac{I_k-I}{2(1+r)^2}.
$$
It lies between $(t-1)/(3L)$ and $2/L+1/(192k)$. Integrating gives
the bounds proved in [TwinOccurrenceBackground](TwinOccurrenceBackground.lean),
$$
\frac1{24L}\le c_0-C_k(L)\le\frac1L+\frac1{384k}.
$$
Since $k\ge L$, (4) implies the following for all sufficiently large $X$,
$$
\boxed{\frac1{48L}\le q_X+c_0-n_X\le\frac2L.}             \tag{5}
$$
This is strictly positive even on a window with no twin starts.

For a more precise paper expansion, symmetry gives $\mathbb E Y^3=0$,
and expanding the fourth moment of independent centered uniforms gives
$\mathbb E Y^4\le3(\mathbb E Y^2)^2$. Taylor's theorem on
$[-1/8,1/8]$ therefore yields
$I_k=I+(b^{-2}-d^{-2})/(384k)+O(k^{-2})$.
Expanding $(1+r)^{-2}$ uniformly and using
$1/k=(\log 2)/(3L)+O(L^{-2})$ in (2) and (3) gives
$$
q_X=n_X-c_0+\frac{c_1}{L}+O(L^{-2}),\qquad
c_1=2\int_1^{3/2}F(t)\log t\,dt+
\frac{(64/49-64/289)\log 2}{4608}>0.
$$
This refinement uses the full big-O term in (4), not merely the final
inequality. Numerically $c_0=0.559424201249774\ldots$ and
$c_1=0.263279643943759\ldots$.

## 4. What the strict limsup would prove

It follows from (5), including if the upper limit is infinite, that
$$
\limsup q_X>-c_0
\quad\Longleftrightarrow\quad
\exists\delta>0\ \forall B\ \exists X\ge B:
N_X\ge\delta X/\log^2X.                                   \tag{6}
$$
Indeed a fixed margin $\epsilon$ for $q_X+c_0$ leaves a margin
$\epsilon/2$ for $n_X$ once $2/L<\epsilon/2$. A fixed margin
for $n_X$ transfers immediately in the opposite direction. Such
windows give unbounded twin starts. The converse from mere
infinitude to positive order is not used. For example, a sequence
of isolated labels growing by a factor of four has at most one
label in each window and zero normalized upper limit.

Mellin rigidity at $\log(1+2/p)$ detects a limit point whenever
there are infinitely many starts. Even the artificial sequence
$4^j$ gives that limit point. Analytic uniqueness alone gives no
positive-order count. The missing step is to prove the right side
of (6) for the actual signed prime correlation, or equivalently
a fixed positive limsup for the moving ordinate test below.

## 5. An exact correction for sparse pairs

The asymptotic comparison (4) is too coarse to resolve one pair.
There is a version of the off-diagonal test with **zero count error**
at every sufficiently large scale under RH. It uses the same $a$
and $W_k$. All corrections are taken inside a single integral.

Put $f_v(t)=a(t)e^{ivt}$ and define the finite sum
$
T_X(v)=\sum_{\substack{n\in(X,3X/2+2]\cap\mathbb N\\n\ {\rm composite}}}
   \frac{\Lambda(n)}{\log n}e^{iv\log n},\quad
M_X(v)=A(f_v)-T_X(v).
$
Here $A(f_v)$ is the pole and gamma functional in section 1.
The nonzero samples in $T_X$ are exactly the proper prime powers
in the window. For every integer $n\ge2$, $f_v(-\log n)=0$ and
$f_v(\log n)=w(n)\sqrt n\,e^{iv\log n}/\log n$.
The taper is the exact indicator of the integer window at integer
points. Hence
$
S(u)=M_X(Xu)-\sum_{X<p\le3X/2+2}e^{iXu\log p}.
$
Write $D(u)=A(f_{Xu}*f_{Xu}^*)$ and $M=M_X(Xu)$. Set
$
\mathcal R_X(u)=R(u)+D(u)-S(u)\overline M
               -M\overline{S(u)}+M\overline M .
$
The occurrence identity shows $\mathcal R_X=|S-M|^2$.
It follows that
$
\boxed{\mathcal Q_X=\frac1{2\pi}\int W_k(u)\cos(3u/2)
    \Re\mathcal R_X(u)\,du=N_X.}                            \tag{7}
$
Indeed the modulus squared is the squared modulus of the
unweighted prime sum, so the full Fourier inversion applies.
The combined integrand is absolutely integrable by the square of the
number of prime labels times $|W_k|$. This proof requires neither
(4) nor a separate outer convergence result for each correction.
Consequently $\limsup \mathcal Q_X>1/2$ is equivalent under RH
to infinitely many twin primes. This criterion handles sparse pairs.
It does not show that the crossings occur.

## 6. A comparison involving only a linear sum over zeros

Separate the terms other than $R$ in (7) and define
$
H_X=\frac1{2\pi}\int W_k(u)\cos(3u/2)
\Re\{D(u)-S(u)\overline M-M\overline{S(u)}+M\overline M\}\,du.
$
This uses one linear zero sum, the pole and gamma functionals and
proper powers. There is no prime-pair count in its definition.
Absolute integrability follows directly by subtracting the absolutely
integrable off-diagonal integrand of section 1 from the combined
integrand in (7). Thus (7) gives $Q_{\rm off}+H_X=N_X$.
Equations (2) and (3) yield
$
H_X=B(A,A)+Q_{\rm diag}+O(\sqrt X)
   =\frac X{L^2}C_k(L)+O(\sqrt X).
$
In particular $|L^2H_X/X-C_k(L)|\le 1/(48L)$ eventually.
[TwinOccurrenceLinear](TwinOccurrenceLinear.lean) defines
`LinearEstimate` as integrability and this last inequality, and
proves that they suffice for (5) and (6). It derives the separated
identity from integrability of the linear correction alone. The
asymptotic evaluation of the correction remains a paper proof.

## 7. Verification scope

[TwinOccurrenceLimit](TwinOccurrenceLimit.lean) proves (5) and (6)
for an admissible family under RH and the explicitly named hypothesis
`Comparison` (the eventual inequality in (4) with the Weil
expression). The proof also shows equality at the limiting threshold
if positive order fails. [TwinOccurrenceTaper](TwinOccurrenceTaper.lean)
proves admissibility of the particular smooth taper and the exact
finite Mangoldt sum. [TwinOccurrenceExact](TwinOccurrenceExact.lean)
proves (7), absolute integrability of its combined real integrand and
the half-unit limsup criterion under RH. The analytic estimates of
sections 2 and 6 and the Taylor refinement of section 3 are paper
arguments. All additional hypotheses are explicit in the theorem statements.

There is a separate finite-band test with no comparison hypothesis.
With the actual moving ordinate integral from
[TwinLogOrdinate](TwinLogOrdinate.lean), put
$$
V_X=\frac{L^2}{X}\left\lfloor J_X^{\rm moving}+\frac12\right\rfloor_+ .
$$
Under RH the moving integral equals $J_X$ eventually and its distance
from $N_X$ is at most $1/X$. Rounding is therefore exact.
The theorem `order_iff_moving` proves that $\limsup V_X>0$
is equivalent to the right side of (6) using RH alone.
No result here proves this strict positivity under RH and GRH.
