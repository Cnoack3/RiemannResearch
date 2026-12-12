# Detecting simple critical zeros by shifted Hardy values

## What is proved

The counting, sign, finite test, power transfer and linear-response theorems
below are Lean results. The comparison with the nonlinear mollified function
in §§4–7 is a paper proof using published moment estimates. Sections
9–11 give the integer certificate, quadratic mesh error and recovery.
The [clustered trace note](HARDY_CLUSTERED_TRACE.md) treats the prescribed
mesh. The sharp density-one lower bound is open. No step assumes RH, pair correlation, a spacing lower bound,
or a Gaudin law.

The notation separates the prefix $0<\gamma\le T$ used in the Lean count
from the block $T<\gamma\le 2T$ used in the analytic estimate. All total
counts include analytic multiplicities. On a block use
$D=N(2T)-N(T)\sim T\log T/(2\pi)$.

## 1. What reflection removes

Let $S$ count simple critical zeros and let $R$ count critical roots of odd
order **once**. Write $P=\sum_{\beta=1/2}\lfloor m_\rho/2\rfloor$ and let
$J$ count odd critical orders at least three. Write $U$ for the number of
strictly right-hand copies. Then

$$
 N-R=2(U+P),\qquad R=S+J,\qquad 0\le J\le P.
$$

These follow from the exact reflection identity, also when an off-line
pair shares a height with a critical root. Hence

$$
 N-R\le N-S\le \tfrac32(N-R)-U.
$$

The factor $3/2$ is attained by a single triple root. Thus $R/N\to1$
is equivalent to $S/N\to1$ and implies concentration on the critical line.
The finite identities apply to differences of prefixes by additivity.

For $\sigma>1/2$ put
$B(\sigma)=\#\{1/2<\beta<\sigma\}$ with multiplicities. The loss after
using only $2(B(\sigma)+P)$ is **exactly** $2N_+(\sigma,T)$, with the
outer boundary included. Set $L=\log T$. At the Ingham edge

$$
 \sigma=\tfrac12+\frac{(3/2)\log L+(3/4)g}{L},
 \qquad g\ge0,
$$

the relative error is $O(e^{-g})$ uniformly in $g$. A uniform Selberg
profile of slope $a$ gives $O(e^{-a L(\sigma-1/2)})$ throughout its strip.
These are linear losses. Neither controls $P$ or the arbitrarily thin
interior band. Even a hypothetical slope two with fixed positive coefficient
at every point does not force the mass at distances $o(1/L)$ to vanish.
[Compact Orbit’s endpoint analysis](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/current-proofs.html#density-endpoint)
gives a coefficient-one window up to $L(\sigma-1/2)=1.82364680975892$.
That window alone cannot settle either term.

Lean file [CriticalSignDefect](Analysis/CriticalSignDefect.lean) proves
the finite formulas, unconditional Ingham bound, Selberg transfer with
its slope hypothesis, equivalence and the implication for the critical
line. The additional equivalence with the GLSS count package uses the
explicit third-moment input. The count convention agrees with
[Goldston–Lee–Schettler–Suriajaya I](https://arxiv.org/abs/2503.15449).

## 2. A stable first-moment test

Use increasing good endpoints $1\le t_0<\cdots<t_n\le T$, with no zero
on an endpoint horizontal line. Put $r_i=R(t_{i+1})-R(t_i)$ and let $H$
count changes of sign of Hardy's real $Z$. Exactly

$$
 N(T)-H=2(U+P)+R(t_0)+R(T)-R(t_n)+2\sum_i\lfloor r_i/2\rfloor .
$$

This keeps close positive gaps separate from ties. For real $x,y$ define

$$
 D_0(x,y)=\frac{|x|+|y|-|x+y|}{2},\qquad
 \Phi(x,y)=D_0(x,y)-(D_0(x,y)-1)_+.
$$

It vanishes for like signs and equals $\min(1,|x|,|y|)$ for opposite
signs. For arbitrary nonnegative weights $w_i$ and arbitrary real trial
values $x_i$, put $e_i=|x_i-w_i Z(t_i)|$. Then

$$
 \sum_i [\Phi(x_i,x_{i+1})-e_i-e_{i+1}]\le H\le R(T).
$$

This needs only absolute first moments and allows inexact trials. For exact
samples $y_i=w_i Z(t_i)$, the energy obstruction is
$4(\sum_i\Phi(y_i,y_{i+1}))^2\le H\sum_i(y_i-y_{i+1})^2$.
Thus a grid with a tested lower bound $(1-o(1))N$ would suffice. This is
the open input in [HardyZSignStopLoss](Analysis/HardyZSignStopLoss.lean).

## 3. What higher Fujii moments buy

For a marked set of $\delta N$ labels, let a mask count any subset of
ordered pairs at equal height with at least one marked label. A single
dyadic count moment of order $p+2$ at width $2/\log U$ bounds this mass
divided by $N$ by

$$
 C_p\,\delta^{p/(p+1)} .
$$

Indeed the repository's translated-count argument gives an average
$(p+1)$st moment of the Cauchy row. Hölder on the marked rows, followed
by the two orientations, gives the claim. Marking everything except simple
critical copies detects every ordered tie between distinct labels.
Marking the exterior instead bounds the deleted distinct-root collisions.
With a Selberg slope $a$ the latter estimate has exponent $ap/(p+1)$,
improving $a/2$ to $2a/3$ at the fourth moment, and approaching $a$ for
fixed increasing orders. No constant uniform in $p$ is claimed.

[FujiiPowerDetector](Analysis/FujiiPowerDetector.lean) proves these
transfers and the quantitative estimate from the trial deficit. The
analytic source for each fixed moment is [Arias de Reyna and Rodgers,
Corollary 35](https://arxiv.org/abs/2311.13441), from Fujii's estimate.
It is an explicit premise in Lean. This recovers horizontal multiplicity
as a consequence of density-one simplicity without computing a positive
pair correlation.

## 4. A detector for simple roots, including the loss at close roots

**Paper theorem.** Take a fixed real polynomial $P$ with $P(0)=0$, $0<\theta<4/7$,
$y=T^\theta$, and the usual mollifier

$$
 M(t)=\sum_{n\le y}\frac{\mu(n)}{n^{1/2+it}}\,
 P\!\left(\frac{\log(y/n)}{\log y}\right).
$$

Set $F=ZM$ (complex) and $g=Z|M|$ (real). We differentiate $F$, never
the nonsmooth absolute value at a zero of $M$. For $0<q\le1$, $h=q/L$,
$A>0$, define the observable

$$
 \mathcal B_T(A,q)=\frac1{hD}\int_T^{2T-h}
 \Phi\!\left(\frac A q g(t),\frac A q g(t+h)\right)\,dt .
$$

Let $\mathcal S$ be the set of simple critical heights in $(T,2T]$ and
$d_\gamma=|Z'(\gamma) M(\gamma)|/L$. Then, uniformly in **both** $A,q$,

$$
 \boxed{\displaystyle
 \mathcal B_T(A,q)
 =\frac1D\sum_{\gamma\in\mathcal S} K(A d_\gamma)
   +O_{P,\theta}(Aq+T^{-1}) ,}
 \qquad
 K(x)=\begin{cases}
 x/4 & 0\le x\le2,\\
 1-1/x & x>2.
 \end{cases}
$$

In particular an odd multiple zero contributes zero to the leading sum.
This is different from the pure sign count in §1. A zero of $M$ may
suppress a simple root. The formula retains that loss.

### Local proof

Put $\lambda=A/q$ and $I=[t,t+h]$. Ignore the null set of zero endpoints.
For each distinct critical root $r$ inside the cell let

$$
 p_r(t)=\min\{1,\lambda |F'(r)|\min(r-t,t+h-r)\}.
$$

Taylor's formula at any zero $r$ gives
$\big||F(u)|-|u-r|\,|F'(r)|\big|\le h\int_I|F''|$ for $u\in I$.
If there is one simple root, the signs of $Z$ are opposite and the
minimum and cap preserve the error bound. The same formula holds even
if one endpoint value of $M$ vanishes. If there is one multiple root,
$F'(r)=0$, so the whole response is bounded by the Taylor error. If
there is no critical root, both sides vanish.

For consecutive distinct critical roots $a<b$ in the cell, integration
by parts yields, with the signs retained,

$$
 (b-a)F'(a)=\int_a^b (u-b)F''(u)\,du,\qquad
 (b-a)F'(b)=\int_a^b (u-a)F''(u)\,du.
$$

The absolute weights add to $b-a$. Thus
$|F'(a)|+|F'(b)|\le\int_a^b |F''|$.
Summing along a cluster of at least two roots shows
$\sum_r |F'(r)|\le\int_I |F''|$ with **no inverse gap**.
In particular $\sum p_r\le \lambda h\int_I|F''|/2$.
For the actual response, expand the left endpoint about the first
root $r_1$. The term $|F'(r_1)|$ is charged to $[r_1,r_2]$ and the
remainder to $[t,r_1]$. These intervals are disjoint up to endpoints,
so $\lambda|F(t)|\le \lambda h\int_I |F''|$.
The two nonnegative quantities therefore satisfy the same comparison
in every case,

$$
 \left|\Phi(\lambda g(t),\lambda g(t+h))-\sum_{r\in I}p_r(t)\right|
 \le \lambda h\,\mathbf1_{I\text{ meets a critical root}}\int_I |F''(u)|\,du.
$$

Each full range $r-h<t<r$ gives
$h^{-1}\int p_r=2\int_0^{1/2}\min(1,A d_r u)\,du=K(A d_r)$.
Only the two boundary layers of length $h$ can be truncated. They
contain $O(L)$ copies by the Riemann–von Mangoldt count with its
$O(\log T)$ remainder. Capping bounds the loss by $O(L/D)=O(1/T)$.

### Uniform summation using Fujii and a mollifier

By Tonelli the remaining absolute error after normalizing is at most

$$
 \frac{A}{LD}\int_{\substack{T\le u\le2T\\
 \operatorname{dist}(u,\{\text{critical roots in the block}\})\le h}}
 |F''(u)|\,du .
$$

For $0\le r\le4$ we use

$$
 \int_T^{2T}|F^{(r)}(u)|^2du\ll_{\theta,P} T L^{2r}.
$$

Both estimates use fixed-order moments.

* [Bui and Hall, Proposition 1 and (6)–(7)](https://arxiv.org/pdf/2304.05178)
  give the required mollified second moments for fixed polynomial
  differential operators at length $\theta<4/7$. In the Leibniz expansion,
  $M^{(j)}=(-i\theta L)^j M_{P_j}$ with $P_j(v)=(1-v)^jP(v)$, so $P_j(0)=0$.
  For $Z^{(k)}$ use (6) or differentiate $e^{i\vartheta}\zeta$ directly.
  The coefficient of each $\zeta^{(\ell)}$ is $O_k(L^{k-\ell})$.
  Taking $Q_1(X)=Q_2(X)=X^\ell$ in Proposition 1 with $P_j$ gives
  $\int|\zeta^{(\ell)} M_{P_j}|^2\ll TL^{2\ell}$.
  Finite Cauchy–Schwarz gives the displayed bound. We do not differentiate
  an asymptotic error term.
* Partition the block into $\lfloor TL\rfloor$ intervals $I_j$ of equal
  length between $1/L$ and $2/L$. Let $m_j$ count all occurrences in
  $(\inf I_j,\sup I_j]$. Every translate starting in the preceding cell
  and extending by $4/L$ contains these copies. Integrate its square over
  the preceding cell and use [Arias de Reyna and Rodgers, Corollary 35](https://arxiv.org/abs/2311.13441)
  with $k=2$. The first cell costs $O(L^2)$ by the local count. This gives
  $\sum m_j^2\ll TL$ without any zero-spacing conjecture.
* Enlarge each interval by its immediate neighbors inside the block to
  $I_j^*$. The elementary one-dimensional supremum bound, obtained by
  starting at a point of at most mean square and integrating the derivative,
  gives for $r=1,2,3$

$$
 \sum_j \sup_{I_j^*}|F^{(r)}|^2
 \ll L\int_T^{2T}|F^{(r)}|^2
    +L^{-1}\int_T^{2T}|F^{(r+1)}|^2
 \ll TL^{2r+1}.
$$

The enlarged intervals overlap at most a bounded number of times.
Each $h$-neighborhood of a root lies in its enlarged cell after clipping.
Cauchy–Schwarz therefore bounds the restricted integral by
$2h\sum_j m_j\sup_{I_j^*}|F''|\ll hTL^3=qTL^2$.
This proves the stated $O(Aq)$ error. Using only the length of the union
and a global mean square would instead give $O(A\sqrt q)$.

## 5. Optimizing the response

The same argument with $r=1$ yields
$\sum_{\mathcal S}|F'(\gamma)|\ll TL^2$, hence
$\sum_{\mathcal S} d_\gamma\le C_{P,\theta}D$.
The function $K$ is increasing and concave on $[0,\infty)$, with matching
value and derivative at $2$. Pad the slope list by zeros to size $D$.
The sharp mean-budget bound is

$$
 \mathcal B_T(A,q)\le K(A C_{P,\theta})+O_{P,\theta}(Aq+T^{-1}).
$$

For **every fixed finite** $A$, $K(A C_{P,\theta})<1$.
Thus even inverse-width amplification with fixed coefficient fails as
$q\to0$. The unamplified test has $A=q$ and is $O(q+T^{-1})$.
The estimate concerns this specific mollified average. It imposes no
upper bound below one on the actual proportion of simple critical zeros.

The useful regime is $A\to\infty$ and $Aq\to0$.
Writing $s=\#\mathcal S/D$, the exact main deficit is

$$
 1-\frac1D\sum_{\mathcal S}K(A d_\gamma)
 =1-s+\frac1D\sum_{\mathcal S}(1-K(A d_\gamma)).
$$

If $\delta>0$ and $A\delta\ge2$, the additional loss is at most

$$
 \frac{\#\{\gamma\in\mathcal S:d_\gamma<\delta\}}D
 +\frac1{A\delta}.
$$

Balancing $1/(A\delta)$ with $Aq$ gives $A=(q\delta)^{-1/2}$ for
$q\le\delta/4$, and a combined error $O(\sqrt{q/\delta})$ aside from
the small-slope fraction and boundary. This optimizes these two terms,
with no claim of optimality for the arithmetic problem.

[HardyZClusterSlopes](Analysis/HardyZClusterSlopes.lean) proves the signed
Taylor identity and cluster estimate. [HardyZShiftResponse](Analysis/HardyZShiftResponse.lean)
proves the half-cell integral, the sharp finite budget inequality and the
strict gap. The passage to the full nonlinear integral and the use of the
published moments above are paper arguments.

## 6. A stronger one-sided bound and an explicit choice of scales

Here the score only needs to be a lower certificate for the simple count.
There is a better uniform estimate,

$$
 \boxed{\displaystyle
 \mathcal B_T(A,q)\le \frac{\#\mathcal S}{D}+O_{P,\theta}(Aq^2).}
$$

Indeed, every cell containing a simple critical root charges at most one,
and each such root is covered for at most $h$ units of starting time.
Every other contributing cell contains an odd critical zero of order at
least three. At that root $r$, $F=F'=F''=0$. Expanding to the right endpoint
bounds the score by $\lambda h^2\int_I|F'''|$.
The restricted integral in §4 with $r=3$ is $O(qTL^3)$, proving the
assertion. This direction has no clipped-boundary error. In particular
the one-sided regime is $Aq^2\to0$, wider than the two-sided regime
$Aq\to0$. [The cluster module](Analysis/HardyZClusterSlopes.lean) proves
the normed-space estimate at a triple zero in `triple_endpoint_le`.

For a detector depending on no unknown root locations or minimum slopes,
use the vector
$F=(ZM,T^{-10} Z)$ with the Euclidean norm, and
$g=Z\sqrt{|M|^2+T^{-20}}$. The Taylor and cluster arguments use only norms
and still apply. All moment upper bounds remain valid. For instance the
Euler summation formula
$\zeta(s)=s/(s-1)-s\int_1^\infty\{u\}u^{-s-1}\,du$ bounds each fixed
derivative at $\Re s=1/2$ by $O_j(T)$ on this block, more than sufficient
for the second component. At every simple root the vector slope is now
strictly positive. Denote this response by $\mathcal B^*$.

Choose $A_n=2^n$ and $q_n=2^{-n}$, so the multiplier inside the score is
$4^n$. At fixed height there are finitely many simple critical roots.
For each one strictly inside the block, its full interval of starting
times eventually contains no other critical root in the tested cell.
Writing the cell fraction as $u\in(0,1)$, differentiability and nonzero
slope give response tending to one for every such $u$. Dominated
convergence gives one per interior simple root. The triple-zero error
above vanishes, and the endpoints do not contribute. Consequently, with
$S^\circ$ the number of simple critical roots in the **open** block,

$$
 0\le \sup_{n\ge m}\mathcal B_T^*(2^n,2^{-n})-\frac{S^\circ}{D}
 \le C_{P,\theta}2^{-m}\qquad(m\ge0).
$$

This bound is uniform in large $T$. The lower inequality uses a fixed-$T$
limit, so it asserts no finite uniform resolution. A boundary simple
root at $2T$ changes the half-open count by at most one. Dyadic density
one is equivalent to cumulative density one by summing the nonnegative
deficits over halved blocks, or differencing the asymptotics in the
reverse direction.

### Open arithmetic bound

It suffices, and is necessary, that for each $\epsilon>0$ and integer
$m\ge0$, all sufficiently large $T$ have some $n\ge m$ with

$$
 \mathcal B_T^*(2^n,2^{-n})>1-\epsilon .
$$

This is a single lower estimate involving bounded real Hardy samples. It
requires no gap law and no separate assertion about small derivatives.
The supremum is over arbitrarily fine resolutions, so its equivalence to
the target does not evaluate it. No lower estimate tending to one has
been obtained here. In particular, a bounded moment from Fujii controls
clustering errors, a Selberg exponent controls the exterior, and neither
gives a unit main term. [Ford–Meng–Zaharescu](https://arxiv.org/abs/1511.06814)
control fixed-dimensional phase statistics. Those do not supply the
shrinking-scale sign average. The [Gaudin spacing comparison](https://www.jstor.org/stable/2007890)
is useful as a numerical benchmark. Substituting the model spacing law
would insert additional unproved information on the actual zeros.
## 7. An exact finite certificate with the triple-root cost paid locally

[HardyZSimpleCertificate](Analysis/HardyZSimpleCertificate.lean) uses the
complex amplitude $Y(t)=\zeta(1/2+it)M(t)$, whose norm equals $|Z(t)|\,|M(t)|$.
Here $Y$ differs from $ZM$ by a phase. Use the derivatives of **the chosen
amplitude** consistently. For good endpoints $1\le a<b$, $c\ge0$, set

$$
 C(a,b)=\left[\Phi(cg(a),cg(b))-
 c(b-a)^2\int_a^b |Y'''(t)|\,dt\right]_+ .
$$

Then $C(a,b)\le S(b)-S(a)$, with coefficient one. The weight and gain may
even vary across consecutive cells. The construction `Weight.ofC3` supplies the data for any $C^3$
complex multiplier. The theorem `simple_cell` specializes to $M=1$.
The proof uses the analytic order of zeta, reflection and the Hardy sign
identity. No density estimate is needed for this finite result.

There is an exact gain optimization. Put $d=D_0(g(a),g(b))$ and
$e=(b-a)^2\int_a^b|Y'''|$. The payoff is $[\min(1,cd)-ce]_+$.
If $d=0$ its value is zero. If $d>0$ it is maximized by $c=1/d$ with
value $[1-e/d]_+$. The proof compares the two affine pieces at the
breakpoint. Thus one can test a grid without tuning a global gain.
In Lean these facts are `Weight.cell_optimal` and `Weight.best_cell`.
The remaining goal `CertificateLower` asks for total certified mass at
least $(1-\epsilon)N(T)$ eventually, for each $\epsilon>0$. We may use
the optimizing gains on all the cells. `density_of_certificate` proves
both requested conclusions from that one-sided bound.

In the shift average one can likewise use this correction for the vector
$(ZM,T^{-10}Z)$ on paper. It never increases the response. At each fixed
$T$, on a shrinking cell around a simple root the correction with
$c=4^n$, $h=2^{-n}/L$ tends to zero, since $ch^3\to0$. The corrected
average is bounded by $S^\circ/D$ for every $n$ and tends to that ratio.
Consequently its supremum over **any** tail is exactly $S^\circ/D$.
Thus arbitrarily fine maximization alone cannot supply the arithmetic
lower bound. One must show that the integral is large for the actual
Hardy values.

## 8. Why better exterior exponents alone cannot finish the proof

Here is a counterexample to an inference from the **count bounds alone**.
It does not model the zeta explicit formula. Let
$X(t)=(t/(2\pi))\log(t/(2\pi e))$ on its increasing large branch.
For each sufficiently large integer $k$, put one simple critical point at
each of $X(\gamma)=10k+j$, $1\le j\le8$. Put a reflected pair at
$X(\gamma)=10k+9$ with real parts $1/2\pm(\log\gamma)^{-2}$.
Start late enough that all displacements are at most $1/16$.

* $N(T)=X(T)+O(1)$ and each fixed-width count on
  $(t,t+A/\log U]$, $U\le t\le2U$, is $O_A(1)$ by the bound on
  $X'$. Thus all the fixed-order Fujii-type count bounds hold.
* The inclusive slope-two estimate with coefficient one holds for
  every $\sigma\in[1/2,1]$ at large heights. At $\sigma=1/2$ this follows
  from the total count. If $0<L(\sigma-1/2)\le1$, only the right-hand
  copies can contribute and their count is at most $N(T)/10+O(1)$,
  less than $TL e^{-2}$. For $L(\sigma-1/2)>1$, a contributing height
  satisfies $\gamma\le e^{\sqrt L}$. Its total count is
  $O(e^{\sqrt L}\sqrt L)$, whereas a nonempty tail has allowed bound
  at least $T^{7/8}L$. The Ingham exterior with its weaker exponent and
  logarithmic losses also holds.
* Both critical and simple-critical fractions tend to $4/5$. Replacing
  each reflected pair by a double critical point makes the critical
  fraction one and leaves the simple-critical fraction at $4/5$.
  The entire ordinate count process is unchanged by this replacement.

This isolates the role of the missing lower bound even if the slope-two
program in Compact Orbit is completed. The example makes no assertion
about the stronger mollified zeta identities.

## 9. An integer certificate from both endpoints

Write $F(t)=\zeta(1/2+it)m(t)$ for any admissible complex multiplier,
$h=b-a>0$, $X=|F(a)|$, $Y=|F(b)|$, and
$E=h^2\int_a^b |F'''|$. Use the pulse $P$ from §2. For $a<r\le b$ put

$$
 L(r)=\int_a^r(t-a)^2 |F'''(t)|\,dt,\qquad
 R(r)=\int_r^b(b-t)^2 |F'''(t)|\,dt.
$$

Score **one** if $P=1$ and no such $r$ satisfies both $2X\le L(r)$
and $2Y\le R(r)$. Score zero otherwise. This is `Weight.hit`.
The pulse agrees with the observable sign change on good endpoints.
The scores telescope to a lower bound for the number of simple
critical roots. No upper bound on any zeta moment enters this assertion.

Indeed, without a simple critical root a pulse forces an odd multiple
critical root of order at least three. There $F,F',F''$ vanish. The
signed identity in `weighted_third_identity` is

$$
 \int_u^v(t-c)^2 F'''(t)\,dt
 =[(t-c)^2 F''(t)-2(t-c)F'(t)+2F(t)]_u^v .
$$

Using $c=a,b$ on the two sides gives the two necessary inequalities.
The endpoint weighting is sharp for a cubic $(t-r)^3$. If $r$ is the
midpoint and $|F'''|\le K$, already $\min(X,Y)>Kh^3/48$ rules out
*every* split, since one side has length at most $h/2$.

### Optimizing the split when only the unweighted integral is available

If both inequalities hold, each cubed endpoint root has a bound of
the form $2x^3\le l^2 B_l$, with $l=r-a$, $x=X^{1/3}$ and
$B_l=\int_a^r |F'''|$. The two lengths sum to $h$ and the two budgets
sum to $E/h^2$. Hölder, or the exact remainder
$x^3+2v^3-3xv^2=(x-v)^2(x+2v)$, gives

$$
 2(X^{1/3}+Y^{1/3})^3\le E .
$$

This is the minimum budget in these relaxed inequalities, at lengths
proportional to the two cube roots. At a zero endpoint use a limit or
the polynomial form. The strict reverse inequality and a pulse certify
a full hit. With $d=D_0(|m(a)|Z(a),|m(b)|Z(b))$ and any $c\ge0$,

$$
 [\min(1,cd)-cE/16]_+\le \mathrm{hit}\le S(b)-S(a).
$$

The left bound includes the optimized old score at $c=1/d$ by domination.
For $X=Y=d$ the new threshold is $E<16d$. The weaker test
$E<2(X+Y)$ still works arbitrarily close to one endpoint.
See [two-sided Taylor](Analysis/HardyZTwoSidedTaylor.lean) and
[integer test](Analysis/HardyZIntegerCertificate.lean).

## 10. A quadratic mesh estimate for arbitrary grids

Let $[a,b]$ be partitioned by good endpoints with maximum step at most
$h$. Set $H$ equal to the total hits, $v=F'$, $w=F''$, $z=F'''$,
$V=2\int_a^b |w||z|$ and let $B>0$. On the simple critical roots in
$(a,b]$, write $M_B=\sum\min(B^2,|v(\gamma)|^2)$. Lean proves

$$
 \boxed{\quad
 M_B\le B^2 H+h^2(4|w(a)|^2+6V)+\tfrac12 h^3\int_a^b|z|^2,
 \qquad H\le S(b)-S(a).
 \quad}
$$

Here is the proof. On each cell $I$ the mass minus $B^2$ times the hit
is bounded by $(\int_I (|w|+h|z|/2))^2$. For two or more odd critical
roots this follows from the cluster inequality of §4 applied to just
those roots. Higher odd orders have zero slope. For one odd critical
root $r$, the only case requiring a bound is a missed pulse. The weighted
Taylor inequalities for $F$ at $r$ give
$X+Y\ge |I|(|v(r)|-\int_I|w|)$, and a miss gives
$2(X+Y)\le |I|^2\int_I|z|$. This proves the assertion.

Subtract $(h^3/2)\int_I |z|^2$ from the cell deficit. Cauchy–Schwarz
bounds the remainder by $2h^2\sup_I |w|^2$. Each cell with positive
remainder contains a root. For three such cells let $J$ run from the
first left endpoint to the last right endpoint. For any $t\in J$,
take a real linear functional of norm at most one attaining $|w(t)|$ on
$w(t)$. The projection of $F$ has three zeros. Two applications of
Rolle give a zero of the projected $w$ inside $J$. Differentiating its
square gives $|w(t)|^2\le 2\int_J |w||z|$. Group consecutive positive
remainders in threes from the right. Only the initial group of size
at most two needs the additional $|w(a)|^2$ per cell. Their integration
ranges and those of the triples have disjoint interiors. This proves
the displayed inequality. No assumption on root spacing or local
multiplicity appears.

The exact stop-loss identity is
$B^2(S(b)-S(a))-M_B=\sum(B^2-|v(\gamma)|^2)_+$.
On the dyadic block of §4 take $B=\delta L$, $h=q/L$, $q\le1$.
The moments in §4 give $\int |w|^2\ll TL^4$ and
$\int |z|^2\ll TL^6$. The initial curvature costs at most its average
plus $V$ by the fundamental theorem of calculus. Thus the normalized
mesh loss is $O_{P,\theta}(q^2/\delta^2)$. In particular,

$$
 \frac H D \ge \frac{\#\{\gamma\in\mathcal S: |F'(\gamma)|\ge\delta L\}}D
       -O_{P,\theta}((q/\delta)^2)
$$

for a full block with good endpoints. Trimming the boundaries by
$O(1/L)$ adds $O(1/T)$. This use of the published moment estimates is
on paper. The finite inequalities are formalized in
[missed slopes](Analysis/HardyZMissedSlopes.lean),
[grid energy](Analysis/HardyZGridEnergy.lean),
[three-root variation](Analysis/HardyZTripleVariation.lean) and
[quadratic mesh](Analysis/HardyZQuadraticMesh.lean).

## 11. What the lower bound does and does not give

At each fixed $T>1$ use $m=1$ and nodes

$$
 t_{n,i}=1+\frac{i(T-1)}{n+\sqrt2},\qquad 0\le i\le n.
$$

Two positive-index nodes on different grids cannot coincide, by
irrationality. Finitely many zero heights spoil only finitely many
grids. Since $t_{n,n}\uparrow T$ from below, the only possible terminal
loss is the simple critical root at $T$ itself. There is no zero at
height 1. The slope of $F$ is nonzero at every simple root. Choose
$B>0$ below their finite minimum, or arbitrarily for an empty set.
For instance any mesh bound $0<h\le1$ with
$h\int_1^T(|w|+|z|/2)^2<B^2$ suffices by the first cell estimate of
§10. The integer count can then miss less than one root, hence none.

Lean proves eventual equality with the open-interval count in
[exact recovery](Analysis/HardyZExactRecovery.lean) and
[regular sampling](Analysis/HardyZRegularMesh.lean). In
[detector floor](Analysis/HardyZDetectorFloor.lean), the existing
cumulative Theorem D implies a lower bound of
$0.67250070367941\,N(T)$ for every sufficiently large $T$ and then
every sufficiently large $n$ depending on $T$. This transfers a
known constant. It gives no effective choice of $n(T)$.
`simple_iff_regular` and `simple_iff_slope` prove that a sharp
$(1-o(1))N(T)$ lower bound for this regular count or for unrestricted
optimized capped slope mass is equivalent to density-one simplicity
on the critical line. Sending the cap to zero at fixed height cannot
supply that lower bound.

The [clustered trace argument](HARDY_CLUSTERED_TRACE.md) gives a
separate paper estimate with the mesh prescribed in advance.
