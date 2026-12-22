# The ordinary-prime bound at the 3L transition

**22 December 2026.** The fixed-margin estimate for the actual primes
is open. Assuming RH, and using the mixed-moment estimates in
[Yuanda Xu's preprint](https://arxiv.org/abs/2611.34546), we get the
following paper upper bound for the statistic in the
[signed band note](THEOREM_CATALOG_SIGNED_PRIME_BAND_20261222.md):

$$
 \limsup_{T\to\infty}\frac{\mathcal P_3(T)}{N(T)}
 \le\frac{2373159841540315982206201}{4054050000000000000000000}
 <0.585381 .                                                     \tag{1}
$$

This improves the coefficient $0.654999$ from the bounded-frequency
argument in that note. The comparison concerns these two bounds for
the packet. It is not a claim of an optimal multiplicity estimate.
It includes **distinct** occurrences extremely close to one another,
even at different heights. No simplicity or spacing conjecture enters.
Dirichlet GRH is allowed and is not needed in these reductions.

The desired bound is on the **unnormalized** quantity. We also give a
sufficient single-site test with an absolute threshold of two. An
isolated multiple zero can be invisible in (1) and is visible in that
test.

## Formal scope

[OrdinaryPrimeThree.lean](Analysis/OrdinaryPrimeThree.lean) is in
RiemannResearch.Analysis.MontgomeryPrimeTrace.CriticalTriangle.Energy.SignedBand.

| Declaration | Verified statement |
|---|---|
| loss_exact, integrated_change | Two completed squares bound the change of a centered second moment |
| three_bound, three_simplicity | The integrated budget suffices at the actual 3L transition. The cofinal 17/4 bound then implies simplicity |
| close_far, excess_split | Exact separation of ordered neighbors, distant pairs, the reflected block and the truncation error |
| integer_line, score_bound | Squaring an affine residual dominates the integer neighbor count |
| packet_le_envelope, envelope_zero, three_upper | Finite upper bound with a monotone packet envelope, including ties |
| endpoint_arithmetic | Exact arithmetic on the five stated limiting moments |
| score_criterion | A cofinal fixed margin below two in the weighted score implies the requested bound and global simplicity under the analytic inputs |

The analytic estimates giving the trace and integrated budget, the
specializations to zeta derivatives and the use of Xu's moment
formulas are paper arguments. Lean checks neither those external
estimates nor (1) as an analytic limit, and the cofinal upper estimate
is an explicit hypothesis in the simplicity theorem.

## The 3L transfer at absolute accuracy

Use $L=\log T/(2\pi)$, $D=TL$, $\nu=N(T)/D$,
$r=(D\nu^2)^{-1/3}$ and $h=r/L$. Keep $F=f^2$, $w(u)=h\widehat F(hu)$,
$W$, $S=S_W$, $B=S_{W^2}(0)$ and the blended row $Q_3$ of the
[signed band note](THEOREM_CATALOG_SIGNED_PRIME_BAND_20261222.md).
Thus $Q_3=S+1/2$ below $3L$ in absolute frequency, equals the
ordinary-prime row above $4L$, and interpolates linearly between the
rows in the transition band. Put $X=S+1/2$ and $b=1+T^{3/4}(1+u^2)$.
Define

$$
 \Delta_T=\int w(u)\left(\frac{X(u)^2}{b(u)}
                       +(1+b(u))(Q_3(u)-X(u))^2\right)du .
$$

Writing $e=Q_3-X$, subtract $Q_3^2-X^2$ from the parenthesis to
get $(X-be)^2/b$. Adding the difference instead gives
$(X+be)^2/b+2e^2$. Consequently

$$
 \left|\mathcal P_3-\mathcal E_T-\frac14-\int wS\right|\le\Delta_T .
                                                                    \tag{2}
$$

The two parabolic integrations in Lean implement the measure $w(u)du$.
The explicit formula under RH gives $\int wS=\sum_\gamma W(\gamma)
F(\gamma/h)\ge0$, and this is $O(h^4)$ by decay and the unit zero
count. The lower sign of (2) needs only nonnegativity.

Here are the details ensuring that this particular budget goes to zero.
The signed band note bounds the integral of $|S|^2$ over **any** unit
interval by $O(T\log^4 T)$. Since $w\ll h$, summing the first part of
the budget over these intervals costs $O(hT^{1/4}\log^4 T)$.
In the second part the constant error from $(1-W(0))/2$, multiplied
by the gate, costs $O(T^{-3}(1+T^{3/4}(1+h^{-2})))$ because
$w$ has unit mass supported on $[-A/h,A/h]$, $A=21/20$.
For the other errors, on the intervals $3L+j\le |u|\le3L+j+1$
the squared $L^2$ norm is bounded by
$O(T^{-1/2}e^{-2\pi j/3}(\log T+j)^8)$ by (2)–(5) of that note.
Applying $(a+b)^2\le2a^2+2b^2$ to the split, the total is

$$
 \Delta_T\ll hT^{1/4}\log^{10}T+
 T^{-3}\big(1+T^{3/4}(1+h^{-2})\big)=o(1).
$$

The continuous rows follow from compact Fourier supports and local
finiteness. This supplies the budget and continuity conditions of
ThreeInput. Its occurrence data come from the linear explicit formula
as detailed in the [packet note](THEOREM_CATALOG_PRIME_PACKET_ENERGY_20261222.md).

If $\mathcal P_3\le17/4-\epsilon$ cofinally, (2) yields
$\mathcal E_T<4$ at those sufficiently large heights. Both orders and
both signs of any repeated positive ordinate below $T$ would already
contribute four. This proves the conditional implication directly,
without an auxiliary hypothesis about a low-frequency main term.

## The finite bound and the single-site test

Let $R=T+\sqrt T+\log^2 T$. Use the chronological positive occurrences
through $R$, including every copy of a repeated zero. Write $w_i=W(\gamma_i)$,
$x_i=\gamma_i/h$ and $0\le w_i\le C=1+O(1/T)$.
For a physical radius $d>0$, let $j_i$ count the **other indices**
with $|\gamma_j-\gamma_i|\le d$ in this list. Put

$$
 \ell(j)=1+\frac{829}{2000}(j-1),\qquad
 F^*(a)=\sup_{|x|\ge a}F(x).
$$

For every integer $j\ge0$, $j\le\ell(j)^2$. At $j=1$ there is
equality, and expanding at $j=2+m$ gives a quadratic with all
positive coefficients for $m\ge0$. In particular the inequality
does not require a continuous majorization between one and two.

Give each label numbers $a_i\ge0$ and $z_i\in\mathbb C$ such that
$a_i\le|x_j-x_i|$ for every neighbor, and
$\Re z_i\ge\ell(j_i)$ whenever $j_i>0$. The ordered close-pair
sum on this positive list is then at most
$C^2\sum_i F^*(a_i)|z_i|^2$. Accounting for both height signs gives

$$
 \mathcal P_3\le \tfrac14+2 C^2\sum_i F^*(a_i)|z_i|^2+E_{\rm rem}. \tag{3}
$$

Exactly, the remainder used for this inequality is the energy lost
on truncating the two signed lists, twice the reflected block
$\sum_{i,j}w_iw_j F(x_i+x_j)$, twice the **ordered** positive
contribution at distances greater than $d$, the linear mean and
$\Delta_T$. By the shell proof of (5) in the packet note, for
$h\le d\le1$ and large $T$ this is

$$
 O\left((\log T)^{-2}+T\log^2T\,h^4d^{-4}+h^4+\Delta_T\right).   \tag{4}
$$

In particular $d=T^{-1/12}$ gives $o(1)$. The shorter radius
$d=T^{-7/24}$ gives $o(N(T))$, which will be used only for (1).

### A criterion with no prescribed adjacent ranks

Use $d=T^{-1/12}$ in this subsection. At $\rho_i=1/2+i\gamma_i$
set

$$
 a_i=\frac{2|\zeta'(\rho_i)|}
 {h\big(|\zeta''(\rho_i)|+T^{-1/24}\big)} .
$$

The standard implication RH to Lindelöf, the functional equation and
Cauchy's formula on circles of radius $1/\log T$ give
$\sup_{0\le t\le R+1}|\zeta^{(m)}(1/2+it)|\ll_m T^{o(1)}$
for fixed $m$. Small bounded heights are covered by compactness.
Taylor expansion at $\rho_i$ to order two for another zero at
distance $g\le d$, $g>0$, gives
$2|\zeta'(\rho_i)|\le g(|\zeta''(\rho_i)|+
g\sup|\zeta'''|/3)$. The last correction in parentheses is at most
$T^{-1/24}$ eventually. For a tie $\zeta'(\rho_i)=0$.
Thus $a_i$ is a certified lower bound on each scaled separation,
including zero.

For a local prime witness set $K(y)=(\sin(\pi y)/(\pi y))^2$,
$K(0)=1$, and let $D_i$ be the Guinand–Weil expression for
$b_i(t)=K(L(t-\gamma_i))$. Explicitly, with $g_0$ the gamma density
of the packet note and $u_n=\log n/(2\pi)$,

$$
 D_i=b_i(i/2)+b_i(-i/2)+\int g_0(t)b_i(t)dt
 -\frac1{\pi L}\sum_{n\le T}\frac{\Lambda(n)}{\sqrt n}
    (1-u_n/L)\cos(\gamma_i\log n).
$$

The pole terms must stay, in particular at low fixed heights.
Under RH this equals $\sum_\gamma K(L(\gamma-\gamma_i))$ over
all signed occurrences. The triangle transform of $K$ gives
$K(y)\ge1-\pi^2 y^2/3$ by the cosine lower bound.
Set $\eta=\pi^2 L^2d^2/3$ and $b=(D_i-1)/(1-\eta)$, so $b\ge j_i$
eventually. Use $z_i=0$ for $b<1$, and
$z_i=1+(829/2000)(b-1)$ otherwise.

Consequently one sufficient **open** arithmetic and derivative
estimate is

$$
 \sum_{0<\gamma_i\le R} F^*(a_i)|z_i|^2\le 2-\epsilon'
 \quad\text{at arbitrarily large }T.                             \tag{5}
$$

Equation (3) and $C=1+O(1/T)$ give the desired bound with a fixed
margin. The envelope may also be replaced by the explicit larger
$15/(15+(\pi A a_i)^4)$ from the signed band note.
All computations in this test use one site at a time. They still use
the actual occurrence list. In particular a double zero contributes
at least two to (5), so deleting repetitions would invalidate it.

## Derivation of the normalized bound (1)

Here we use the limiting moments from [Xu, Sections 2–5](https://arxiv.org/pdf/2611.34546).
In particular, the mixed moment in Corollary 4.4 uses Theorem 5.1.
The argument below extends a local multiplicity test to **ordered
nearby labels at different heights**. It does not infer a spacing
estimate from the reported percentage of simple zeros.

### A test on each dyadic interval

Use a large local height $X$, write $\lambda=\log(X/(2\pi))$,
and fix $0<\theta<1/2<\psi<1$. These length exponents remain
fixed until after $X\to\infty$. Define

$$
 f_0(u)=\frac{1021}{2000}+\frac{41}{1250}u
   -\frac{17563}{10000}u^2-\frac{9761}{10000}u^3+\frac{547}{1000}u^4 ,
 \qquad P(x)=f_0((1-x)/2).
$$

Here $P(0)=0$. Put $f_\theta(u)=P(1-u/\theta)$ for $0\le u\le\theta$
and zero for $u>\theta$. The mollified derivative is

$$
 M_X(s)=\sum_{n\le e^{\theta\lambda}}
   \mu(n)f_\theta(\log n/\lambda)n^{-s},\qquad
 Y_i=\zeta'(\rho_i)M_X(\rho_i)/\lambda .
$$

Use Xu's kernel (3.2), whose generating polynomial is
$g(x)=1687/1600-831x^2/1000+119x^4/100$ on $[-1/2,1/2]$,
zero elsewhere. It integrates to one. Set $k=g*g$,
$k_\psi(v)=k(v/\psi)/\psi$, $K_\psi(y)=\widehat g(\psi y)^2$,

$$
 J_i=\frac1\lambda\sum_{n\le e^{\psi\lambda}}
  \frac{\Lambda(n)}{n^{\rho_i}} k_\psi(\log n/\lambda),\qquad
 Q_i=J_i+1-k_\psi(0)/2,\qquad
 Z_i=1-Y_i-t Q_i,\qquad t=\frac{829}{1000}.
$$

Here $Q_i$ is the local witness with offset, distinct from the
blended frequency row $Q_3$. For $X\le\gamma_i\le2X$ let $j_i(X)$
count every other signed occurrence at distance at most $X^{-7/24}$.
It is $O(\log X)$ by the unit count. Xu's (3.3), nonnegativity,
and $K_\psi(y)=1+O(y^2)$ near zero give, uniformly,

$$
 2\Re Q_i\le 2-\sum_\gamma K_\psi((\gamma-\gamma_i)\lambda/(2\pi))
         +O(1/\lambda)
 \le 1-j_i(X)+O(1/\lambda).
$$

The loss from replacing the kernel by one on these neighbors is
$O(X^{-7/12}\log^3 X)$. When $j_i(X)>0$ and a neighbor has
different height, first-order Taylor expansion with a second
derivative remainder gives $|\zeta'(\rho_i)|\ll X^{-7/24+o(1)}$.
At a tie it vanishes. The elementary absolute bound on the mollifier
is $O(X^{\theta/2})$. Thus $|Y_i|\ll X^{-1/24+o(1)}$ whenever
there is a neighbor. This is where the short radius is used.

We obtain $\Re Z_i\ge\ell(j_i(X))-O(1/\lambda)$ on occupied rows.
There $\ell(j_i(X))\ge1$, so the error can be absorbed
**multiplicatively**, uniformly in the number of neighbors.
Consequently

$$
 j_i(X)\le(1+O(1/\lambda))|Z_i|^2 .                              \tag{6}
$$

This holds trivially on empty rows as well. The slope $829/2000$
was chosen just above $\sqrt2-1$ in order to pay for two neighbors
in a single squared residual.

### The limiting moments

Average with a fixed smooth square window supported in $(1,2)$ at
scale $X$ as in Xu. At the endpoint $(\theta,\psi)=(1/2,1)$
write $f=f_{1/2}$, $a=1-k(0)/2$, and put

$$
 A_0=f(0)/2+\int_0^{1/2} f,\quad
 V=\frac{f(0)^2+\int_0^{1/2}(f')^2}{12},\quad
 m=-\int_0^1 u k(u)du,\quad
 c_f(u)=\frac{f(0)-f(u)}2+\int_0^u f-\frac{f(0)}2(u+u^2).
$$

The formulas of Lemmas 2.3 and 4.3 and Corollary 4.4 yield the
following endpoint values. The last column is obtained by integrating
polynomials, splitting at $1/2$ where needed.

| Moment | Endpoint expression | Value |
|---|---|---|
| $\Re\mathbb E Y$ | $A_0$ | $824809/1920000$ |
| $\Re\mathbb E Q$ | $m+a$ | $581500393/1732500000$ |
| $\mathbb E \lvert Y\rvert^2$ | $V+A_0^2$ | $3830297764827/14336000000000$ |
| $\Re\mathbb E Y\overline Q$ | $A_0(m+a)+\int_0^1 k c_f$ | $169448625414900581/864864000000000000$ |
| $\mathbb E \lvert Q\rvert^2$ | $\int_0^1u k(u)^2du+2am+a^2$ | $686273298721010093/4054050000000000000$ |

For entries $a_1,b_1,a_2,c_2,b_2$ in this order, the endpoint
mean square of $Z$ is
$1-2a_1-2t b_1+a_2+2t c_2+t^2 b_2$.
This is $0.2926900064799788\ldots$. The exact doubled value is
in (1). The parameters are selected to reduce this quadratic
subject to the integer inequality. Optimality is not used.

### Removing the smooth window without bounding the count by one

A lower bound on the proportion of simple zeros would not suffice.
Here the statistic in (6) is unbounded. Fix $0<\delta<1$, choose
$1<b<1+\delta$ and a real smooth function $v$ supported compactly
in $(1,1+\delta)$, positive on an interval whose endpoint ratio
exceeds $b$. The normalized window

$$
 U(y)=\frac{v(y)^2}{\sum_{m\in\mathbb Z}v(y/b^m)^2}\qquad(y>0)
$$

is a smooth square and its multiplicative translates sum to one.
For $R=T+\sqrt T+\log^2T$ count the neighbors among positive
occurrences through $R$ at radius $d=R^{-7/24}$. For each center
$\gamma_i\le R$ and each contributing scale $X=b^m$, we have
$X\le R$, hence the target count is at most $j_i(X)$. Extend the
weighted center sum at each scale to the whole window by positivity.

At fixed exponents let $V_Z(\theta,\psi)$ be the limiting residual
mean square. For every $\epsilon>0$, (6) and the moment limits bound
each sufficiently large scale by $(V_Z(\theta,\psi)+\epsilon)$ times
its weighted occurrence mass. The finitely many relevant smaller
scales cost $O(1)$, since their ordinates and neighborhoods lie in
a bounded interval. The sum of the weighted masses for $X\le R$
is at most $N((1+\delta)R)$. Divide by $N(T)$, take the limit
superior, then send $\epsilon,\delta$ to zero and finally take the
endpoint of the length exponents. This bounds the normalized ordered
positive pair count by the endpoint value of $V_Z$.

Apply (3) with $a_i=0$ or simply use $F\le1$ on those ordered
pairs. More precisely the estimate on their count applies directly
to the close sum before the residual bound in (3). Equation (4)
is $o(N(T))$ at this radius, and $C\to1$. The two height signs
give exactly the factor two in (1).

The result leaves the absolute estimate unresolved. Even a
vanishing normalized upper bound would allow a finite set of
multiple zeros. A proof of (5) would have to control the weighted
derivative and prime witness together at an absolute scale.

## A finite ordinary-prime sampling test at the same constant

Take $R_0=T+2\sqrt T$, $U=R_0+1$, $u_m=(m+1/4)/U$ and
$A=21/20$. Under RH we obtain on paper

$$
 \frac1U\sum_{\substack{m\in\mathbb Z\\ |m+1/4|\le AU/h}}
    w(u_m)Q_3(u_m)^2 - B=\mathcal P_3(T)+o(1).                    \tag{7}
$$

There are $O(T/h)$ samples. The prime sums at each frequency can
still be extremely long. A fixed cofinal margin transfers in either
direction after a possible decrease of the margin.

First use $X=S+1/2$ as in (2). The signed occurrence list gains
an atom of weight $1/2$ at zero. Write $\omega_i$ for these weights.
As a function of $\theta$, the continuous periodic sum
$U^{-1}\sum_m (w X^2)((m+\theta)/U)$ has Fourier coefficients

$$
 A_\ell=\sum_{i,j}\omega_i\omega_j
 F((\gamma_i-\gamma_j+\ell U)/h)\ge0 .
$$

Integrate one period and apply Fourier inversion. The series is
absolutely convergent since $\sum_i\omega_i<\infty$ and the sum
of the packet over any shifted lattice of spacing $U/h\ge1$ is
uniformly bounded by quartic decay. Thus $A_0=\int wX^2$ and the
terms $\ell=\pm1$ give $2A_1\cos(2\pi\theta)$, zero at $1/4$.

For labels inside $[-R_0,R_0]$ and $\ell\ge2$ the shifted distance
is at least $2+(\ell-2)U$. For the second label, sum inverse
fourth powers by unit shells from this distance, costing
$O(\log T\,(2+(\ell-2)U)^{-3})$. After summing over shifts and
the first label the cost is $O(T\log^2 T\,h^4)$. The exterior mass
is $O(T^{-1}\log T)$ by the cubic tail past $T+\sqrt T$. The
other list periodized by $U$ has mass $O(\log T)$ on each unit
interval, since boundedly many translates meet $[-3T,3T]$ and
the rest sum by the cubic tail and unit zero counts. Thus pairs
with an exterior label cost $O(T^{-1}\log^2 T)$. This proves (7)
for the shifted trace.

To justify the prime replacement at the sampled frequencies, use
on each unit interval $I$ with enlargement $I^+$ by one on both sides

$$
 U^{-1}\sum_{u_m\in I}|f(u_m)|^2\ll
 \int_{I^+}|f|^2+U^{-2}\int_{I^+}|f'|^2 .
$$

This follows by the fundamental theorem of calculus and
Cauchy–Schwarz on disjoint cells of length $1/U$. Each of the
unit-interval bounds in the signed band note holds for the
derivative of the corresponding row with an extra factor $O(T)$
in norm.

* For $S'$ replace the weights in the shell proof by
  $2\pi|\gamma|W(\gamma)$. After division by $T$ these are bounded,
  with total mass and log-weighted mass $O(T\log T)$ and
  $O(T\log^2T)$ by exterior decay.
* In (4) there, differentiation of the transform of $V(t)D(t)$
  inserts $-2\pi i t$. The box and tail integrals now give the
  extra factor $O(T)$ in $L^2$. Choose the fixed smooth cutoff to
  cover the enlarged interval of relevant bases.
* In (5) there, use $|\widehat V'(v)|\ll T\min(T,1/|v|)$ from
  the integral and variation bounds on $tV(t)$. The shifted
  gamma integral also incurs a factor $O(T)$.

The fixed enlargement changes the exponential estimates by bounded
factors. Apply the sampling bound to the errors before multiplying
by the bounded gate. The discrete unit-interval norms with mesh
weight $1/U$ therefore satisfy the same bounds as their continuous
counterparts. The constant error $O(T^{-3/2})$ is harmless by the
sup bound on $S$ and the $O(1)$ mesh mass of $w$. The other errors
cost $O(h T^{1/4}\log^6 T)=o(1)$ by discrete Cauchy–Schwarz and the
same geometric sum as in the signed band note. This proves (7) for
the actual blended prime row. An independent upper bound on the
finite expression remains open.
