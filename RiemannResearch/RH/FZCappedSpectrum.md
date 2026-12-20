# How far does RH take the capped upper test?

All sums use the actual positive zeta ordinates through height $T$ with
each occurrence retained. Let $L=\log T$, $D=TL/(2\pi)$ and
$x_i=\gamma_i L/(2\pi)$. We use

$$
P_T(q)=D^{-1}\#\{(i,j):0<x_j-x_i\le q\},\qquad
C_T=D^{-1}\#\{(i,j):x_i=x_j\}.
$$

Thus $C_T=\sum_\gamma m_\gamma^2/D$. No simplicity assumption enters the
estimates below. Define $G(q)=\int_0^q (1-\operatorname{sinc}^2(\pi u))\,du$,
with $\operatorname{sinc}(v)=\sin(v)/v$ extended by continuity. For
$0\le a<b$ write $M(a,b)=G(b)-G(a)+\mathbf1_{a=0}$.

The [test](../Analysis/FZAnnularCapped.lean) retains at most $2J+1$
candidate partners of each source occurrence after cutting and binning.
It asks for a value at most $M(a,b)+\varepsilon$ on some admissible grid at
every sufficiently large height, for each rational shell, fixed $J$ and
$\varepsilon>0$. See the [cut and histogram definitions](FZAnnularPairs.md).

## What follows for the counts

* `cap_ceiling` works as soon as $2J+1\le M(a,b)$ since the entire
  numerator is at most $(2J+1)N(T)$. This includes $J=0$, $a=0$ for
  every $b>0$, and the sufficient width condition
  $b-a+\mathbf1_{a=0}\ge 2J+3/2$. These cases use only count normalization.
* Under RH, [the uniform bound](../Analysis/FZCappedAllowance.lean) gives a
  constant $K\ge0$ and, for each fixed real shell at all sufficiently
  large heights,

$$
H^{(J)}_T(a,b)\le M(a,b)+8+4h(b+2),\qquad
h(B)=8+\sqrt{K+1+4\log(1+B^2)} .
$$

  This holds simultaneously for all caps, all cuts and origins and all
  meshes $0<\delta\le1$. The allowance is sublinear in $b$ but does
  **not** go to zero with $T$ at a fixed shell.
* For $\alpha>0$ and an eventually positive phase budget $d(T)=o(\log T)$,
  [the exact equivalence](../Analysis/FZCappedUpper.lean) under RH is

$$
\text{CappedUpper}(\alpha,d)\quad\Longleftrightarrow\quad
\text{PositiveGapPCC}.
$$

  In particular one cannot count a deduction from positive-gap PCC as an
  independent proof of the test. Previously the converse required also
  $C_T\to1$. The new short-window bound supplies the moment hypothesis
  of [the collision argument](../Analysis/MontgomeryPositiveGapDensity.lean),
  so positive-gap PCC would give this limit under RH. No such limit is
  used to prove the RH estimates here.

## Sharp one-sided estimate below frequency one

Let $F_T(x)=2|\sum_i\exp(ixL\gamma_i)|^2/D$. Under RH, for each fixed
$0\le u<v<1$, `subunit_of_RH` gives

$$
\limsup_{T\to\infty}\int_u^v F_T(x)\,dx
\ \le\ \mathbf1_{u=0}+v^2-u^2.
$$

1. [Resonance](../Analysis/FZCappedResonance.lean) applies the repository's
   proof of the real-base Landau formula of Ford, Meng and Zaharescu
   ([Lemma 1](https://arxiv.org/abs/1511.06814)). RH identifies the complex
   zero sum with the ordinate sum. For $x\ge L^{-2}$ put $s=xL$. The
   inequality $|w|\,|\int_0^T e^{itw}\,dt|\le2$ lets us replace $e^{-s/2}$
   in the main term by $n^{-1/2}$ at the nearest prime power with a
   bounded kernel error. At $s=\log n$ the two factors already agree.
   With $w=s-\log n$ the exact squared peak is

$$
\left(\frac{\Lambda(n)}{2\pi\sqrt n}
  \left|\int_0^T e^{itw}\,dt\right|\right)^2
=\frac{\Lambda(n)^2}{n L^2} D^2
  \operatorname{sinc}^2\!\left(\pi D(x-\log n/L)\right).
$$

2. [Packet integration](../Analysis/FZCappedPacket.lean) majorizes by the
   sum of these nonnegative squares on a slightly enlarged interval of
   log primes and prime powers. Each translated squared sinc multiplied
   by $D^2$ has integral $D$. Use $\Lambda(n)\le\log n$ and the proved
   Mertens estimate to bound the resulting coefficient sum. With fixed
   padding and quadratic slack the normalized Landau error is bounded
   by a constant times $T^{v-1}L^3$. Send the slack and padding to zero
   after the height limit. The resulting bound away from the central
   interval is $2v(v-u)$.
3. [The central interval and refinement](../Analysis/FZCappedSubunit.lean)
   use the exact flat-reference decomposition. On $|x|\le L^{-2}$ the
   multiplier $|x|L$ costs at most $1/L$. The prefix Plancherel bound
   makes the normalized squared residual tend to zero. The reference
   contributes at most one. Bisecting the rest $n$ times gives excess
   $2^{-n}(v-u)^2$ over $v^2-u^2$. Only one subinterval touches zero.

## From frequency to windows

The normalized triangular sum is
$Y_T(q)=D^{-1}\sum_{i,j}(q-|x_i-x_j|)_+$. Its diagonal includes all
ordered pairs of coincident copies. The exact filter identity is

$$
8Y_T(q)-Y_T(2q)=\int_0^\infty W_q(x) F_T(x)\,dx,\qquad
W_q=8\widehat{\mathrm{tent}}_q-\widehat{\mathrm{tent}}_{2q}.
$$

Here the tent of radius $q$ is $(q-|x|)_+$. The left side dominates
$4Y_T(q)$ by the doubling bound. On $[0,1/2]$ the spectral estimate
contributes $W_q(0)=4q^2$ and a continuous part bounded using
$2x W_q(x)\le 32q^2 x/(1+q^2x^2)$. On $[1/2,1]$ the comparison
$W_q\le192W_{1/4}$ suffices. Beyond one the existing tail estimate
bounds the cost by a constant times the unit moment. Thus for each
fixed $q\ge1$, eventually in $T$, [the window estimate](../Analysis/FZCappedWindow.lean)
gives

$$
Y_T(q)\le q^2+4\log(1+q^2/4)+K .
$$

The constant is independent of $q$. Taking a sufficiently large fixed
$q$ gives `ShortWindowSecondMomentUpper`. Secants at $q\pm h(B)$,
the lower bound $Y_T(q)\ge q^2-1$ for fixed $q$, and positivity at
the lower boundary give, for each fixed $0\le q\le B$,

$$
-h(B)-1\le P_T(q)+C_T/2-q\le h(B)
$$

eventually in height. Apply this at $0,2,\max(0,a-2),b+2$.
The term $P_T(2)$ covers small reversed gaps admitted by binning and
$C_T$ covers possible coincidences at the enlarged lower endpoint.
This yields the stated uniform allowance.

## A sharper bound for small gaps

The [triangular test](../Analysis/FZCappedFejer.lean) gives an
independent bound on the cost of multiple ordinates. For $0<R<1$
the exact normalized pair sum is
$
D^{-1}\sum_{i,j}\operatorname{sinc}^2\big(\pi R(x_i-x_j)\big)
=\int_0^R \frac{1-x/R}{R} F_T(x)\,dx .
$
The right side is eventually at most $1/R+R/3+\varepsilon$ by the
subunit estimate. Keep all coincident pairs and the pairs with
$0<|x_i-x_j|\le q$. Using $1-\operatorname{sinc}^2 y\le y^2/3$
and choosing $R$ sufficiently close to one gives, for each fixed $q\ge0$,

$
 C_T+2\big(1-(\pi q)^2/3\big)P_T(q)\le 4/3+\varepsilon
$

eventually. This does not require a bound on the spectral mass near one.
At $q=0$ it gives the upper bound $4/3$ for the limiting superior
of $C_T$.

If $0\le a<b<\sqrt{3/2}/\pi$, choose $q>b$ with the same strict
upper bound. Then the coefficient of $P_T(q)$ exceeds one.
At each height a fine enough mesh has $P_T(2\delta)=0$ because only finitely
many strictly positive gaps occur. This step discards no coincidences.
When $a>0$ choose $2\delta<a$ too. The [small-shell bound](../Analysis/FZCappedSmall.lean)
is then
$
H^{(J)}_T(a,b)\le \mathbf1_{a=0}+\tfrac13+\varepsilon
$
for all caps and all cuts on that grid. For $a>0$ one subtracts
$C_T\ge N(T)/D$ from the joint bound. The remaining cost $1/3$ can
still exceed $G(b)-G(a)$.

## Conditional research reduction

[The sufficient condition](../Analysis/FZCappedUpper.lean)
`capped_of_edge_high` joins the subunit estimate to the existing
positive-filter and window inversion theorems. Its two additional
obligations are open.

| Input | Estimate still needed |
| --- | --- |
| `EdgeUpper` | For each $\varepsilon>0$, some $0<c<1$ gives $\int_c^1 F_T\le\varepsilon$ eventually. |
| `HighZeroPowerUpper` | For each $1\le u<v$ and $\varepsilon>0$, $\int_u^v F_T\le2(v-u)+\varepsilon$ eventually. |

The error $T^{v-1}L^3$ explains why the first estimate cannot simply be
read off at $v=1$. The second asks for sharp bounds on every fixed
high-frequency interval. The direct cap bound and the logarithmic
moment estimate do not supply these two inputs. Full capped upper
bounds, positive-gap PCC and density-one simplicity remain unproved
here under RH alone.
