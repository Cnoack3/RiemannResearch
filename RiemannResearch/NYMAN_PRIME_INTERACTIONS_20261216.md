# Rational Nyman trials and missing prime sets

We normalize the proposed centered product to equal one at the first atom.
The [integer-jump calculation](LEGAL_TAIL_CAPACITY_CLOSURE_UPDATE_20261127.md)
uses the actual slope of the trial, with no moment constraint. The [verification summary](#lean-scope)
separates the formal theorems from the paper deductions.

## Physical energy

For each index in a finite set $S$, take coprime integers $0<b_i<d_i$,
$a_i=b_i/d_i$, and $c_i\in\mathbb C$. Set
$$
 A=\sum_i c_i a_i,\quad C_d=\sum_{i:d_i=d}c_i,\quad
 J(k)=A-\sum_{d\mid k}C_d,\quad
 R(u)=1-\sum_i c_i(a_i\lfloor u\rfloor-\lfloor a_i u\rfloor).
$$
Here $C_1=0$, so $J(1)=A$. With
$g_a(t)=a\lfloor1/t\rfloor-\lfloor a/t\rfloor$, the substitution $u=1/t$ gives
$$
 E=\left\|\mathbf1-\sum_i c_i g_{a_i}\right\|_{L^2(0,1)}^2
   =\int_1^\infty |R(u)|^2 u^{-2}\,du.
$$
For $0<h\le1/2$ with $b_i h\le1$, distinct jumps of
$\lfloor a_i u\rfloor$ away from an integer $k$ are at distance
at least $1/b_i$ from it. Thus $R$ is constant on each of $(k-h,k)$ and $(k,k+h)$. Its value on $(1,1+h)$ is $1-A$. For $k\ge2$
let $x_k,y_k$ be its left and right values. Then
$x_k-y_k=J(k)$ by reduction of the fractions. Integrating $u^{-2}$ over these intervals gives the inverse masses
$$
 u_k=k(k-h)/h,\qquad v_k=k(k+h)/h.
$$
The exact identity
$$
 \frac{|x|^2}{u}+\frac{|y|^2}{v}
 =\frac{|x-y|^2}{u+v}+\frac{|v x+u y|^2}{uv(u+v)}
$$
yields, with $G_h$ the complement of all these open cells in $[1,\infty)$,
$$
 E=h\left(\frac{|1-A|^2}{1+h}+\frac12\sum_{k\ge2}\frac{|J(k)|^2}{k^2}\right)
 +\sum_{k\ge2}\frac{|v_k x_k+u_k y_k|^2}{u_kv_k(u_k+v_k)}
 +\int_{G_h}|R(u)|^2\frac{du}{u^2}.
$$
Indeed the cells are disjoint, including at $h=1/2$ where adjacent
endpoints are excluded. Countable additivity for a nonnegative integrable
function justifies every sum and proves convergence. Endpoints have mass zero.

## Divisibility and orthogonality

Write $Z=\sum_{k\ge1} k^{-2}=\zeta(2)$, $w_k=k^{-2}$ and
$\mathbb P(K=k)=w_k/Z$. Divisibility by any $d$ has probability $d^{-2}$.
For distinct primes every joint divisibility probability is the product, by
summing over multiples of the product. Inclusion-exclusion gives the same
factorization with complements. More generally, if $f(pk)=f(k)$ and $f$
is bounded then
$$
 \sum_{p\mid k}w_k f(k)=p^{-2}\sum_{j\ge1}w_j f(j).
$$
This identity handles arbitrarily high powers of primes in $d$.

For a finite prime set $F$ use the normalization
$$
 H_F(k)=\prod_{p\in F}(1-p^2{\bf1}_{p\mid k}),\qquad
 P_F=\prod_{p\in F}(p^2-1).
$$
Thus $H_F(1)=1$ and $H_F=(\prod_{p\in F}p^2)g_F$ for the proposed test.
If $p\in F$ does not divide $d$, the product of the other factors times
${\bf1}_{d\mid k}$ is invariant under $k\mapsto pk$. The last identity
gives $\mathbb E H_F(K){\bf1}_{d\mid K}=0$. Taking $d=1$
gives zero mean for nonempty $F$. A prime in the symmetric difference
proves orthogonality of distinct products. Since the single factor has second
moment $p^2-1$, independence gives
$\mathbb E[H_F H_G]={\bf1}_{F=G}P_F$, including the empty product.

## The finite optimized test

Call a nonempty prime set missing if no trial denominator contains every
prime in the set. For any nonempty finite collection $\mathcal T$ of
distinct missing sets, define
$$
 M=\sum_{F\in\mathcal T}P_F^{-1},\qquad
 H=M^{-1}\sum_{F\in\mathcal T}H_F/P_F,\qquad Q=Z/M,\qquad D=Q-1.
$$
Among linear combinations of these products taking value one at one,
this choice uniquely minimizes the second moment. For $\sum_F a_F=1$,
$\sum_F P_F|a_F|^2=1/M+\sum_F P_F|a_F-1/(MP_F)|^2$.
We have $\sum w_k H(k)J(k)=0$ and $\sum w_k H(k)^2=Q$.
Removing $k=1$ gives the cross term $-A$ and squared mass $D>0$.
Indeed a zero tail would contradict the zero mean and $H(1)=1$.
Consequently
$$
 T:=\sum_{k\ge2}w_k|J(k)|^2
 =\frac{|A|^2}{D}+\sum_{k\ge2}w_k\left|J(k)+\frac{A}{D}H(k)\right|^2.
$$
Put $u=1+h,\ v=2D$. The scalar equality
$$
 \frac{|1-A|^2}{u}+\frac{|A|^2}{v}
 =\frac{1}{u+v}+\frac{|(u+v)A-v|^2}{uv(u+v)}
$$
has minimum at $A=v/(u+v)$. For $B\ge2$ bounding the reduced
numerators use $h=1/B$. With $\delta=M/Z$ this proves
$$
 \boxed{E\ \ge\ \frac{1}{B(2Z/M-1)+1}
             =\frac{\delta}{B(2-\delta)+\delta}.}
$$
If $\omega(d_i)\le r$, every set of $r+1$ primes is missing.
A singleton collection gives exactly the proposed floor with $M=1/P_F$.
Any further distinct missing set strictly increases the floor. No restriction
on coefficient sizes, common factors between denominators or repetitions
is involved. Continuity passes a uniform bound to the closed span of a fixed
dictionary by finite linear combination approximation.

## A rational improvement from fifteen tests

Suppose each of $2,3$, **when itself a denominator**, divides only
denominators with at most one distinct prime factor. This includes all
prime powers and all pairwise coprime families of distinct denominators.
It permits arbitrarily complicated overlapping composites coprime to six.

If $p=2$ or $3$ is absent as a denominator, use
$H(k)={\bf1}_{k=1}-p^2{\bf1}_{k=p}$. It annihilates the constant and every
allowed indicator, even if $p$ divides other denominators. Here
$Q=1+p^2$, giving $E\ge1/((2p^2+1)B+1)$.

Otherwise use the following fifteen missing sets.
$$
 \begin{aligned}
 &\{2,3\},\{2,5\},\{2,7\},\{3,5\},\{2,11\},\\
 &\{3,7\},\{2,13\},\{2,3,5\},\{2,17\},\{3,11\},\\
 &\{2,19\},\{2,3,7\},\{3,13\},\{2,23\},\{3,17\}.
 \end{aligned}
$$
Every set contains $2$ or $3$ and at least one other prime. Summing
their reciprocal costs gives $M=24427/295680$.
For $k\ge4$, $1/k^2\le 2/(2k-1)-2/(2k+1)$, so
$$
 1\le Z\le1+\tfrac14+\tfrac19+\tfrac27
 =\tfrac{415}{252}<\tfrac{33}{20}.
$$
Hence $2Z/M-1\le39$. In both cases
$$
 \boxed{E\ge1/(39B+1)>57/(2393B+57)}.
$$
The last comparison follows from $2393-39\cdot57=170>0$.
Unit numerators give $E\ge1/79$ by using $B=2$.

## All missing interactions and sharpness of the jump bound (paper)

For a set $\mathcal D$ of allowed denominators, put
$\Delta=\{\varnothing\}\cup\{F:F\subseteq\operatorname{supp}(d)
\text{ for some }d\in\mathcal D\}$, where the support lists distinct prime
divisors. Then
$$
 \delta_{\mathcal D}=\mathbb P(\operatorname{supp} K\notin\Delta)
 =\frac1Z\sum_{F\notin\Delta}P_F^{-1}.
$$
Indeed the weight of exactly $F$ is
$\prod_{p\in F}\sum_{a\ge1}p^{-2a}=P_F^{-1}$, including the weight 1
of the empty set. Unique factorization and monotone convergence give
$\sum_F P_F^{-1}=Z$. If no set is missing the resulting bound is zero.
Otherwise exhaust the missing family by finite collections.
The finite inequality is continuous and increasing in their mass, since
$1-\delta_{\mathcal D}\ge 1/Z>0$. Thus
$$
 T\ge\frac{\delta_{\mathcal D}}{1-\delta_{\mathcal D}}|A|^2,\qquad
 E\ge\frac{\delta_{\mathcal D}}{B(2-\delta_{\mathcal D})+\delta_{\mathcal D}}.
$$
In particular the optimal mass from these tests under $\omega(d)\le r$ is
$$
 \delta_r=\mathbb P(\omega(K)>r)=
 1-\frac1Z\sum_{j=0}^{r}\sum_{p_1<\cdots<p_j}
   \prod_{\ell=1}^j\frac1{p_\ell^2-1}.
$$
It is positive for each finite $r$, and decreases to zero.

This is sharp for the arithmetic quadratic problem with fixed $A$ and
free grouped coefficients whenever every nonempty support in $\Delta$
is present as a squarefree denominator. In fact let $\mathcal L$ be a
finite subcollection of $\Delta$ containing the empty set. Put
$$
 L=\sum_{F\in\mathcal L}1/P_F,\qquad
 J_{\mathcal L}(k)=\frac{A}{L}\sum_{F\in\mathcal L}H_F(k)/P_F.
$$
Expanding products yields constant coefficient $A$, since every
product takes value one at 1. The other terms are multiples of indicators
of the squarefree denominators supported in $\Delta$. Orthogonality gives
$\sum_{k\ge1}|J_{\mathcal L}(k)|^2/k^2=Z|A|^2/L$.
Exhaust $\Delta$ and subtract $|A|^2$ to obtain equality in the
infimum. If infinitely many primes are available, the slope adjustment below
also enforces the actual $A$ with arbitrarily small change to this
arithmetic norm. Neither argument forces the two physical remainders to vanish.

### Explicit rational constants

For a finite set of primes $P$, let
$$
 D_P(t)=\prod_{p\in P}\frac{p^2-1+t}{p^2}.
$$
The sum of coefficients above degree $r$ is
$\mathbb P(|\operatorname{supp}K\cap P|>r)\le\delta_r$.
Equivalently, these are all missing interactions with more than $r$
primes in $P$, **including arbitrary primes outside** $P$.
Keeping only interactions contained in $P$ would give the smaller mass
$\sum_{F\subseteq P,\ |F|>r}1/(ZP_F)$.

| Prime set | $r$ | Certified mass on paper | Lower bound on $E$ |
|---|---:|---:|---:|
| $2,3,5,7$ | 1 | $57/1225$ | $57/(2393B+57)$ |
| $2,3,5,7,11$ | 1 | $7297/148225$ | $7297/(289153B+7297)$ |
| $2,3,5,7,11$ | 2 | $337/148225$ | $337/(296113B+337)$ |
| $2,3,5,7,11$ | 3 | $17/444675$ | $17/(889333B+17)$ |

For example multiplying the four-prime polynomial by $(120+t)/121$
adds $[t^r]D_{\{2,3,5,7\}}(t)/121$ to its tail above degree $r$.
The rows for $r=1$ apply to arbitrary prime powers. They also apply
to pairwise coprime distinct denominators of any complexity by a different
calculation. Put $s=\sum_{d\in\mathcal D}(d^2-1)^{-1}$ for the finite
denominators in use and $q_d=d^{-2}$. Independence gives
$$
 \frac{T+|A|^2}{Z}=
 |A-\sum q_d C_d|^2+\sum q_d(1-q_d)|C_d|^2
 \ge |A|^2/(1+s)
$$
by weighted Cauchy applied to $A=(A-\sum q_d C_d)+\sum q_d C_d$.
Choosing one prime divisor per denominator gives distinct primes, whence
$1+s\le 1+\sum_p1/(p^2-1)=Z(1-\delta_1)$.

## What saturation requires (paper)

Let $V_{\mathcal A}$ denote the closed complex span of the Nyman generators
with parameters in a rational dictionary $\mathcal A$. For its restricted
projection capacity, Pythagoras and $\|\mathbf1\|=1$ give
$$
 1-\|P_{V_{\mathcal A}}\mathbf1\|^2
   =\inf_{\text{finite trials in }\mathcal A}E.
$$
Every uniform floor therefore subtracts that amount from the upper
bound one on this restricted capacity. This excludes any route to
saturation that requires vanishing full error within these dictionaries.
The unrestricted infimum can be smaller. No positive lower bound on
the unrestricted legal tail capacity deficit follows from this comparison.

* For changing dictionaries and numerator budgets $B_n\ge2$, the
  displayed interaction floor tends to zero exactly when
  $\delta_{\mathcal D_n}/B_n\to0$. This follows from
  $\delta/(2B)\le\delta/[B(2-\delta)+\delta]\le\delta/B$.
  For bounded budgets this requires every fixed finite set of primes to
  be contained simultaneously in some available denominator eventually.
  The converse for vanishing interaction mass follows by dominated convergence
  over the countable support law. Unbounded complexity by itself is insufficient.
* With fixed $r$, achieving $E\le\varepsilon<1$ requires
  $B\ge\delta_r(\varepsilon^{-1}-1)/(2-\delta_r)$. In particular
  $\liminf B_n E_n\ge \delta_r/(2-\delta_r)$ if $E_n\to0$.
  Arbitrarily large numerator budgets can make the floor vanish.
* The integer jumps give a stronger necessity. For any $m>1$, ordinary
  finite Möbius inversion of $J$ gives
  $$
    C_m+\mu(m)=\mu(m)(1-A)-\sum_{k\mid m,\ k\ge2}\mu(m/k)J(k).
  $$
  In fact $\sum_{k\mid m}\mu(m/k)J(k)=-C_m$, since the constant
  term cancels. Weighted Cauchy on the first cell and the indicated
  integer pairs now gives
  $$
    |C_m+\mu(m)|^2\le
    \left((B+1)\mu(m)^2+2B\sum_{k\mid m,\ k\ge2} k^2\mu(m/k)^2\right) E.
  $$
  For squarefree $m$ missing as an actual denominator, this gives
  $E\ge[1+B(2\prod_{p\mid m}(1+p^2)-1)]^{-1}$. In particular
  when $B_n E_n\to0$ we must have $A_n\to1$ and
  $C_{m,n}\to-\mu(m)$ for every fixed $m>1$. Every fixed squarefree
  denominator must occur eventually, even if its prime factors already
  occur together inside larger denominators. The condition $A=0$ alone
  costs at least $1/(B+1)$.

### Exact limit of the integer-jump test

For fixed bounded numerator budgets, the infima of the **displayed
integer-cell lower expression** over changing dictionaries tend to zero
if and only if every fixed squarefree $m>1$ is eventually available.
For sufficiency take all nonempty subsets of a fixed finite prime set
$P$ and one available parameter for each squarefree product $m$.
Set $C_m=-\mu(m)$. With slope temporarily fixed at one this yields
$J(k)={\bf1}_{\gcd(k,\prod P)=1}$, by inclusion-exclusion. Its tail norm
tends to zero as $P$ exhausts the primes by domination by $k^{-2}$.
To enforce the actual slope, write $e=1-\sum c_i a_i$ and take $L$
fresh primes $p\notin P$ with one available $a_p=b_p/p$ at each.
Give them coefficients $e/(L a_p)$. This makes the slope exactly one.
The squared change in the full arithmetic norm is at most
$$
 Z\,\frac{|e|^2}{L^2}\left(L+\left(\sum_p1/p\right)^2\right)
 \le Z(1+Z)|e|^2/L
$$
by the joint divisibility formula and $b_p\ge1$. The diagonal costs
at most $L$ inside the parentheses, and each ordered cross term costs
at most $1/(pq)$ there. The second inequality uses
$(\sum 1/p)^2\le L\sum 1/p^2\le LZ$. The sums here use just
the $L$ fresh primes. For fixed $P$, $|e|\le2^{|P|}$, so choose $L$
first and then wait until all finitely many required denominators are
available. The triangle inequality finishes this claim. No prime number
theorem or cancellation estimate for the Möbius function is needed.

### Noninteger jumps require the reciprocal parameters themselves

Group coefficients by their exact reduced fraction and call the result
$c_{s,d}$ for $s/d$. Extend by zero for absent or invalid pairs.
For an integer $b\ge2$, put $U_{b,d}=\sum_{b\mid s}c_{s,d}$, a finite
sum since $s<d$. It vanishes when $(b,d)>1$. For $(b,q)=1,\ q>b$
let $Y(q/b)$ be the right-minus-left jump of $R$ there. Then
$$
 Y(q/b)=\sum_{d\mid q} U_{b,d}.
$$
Indeed $d b\mid s q$ is equivalent to $d\mid q,\ b\mid s$
under both reductions. Define $Y(q/b)=0$ for $q\le b$ in this
identity, where its right side also vanishes.
Every other possible jump is at least $1/(bB)$ away, since its reduced
location has denominator at most $B$. For $q>b$ the left edge is above or at one.
The same two-cell calculation using width $1/(bB)$ gives
$$
 |Y(q/b)|^2\le (2Bq^2/b)E.
$$
Thus, for $(b,d)=1$, $U_{b,d}=\sum_{q\mid d}\mu(d/q)Y(q/b)$.
Möbius inversion over multiples now gives
$$
 c_{s,d}=\sum_{j\le(d-1)/s}\mu(j) U_{js,d},\qquad U_{1,d}=C_d.
$$
All sums for a fixed $d>1$ have fixed finite length. If $B_n E_n\to0$,
then $c_{s,d}\to0$ for every fixed $s>1$ and
$c_{1,d}\to-\mu(d)$. In particular every fixed squarefree reciprocal
$1/d$, $d>1$, must itself occur eventually. For example a dictionary
providing $2/3$ in place of $1/3$ may evade the integer test but
cannot evade this one when $B$ stays bounded.

Conversely, if every fixed squarefree reciprocal is eventually available,
the construction using squarefree products and fresh primes may use
reciprocals exclusively. All noninteger jumps then vanish identically.
This explains the exact reach of tests that only require small integer
jump energy and vanishing fixed noninteger jumps. It does not show that
these coefficients approximate one in the physical norm. In particular,
neither unrestricted capacity saturation nor RH follows.

## Lean scope

All declarations below are in `RiemannResearch.RH.Burnol.ContinuousNyman`.

* [NymanIntegerCellEnergy](RH/NymanIntegerCellEnergy.lean) proves
  `integer_cell_energy`, the summability and physical inequality. The
  exact decomposition displaying both previously discarded nonnegative terms above
  is now proved in `integer_cell_decomposition`.
* [NymanPrimeInteractions](RH/NymanPrimeInteractions.lean) proves
  `multiples_hasSum`, `primeContrast_orthogonal`, `primeContrast_dvd`,
  `primeContrast_mean`, `primeContrast_sq`, `primeContrast_cross` and
  `combinedContrast_sq`. The real number `jumpZeta` is defined by the
  convergent reciprocal-square series, with the zero index contributing zero.
* [NymanCompositeFloor](RH/NymanCompositeFloor.lean) proves
  `jump_tail_lower`, `jump_minimum_identity`, `contrast_error_floor`,
  `multi_contrast_floor`, `missing_interaction_floor`,
  `composite_numerator_floor` and `closed_composite_floor`.
  The finite optimized combination is used directly. Its uniqueness
  proof, exhaustion over all primes, the finite-prime probability table,
  sharpness of the arithmetic relaxation and the saturation analysis are
  paper results.
* [NymanSmallPrimeFloor](RH/NymanSmallPrimeFloor.lean) proves
  `jumpZeta_bounds`, `absent_prime_floor`, `small_prime_floor` and
  `coprime_all_integer_floor`, including the rational constant 39.
