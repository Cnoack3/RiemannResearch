# The rough Liouville sum at 9/35 and the remaining Farey cells

**Status.** This is a conditional research reduction in the shift-two FMZ program.
The arithmetic identity, Fourier recovery, and transfers are formalized in
[TwinRoughLiouville](TwinRoughLiouville.lean) and [TwinRoughArc](TwinRoughArc.lean).
The estimates below are paper arguments. The signed estimate (A) is open.
RH and Dirichlet GRH are assumed in the analytic argument. No further ERH input is needed.

## Result and target

Use $e(t)=\exp(2\pi i t)$, $x$ an integer, $L=\log x$, $b=9/35$, $y=x^b$,
$C=2\prod_{p>2}(1-(p-1)^{-2})$, $H=Cx/L^2$. Put
$$
 f(n)=(-1)^{\Omega(n)}1_{P^-(n)\ge y},\quad f(1)=1,\qquad
 \mathcal L(x)=H^{-1}\sum_{p\le x}f(p+2).
$$
Primes are denoted by $p$. The Lean test uses $x^9\le r^{35}$ for every prime factor $r$.
Write $P(\alpha)=\sum_{p\le x}e(p\alpha)$ and
$F(\alpha)=\sum_{1\le n\le x+2}f(n)e(n\alpha)$.
The sign of the translation is positive in $P\overline F e(2\alpha)$.

Let $R=\lfloor\sqrt{x}L^{50}\rfloor$, $Q=\lfloor\sqrt x\rfloor$.
Partition the circle into Farey cells of order $R$ at the mediants with
the two neighboring fractions. For a reduced $a/q$, write $q_-,q_+$ for
the denominators of its neighbors, using periodic continuation, and put
$$
 w_q(a)=\frac1{q(q+q_-)}+\frac1{q(q+q_+)}.
$$
These are actual cell lengths. Define
$$
 D(x)=H^{-1}\Re\sum_{Q<q\le R}\sum_{a\bmod q}^{*}
   w_q(a)e(2a/q)P(a/q)\overline{F(a/q)}.
$$
The star means reduced residues. Then
$$
 \mathcal L(x)=M+D(x)+o(1),\qquad
 M=-1+\log(26/9)-\int_2^{26/9}\frac{\log(v-1)}v\,dv
 =-0.0612642124415\ldots .
$$
Thus the remaining estimate for the requested strict threshold is precisely
$$
 \liminf_{x\to\infty}D(x)<0.155-M=0.2162642124415\ldots .\tag{A}
$$
A cofinal upper bound $D(x)\le0.2162$ suffices. Below we also remove low
conductors from each factor and their quotient in this discrete expression.
All these reductions keep the sign.

## GRH estimates used in the dissection

For $q\le R$, $\chi$ nonprincipal modulo $q$, $2\le N\le x+2$ and
$|\beta|\le1/R$, the two sums with coefficients $a_n=1_{\mathbb P}(n)$
or $a_n=f(n)$ satisfy
$$
 \left|\sum_{n\le N} a_n\chi(n)e(\beta n)\right|
 \ll \sqrt N(1+N|\beta|)^{1/2} L^{10}. \tag{1}
$$
The uncharactered prime sum has the same error after subtracting
$V_N(\beta)=\sum_{2\le n\le N}e(\beta n)/\log n$.
Here and below a nonintegral upper endpoint can be floored.

Here are details justifying uniformity for the moving test.
On $\sigma\ge1/2+1/L$ the analytic logarithm of the nonprincipal
$L(s,\chi)$ is $O(L^2)$ for $|t|\le x^8$. Indeed on the disk centered at
$2+it$ of radius $3/2-1/(4L)$, GRH gives a holomorphic logarithm fixed
by the Euler product at the center. Periodicity and partial summation
give $|L(s,\chi)|\ll q(1+|s|)$ there. Borel–Carathéodory on the disk
with radius $3/2-1/(2L)$ gives the bound, and Cauchy gives
$L'/L\ll L^3$ on the stated strip. The principal zeta version uses
$(s-1)\zeta(s)/(s+1)$ and restores the simple pole in $-\zeta'/\zeta$.

For $j=1,2,3$ use $S_j(s)=\sum_{p\ge y}\chi(p)^j p^{-js}$ initially
to the right of 1. For $j\ge2$ absolute convergence gives $O(L)$.
For $S_1$ subtract prime powers of exponent at least two and the primes
below $y$ from $\log L(s,\chi)$. The former cost $O(L)$. To bound the
finite prime sum, apply truncated Perron to the full prime Dirichlet
series at $s+z$, with cutoff $\lceil y\rceil-1/2$, height $x^6$, initially
$\Re z=1$. The half-integer cutoff and $y<x$ give a negligible truncation
error by the usual factor $\min(1,(x^6|\log((\lceil y\rceil-1/2)/n)|)^{-1})$.
Shift to $\Re z=1/L$ without passing 0. The horizontal integrals are
$O(y L^2/x^6)$ and the vertical integral is $O(L^3)$ uniformly for
$|t|\le x^4$. Therefore $S_1\ll L^3$ there. The polynomial
$$
 1-S_1+(S_1^2+S_2)/2-(S_1^3+3S_1 S_2+2S_3)/6
$$
has the desired coefficients through $x+2$ since $y^4>x+2$ eventually.
The repeated factors are included with unit multiplicity in the count.
The polynomial on the shifted line is $O(L^9)$.

Use a smooth cutoff equal to one up to the integer $N$ and zero from $N+1$
onward, with fixed derivative bounds. Multiply by $e(\beta u)$ and take
its Mellin transform. On $\sigma=1/2+1/L$ the integral of its absolute
value up to $|t|=x^4$ is
$O(N^\sigma(\sqrt{1+|\beta|N}+L))$.
Indeed below $20(1+|\beta|N)$ use Mellin Plancherel and Cauchy–Schwarz.
Above this range integrate once in $\log u$ using the phase derivative
$t+2\pi\beta u$ to get $O(N^\sigma/|t|)$.
Two integrations by parts on the amplitude including the twist give
$O(N^\sigma (1+N)^2/|t|^2)$ uniformly out to $\sigma=2$ for the
horizontal segments and the initial tails. Inversion on 2 and the shift
to $1/2+1/L$ now prove (1) for $f$. For primes use $-L'/L$, remove
prime powers at cost $O(\sqrt N L^2)$ and sum by parts to drop $\log p$.
For $\zeta$ the pole supplies the continuous main term, whose replacement
by the discrete phase sum costs $O(1+N|\beta|)$ before partial summation,
within the error in (1).

## The cells with q at most Q

Write $\alpha=a/q+\beta$. Each half-width is at most $1/(qR)$,
and differs from that radius by at most $1/R^2$.
The unit-class contribution to each polynomial expands in multiplicative
characters of $a$. The principal terms are
$$
 P_0=\mu(q)V_x(\beta)/\varphi(q),\quad
 F_0=\mu(q)\sum_{(n,q)=1,\ n\le x+2} f(n)e(n\beta)/\varphi(q).
$$
For $P$ this replaces the unit prime sum using (1), with an extra
$O(\log q)$ for primes dividing $q$. Character orthogonality, (1), and
the bound $\sqrt q$ on a Gauss sum at a unit frequency imply
$$
 \sum_a^* |E(a/q+\beta)|^2\ll qx(1+x|\beta|)L^{20}
$$
for each error. This averaging over numerators precedes integration.

If $q\ge y$ there can be one prime $r\ge y$ dividing $q$, occurring only
once, since $R<y^2$ eventually. When present, write $q=rd$.
The missing nonunit terms for $F$ are exactly
$-\sum_{m\le(x+2)/r} f(m)e(am/d+r\beta m)$, since $d<y$.
Use the same expansion modulo $d$, lifting each unit $r-1$ times.
The error obeys the same square bound and the additional principal
term has absolute value $\ll x/(r\varphi(d))\ll x/\varphi(q)$.
Thus it suffices to keep it in the principal part. For $q<y$
the displayed $F_0$ already uses the entire $F(\beta)$.

Integrating the squared errors over the enclosing intervals and summing gives
$$
 \ll L^{20}(xQ/R+x^2\log(2Q)/R^2)\ll x L^{-30}.
$$
By Parseval the two original polynomials have squared norm $O(x)$,
so the integrated products involving errors are $o(H)$.
Replace the principal intervals by symmetric radii $1/(qR)$ at total
cost $O(x^2 R^{-2}\sum_{q\le Q}1/\varphi(q))=o(H)$.
Each principal part is independent of $a$. Thus the sum of the translation
phases is the Ramanujan sum $c_q(2)$ of modulus at most 2.
Each principal part on its symmetric interval has squared norm
$O(x/\varphi(q)^2)$ by Parseval. For the lifted term change variables
to $r\beta$ to get $O(x/(r^2\varphi(d)^2))$.
Consequently $q\ge y$ contributes $o(H)$ by summing $O(x/\varphi(q)^2)$.

For $q<y$ extend $\beta$ to the whole circle. By partial summation
$|V_x(\beta)|\ll1/\|\beta\|$, so the omitted product integral for
one denominator, including its coefficient, is
$O(\sqrt{xqR}/\varphi(q)^2)$ by Cauchy–Schwarz. The sum is $o(H)$.
The absolutely convergent series $\sum_q\mu(q)^2 c_q(2)/\varphi(q)^2=C$
has tail $O(y^{-1+o(1)})$ by the totient bound.
The major integral is therefore
$$
 C\sum_{2\le n\le x}\frac{f(n+2)}{\log n}+o(H)=MH+o(H).
$$
For the last equality discard $n\le x/L^4$, replace the weight by
$(1+o(1))/L$ on the rest, and use the prime number theorem. In units
of $x/L$ the prime, semiprime and triple counts tend respectively to
$1$, $\int_b^{1/2}du/(u(1-u))$ and
$\int_b^{1/3}du/u\int_u^{(1-u)/2}dv/[v(1-u-v)]$.
This follows by counting the largest prime last, with exponent variables
for the smaller primes. Repeated factors cost $O(x/y)$. The boundary
where two exponents coincide can be covered by strips of arbitrarily
small fixed width, with the same upper integral bound.
The sign pattern is $-,+,-$ and $v=1/u-1$ in the last outer integral
gives the stated dilogarithm constant.


## The cells with q greater than Q

For either $g=e(2\cdot)P$ or $g=F$, let $g^*$ be its value at the
center fraction on each of these cells. In this paragraph all norms on
the left are on their union. Cauchy–Schwarz on each disjoint cell and
Parseval on the circle give
$$
 \|g-g^*\|_2\le \frac{2}{QR}\|g'\|_{L^2(\mathbb T)}
 \le \frac{4\pi(x+2)}{QR}\|g\|_{L^2(\mathbb T)}.
$$
Thus replacing the integral on the union by the weighted samples costs
$O(x^2/(QR))=o(H)$. This proves the formula for $D$. In particular
the two sampled squared norms with weights $1/(qR)\le w_q(a)\le2/(qR)$
are $O(x)$. The same argument using the prime and rough counts gives
$O(x/L)$, which still falls a logarithm short of the desired bound for
the product by Cauchy–Schwarz.

For (A) it even suffices to retain
$
 \frac{R}{L\log L}<q\le R .
$
Indeed on $U<q\le2U$ the reduced fractions have spacing at least
$1/(4U^2)$. Place disjoint centered intervals of this length around them.
The value of $|g|^2$ at the center is at most its interval average plus
the integral of $2|g g'|$ there. Thus summing the sampled squares gives
$O((U^2+x)\|g\|_2^2)$ with the circle norm. For $U\ge Q$ the weighted
product on this block is $O((U/R)x/L)$ by Cauchy–Schwarz. The geometric
sum up to the stated cutoff is $O(x/(L^2\log L))=o(H)$.
In particular this refinement needs no distribution assumption beyond
the norm bounds, and one can apply it before the projections below.

## A restriction on all three conductors

There is a further reduction of (A). For each $Q<q\le R$, first restrict
both input sums at $a/q$ to terms coprime to $q$. View the resulting
functions as functions on $G_q=(\mathbb Z/q\mathbb Z)^\times$.
Let $P_q^\#,F_q^\#$ be their projections onto characters of conductor
greater than $q/L^{128}$. Use the normalized character coefficient
$\widehat U(\chi)=\varphi(q)^{-1}\sum_a^*U(a)\overline{\chi(a)}$.
Define $K_q(a)=w_q(a)e(2a/q)$ and let $K_q^\#$ denote its projection
using the same threshold. Then
$$
 D(x)=H^{-1}\Re
 \sum_{\substack{Q<q\le R\\q/\operatorname{rad}(q)\le L^{48}}}
 \sum_a^* K_q^\#(a)P_q^\#(a)\overline{F_q^\#(a)}+o(1). \tag{2}
$$
In the expanded product the kernel enforces the third condition on the
conductor of $\chi\overline\psi$, where $\chi,\psi$ come from the two
inputs. In particular the character diagonal disappears.

To see this, use the squared norm summed in $a,q$ with weights $1/(qR)$.
Removing prime nonunits costs $O(L^2)$ in squared norm. The nonunit
decomposition for $F$ above, at $\beta=0$, gives a contribution
$O(xL^{20}/y)$ from its nonprincipal errors. Indeed the lifted error
has square sum $O(q(x/r)L^{20})$ at that modulus. Its principal part and
both unit principal parts together cost
$O(x^2L^2/(QR))$ in squared norm, using $q/\varphi(q)\ll L$.
All these estimates are $o(x/L^4)$.

Each individual nonprincipal coefficient of the unit sums is
$O(\sqrt{qx}L^{10}/\varphi(q))$ by (1) and the Gauss sum formula.
There are at most $\tau(q)q/L^{128}$ characters of the excluded
conductors. Their total squared norm is
$$
 \ll \frac{x}{R L^{108}}\sum_{q\le R}\tau(q)^2\ll x L^{-105},
$$
using $q/\varphi(q)\le\tau(q)$.
All the deletions cost $o(H)$ in the product by Cauchy–Schwarz with
the original kernel. Furthermore the unweighted squared norm at each
$q$ of either projected input is $O(qxL^{20})$ by the same bound.
If $q/\operatorname{rad}(q)>L^{48}$, the largest $b_0$ with $b_0^2\mid q$
exceeds $L^{24}$, by checking prime powers. There are $O(R/L^{24})$
such moduli. Their total product contribution is $O(xL^{-4})$.

It remains to project the kernel. For $e_0\mid q$, let $A_{e_0}$ denote
averaging over the units in a fixed unit class modulo $e_0$. The
projection onto conductor exactly $d\mid q$ is
$\sum_{e_0\mid d}\mu(d/e_0)A_{e_0}$, by character orthogonality and
Möbius inversion. The function $w_q$ as a function of $a^{-1}$ has
an extension to the additive residues of supremum and cyclic total
variation $O(1/(qR))$. Indeed $q_-,q_+$ are the representatives of
$\pm a^{-1}$ in $(R-q,R]$, so each term has one jump and is monotone
between jumps. Summation by parts gives an additive expansion
$w_q(a)=\sum_{j\bmod q}c_j e(ja^{-1}/q)$ with
$\sum|c_j|\ll L/(qR)$.

For $e_0\mid d$ and $d\le q/L^{128}$, write $q=hk$ where $h$ contains
the full powers of the primes dividing $e_0$. Then
$h\le e_0 q/\operatorname{rad}(q)\le q/L^{80}$, so $k\ge L^{80}$.
The constraint in $A_{e_0}$ is entirely on the $h$ component.
For each additive mode the average on the $k$ component is the normalized
Kloosterman sum with arguments $2h^{-1},jh^{-1}$ modulo $k$.
The Weil bound gives
$\tau(k)\sqrt{2k}/\varphi(k)\le\sqrt2\,\tau(q)^2 L^{-40}$.
The other component has modulus at most one. Summing over the pairs
$e_0\mid d\mid q$ therefore gives
$$
 \|K_q-K_q^\#\|_\infty\ll \frac{\tau(q)^4}{qR L^{39}}.
$$
Multiply by the per-modulus product bound $O(qxL^{20})$ and sum.
Since $\tau(q)^4\le\tau_{16}(q)$ on prime powers and hence everywhere,
$\sum_{q\le R}\tau(q)^4\ll R L^{15}$. The resulting error is
$O(xL^{-4})=o(H)$, proving (2).

## Why a uniform multiplicative comparison loses the sign

Let $w=L^B$ for fixed sufficiently large $B$ and let
$\Lambda_w(n)=\prod_{\ell\le w,\ \ell\ \mathrm{prime}}(1-1/\ell)^{-1}
1_{P^-(n)>w}$. For any completely multiplicative test $g$ put
$$
 \Delta_g=\frac{L}{Cx}\sum_{1\le n\le x}
 (1_{\mathbb P}(n)\log n-\Lambda_w(n))g(n+2).
$$
For $g=f$ this is $D(x)+o(1)$ by the elementary comparison below.
Hughes's preprint, Theorems 3 and 7, with majorant $|f|$, divisor
parameter one and $\delta=0$, gives an unnormalized error
$O_\eta(xL^{-1+\eta})$ since $\sum_{\ell\le x}|f(\ell)|/\ell=O(1)$
over primes. This allows $O_\eta(L^\eta)$ after normalization.
Here the roughness cutoff has logarithm $bL$, far beyond the range
of Corollary 10 of that preprint.

In the spirit of Hughes's Proposition 4, even a uniform one-sided bound with constant strictly below one
is false over real completely multiplicative tests satisfying $|g|=|f|$.
For each $x$, assign zero to the small primes below $y$, independent
fair signs to primes in $[y,(x+2)/y]$, and for each larger prime $r$
choose the sign of
$1_{\mathbb P}(r-2)\log(r-2)-\Lambda_w(r-2)$ (either sign at zero).
Extend completely multiplicatively. Among the rough numbers through
$x+2$ those larger primes can occur only alone. On the remaining
composite terms the expectation vanishes except on squares, which
contribute $O(\sqrt{x}L)$ before normalization. On the larger primes
the unnormalized expected contribution is at least
$$
 \sum_{(x+2)/y<r\le x+2,\ r\ \mathrm{prime}}\Lambda_w(r-2)
 - O\left(\log w\, x/L^2\right)=(C+o(1))x/L.
$$
Indeed the loss is bounded by Mertens' product and the upper sieve for
twin primes. Thus $\sup_{|g|=|f|}\Delta_g\ge1-o(1)$ in this class.
This construction allows $g$ to depend on $x$ and does not apply to
the prescribed Liouville signs.

For the comparisons just used, sieve $m-2$ for each of the three
ordered prime-product counts of $m$ above. All factors of $m$ are
larger than $w$ for large $x$. For odd squarefree $d$ composed of primes
through $w$ with $d\le w^k$ for fixed $k$, the class $m\equiv2\bmod d$
has density $1/\varphi(d)$ with error $O_{A,k,B}(x/L^A)$ for any $A$
by Siegel–Walfisz on the largest prime. The reciprocal sums over the other
factors are bounded, and their largest-prime upper endpoints are at
least $y$ on nonempty intervals. The fundamental lemma of the linear
sieve, taking $k\to\infty$ after the $x$ limit, gives the multiplier
$\prod_{2<\ell\le w}(1-(\ell-1)^{-2})\cdot2\to C$ after including the
normalization in $\Lambda_w$. The removed initial prime segment is
negligible. This proves both the prime-only estimate and the signed
comparison with $M$. In the actual prime sum one may replace $\log p$
by $L$ after discarding $p\le x/L^4$ because the row count is
$O(x/L^2)$ by the dimension-two upper sieve applied to $n(n+2)$.

## Fixed sign changes on a sparse set of primes

There is a more specific obstruction than allowing arbitrary signs at
each cutoff. Let $S,N,T$ be the rough, twin and three-factor row counts defined below.
Let $E$ be **any fixed set of primes** with counting
function $E(t)\ll t/\log^2 t$ for $t\ge3$. Define a fixed completely
multiplicative sign $g_E$ by $g_E(r)=+1$ on primes in $E$ and $-1$ on
the others. Write $f_E=g_E1_{P^-\ge y}$. Define $N_E$ to count exactly
those rough twin starts whose partner is in $E$. Then
$
 H^{-1}\sum_{p\le x} f_E(p+2)
   =\mathcal L(x)+2N_E/H+O_E(1/L),\qquad
 \Delta_{f_E}=\Delta_f+2N_E/H+o(1). \tag{3}
$
Indeed $\sum_{r\in E,\ y\le r\le x+2}1/r\ll_E1/L$ by partial summation.
For a changed composite row write $p+2=rm$, $r\in E$, $r\ge y$,
$m\ge y$, and $U=(x+2)/r\ge y$. Both $m$ and $rm-2$ avoid primes
below $U^{1/10}<y$. Each odd sieve prime forbids exactly two residues
of $m$, uniformly in $r$, since $r$ exceeds the sifting limit.
The dimension-two upper sieve gives $O(U/\log^2 U)$ possibilities.
For example use level $U^{1/2}$, with the elementary error
$O(2^{\omega(d)})$ for each odd squarefree $d$, and Mertens' theorem.
Summing over $r$ costs $O_E(x/L^3)$. On prime partners the sign
difference is exactly $2$ when the partner lies in $E$. This proves
the first formula.

For the weighted prime term the same argument applies, replacing
$\log p$ by $L$ on $p>x/L^4$ at normalized cost $o(1)$ by the upper
sieve. In the comparison sum, the changed prime terms number
$O_E(x/L^2)$. The changed composite terms also number $O_E(x/L^2)$
by the same proof with only the condition on $m$, using the
dimension-one upper sieve. Since $\Lambda_w\ll\log w$, the second
formula follows.

In particular choose $E=\{r\text{ prime}:r-2\text{ prime}\}$, which
meets the size bound by the upper sieve. Now $N_E=N$, and (3) and the
balance give a normalized sum $(S-2T)/H+O(1/L)$ for the altered signs.
Under the stated sieve inputs its liminf is at least $0.1554096$, even
though the reciprocal mass of the sign changes on rough primes is
$O(1/L)$. The comparison term still has limit $M$. Thus a proof of the
target cannot extend uniformly even to these sparse modifications of
the Liouville signs. The example concerns the information lost by
allowing sign changes. No GRH character-sum bound for these modified
signs is asserted.

## Arithmetic transfer and formal scope

Write $S,N,T$ for the rough row count, the twin starts among those
rows, and the rows with three prime factors counted with multiplicity.
For $x>2^{35}$ we have exactly $H\mathcal L=S-2N-2T$.
The sieve application in the earlier *Twin primes at shift two*
calculation (page 7) motivates the two eventual inequalities
$$
 S/H\ge0.95362,\qquad T/H\le3.266\cdot0.1222.
$$
These are explicit hypotheses in the formalization. In particular Li's
equation (46) has a different cutoff. Applying his switching argument
to the full range here requires the product distribution estimate
for that range. The numerical inputs are
$4.011646-4\log(31/15)-2\log(27/25)-0.00034>0.95363$,
$5.81637e^{-\gamma}<3.266$, and the triple integral
$I=0.12213617312678988\ldots<0.1222$. Wolfram Language was used to
evaluate the constants. A primitive for checking $I$ is
$\log(v-1)\log v+\operatorname{Li}_2(1-v)$.

The two inequalities imply $H\mathcal L+2N\ge0.1554096H$.
Even $\mathcal L\le0.155$ on arbitrarily large integer cutoffs
gives $N\ge0.0002048H$ there. The partner of every counted twin
is at least $x^{9/35}$, which proves unboundedness under this condition.
If real cutoffs are used, crossing the roughness threshold of a prime
between consecutive integers changes at most $O(x/y)$ rows, so the
liminf is the same.

Lean proves the exact arithmetic balance, the gain and its transfer,
the signed Fourier integral and its splitting with an integrable weight,
and the conditional arc criteria. It also defines the sampled sum in
`remainder` and proves the exact real liminf identity `liminf_farey`
under `Dissection` with the order bounds, plus `unbounded_of_farey`
without any liminf boundedness assumption. The latter can use the indicator of
the cells with $q\le Q$. Its integral tends to $M<-0.06125$. If
$D\le0.2162$ cofinally, the complementary integral is at most $0.21625$
cofinally, sufficient for the direct twin transfer. For the strict
liminf transfer one may instead use the stronger major bound
$M<-0.06126$ with a small allowance in the other term, or use
$\mathcal L=M+D+o(1)$ directly. The formal strict criterion uses
$-0.06125$ and $0.2162$ as bounds on the integrals themselves.
The analytic estimates, the two sieve inputs, and the identification
of $C$ are outside the Lean proof.

**Open.** Obtain the signed upper bound (A) for the actual characters
in (2). The restrictions in (2) and the individual estimates in (1)
have not supplied it. Neither the requested liminf nor infinitely many
twins is claimed.

## Sources

- R. Li, [On Chen's theorem, Goldbach's conjecture and almost prime twins II](https://doi.org/10.59277/mrar.2026.28.78.1.2.39), *Math. Reports* 28 (2026), Lemmas 2.3–2.4 and (38), (46), (49).
- J. D. Lichtman, [A modification of the linear sieve, and the count of twin primes](https://doi.org/10.2140/ant.2025.19.1), *Algebra & Number Theory* 19 (2025), §6, in particular (6-19).
- A. Pascadi, [On the exponents of distribution of primes and smooth numbers](https://arxiv.org/abs/2505.00653), Theorem 5.4, preprint.
- O. Balkanova and D. Frolenkov, [Weil bound for Kloosterman sums, (2.2)](https://arxiv.org/pdf/1803.04201), [journal version](https://doi.org/10.1112/jlms.12174).
- S. D. Hughes, [Two-point Chowla and multiplicative functions at shifted primes](https://arxiv.org/abs/2612.15815), preprint, Theorems 3 and 7, Proposition 4 and Corollary 10. Used for comparison and the sign construction.
- T. Tao, [Some sieve theory](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/), lecture notes on the upper sieve.
- T. Tao, [The linear sieve and Chen's theorem](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/), lecture notes.
