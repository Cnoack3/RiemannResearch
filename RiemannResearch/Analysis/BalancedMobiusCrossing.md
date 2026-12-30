# Positive terms in the balanced Möbius sum at gap two

30 December 2026. This continues [the signed companion calculation](RoughCompanionMobius.md). The requested liminf of at most $0.30$ **remains open**. The [Lean file](BalancedMobiusCrossing.lean) proves the finite identities, sign restrictions and conditional transfers. The asymptotic estimates below are paper arguments under RH and Dirichlet GRH.

## 1. The sum and the bounds

Use $L=\log X$, $I=(X+2,2X+2]$, $z=(3X)^{1/6}$ and $S=2\prod_{p>2}(1-1/(p-1)^2)$ over primes. Let $\mathcal C$ be the set of $m\in I$ with two, three or four prime factors counted with multiplicity, all at least $z$. Write $C=|\mathcal C|$, $n=m-2$, and $H=SX/L$. For a list $s\subseteq\mathcal C$ set

$$
t_V(n)=\sum_{\substack{dr=n\\d>V,\ r>V}}\mu(d)
                   \sum_{\substack{\ell\mid r\\\ell>V}}\Lambda(\ell),
\qquad T_V(s)=\sum_{m\in s}t_V(m-2).
$$

Take $A=\lfloor X^{1/4}/L^{40}\rfloor$. The objective is $\liminf T_A(\mathcal C)/(SC)\le0.30$.

* Section 2 proves a sign test that includes repeated factors and proper prime powers.
* Section 3 obtains $\limsup T_A(\mathcal C)/(SC)<0.498$ using an improved upper sieve.
* Sections 4–5 reduce the sum to squarefree $n$ with at most 50 prime factors. The normalized change is below $0.0035$ in the limit. A $0.2965$ bound on that restricted sum would give the original $0.30$. A $0.30$ bound there would already give infinitely many twins.

## 2. A sign test without asymptotics

Put $c_V(u)=\sum_{d\mid u,\ d>V}\mu(d)$. Changing the order of summation gives

$$
t_V(n)=\sum_{u\ell=n,\ \ell>V} c_V(u)\Lambda(\ell).
$$

For every prime $p\mid u$ and $V\ge1$, pairing $d$ with $pd$ gives the exact equality

$$
c_V(u)=-\sum_{\substack{d\mid u,\ p\nmid d\\ d\le V<pd}}\mu(d). \tag{1}
$$

Indeed the total divisor sum is zero, so use its short part with a minus sign. A divisor divisible by $p^2$ contributes zero. All remaining divisors containing $p$ pair with the divisors avoiding $p$, since $p\mid u$. The terms with $pd\le V$ cancel.

If $t_V(n)>0$, there is a prime power $\ell>V$ with $u=n/\ell>V$ and $c_V(u)>0$. Take $p$ to be the least prime factor of $u$. Some $d$ in (1) must have $\mu(d)=-1$. Thus

$$
1<d\le V,\qquad p\le V,\qquad p\nmid d,\qquad V<pd,\qquad pd\ell\mid n.
$$

In particular $pd$ is squarefree and contains at least two distinct primes at most $V$. There is no positive term on a semiprime. The sign test gives a necessary condition for positivity. The Lean results `coeff_crossing`, `crossing_of_positive` and `signed_split` retain the nonpositive contributions outside these rows with their exact sign.

## 3. An improved upper bound for the original sum

Write $B_X$ for the number of primes $X<p\le 2X$ with $p+2$ free of prime divisors below $z$. By §§2–4 of the [preceding note](RoughCompanionMobius.md),

$$
T_A(\mathcal C)=\sum_{m\in\mathcal C}\Lambda(m-2)-SC+o(C)
\le \log(2X)B_X-SC+o(C).
$$

Use the well-factorable upper linear sieve with level $Q=X^{3/5-\varepsilon}$ for $p+2$ and fixed reduced residue $-2$ by [Pascadi, Theorem 1.3(ii), Definition 5.1 and §5.1](https://arxiv.org/pdf/2505.00653). Only the upper weights use this exponent. Apply the progression estimate at both prime endpoints with the same $Q$ and weights. In the factorization proof one retains the prime boxes below the sifting limit. One may lower $z$ to the preceding box boundary for an upper bound, and send the exponent mesh to zero after the large-$X$ limit. The extra factors from the fundamental lemma for the smallest primes fit in the fixed level slack. See [Maynard, §9](https://arxiv.org/pdf/2006.07088) for this construction. The condition on the level holds at both endpoints.

The local density is $1/(p-1)$ at odd primes with zero at 2. Write $\gamma$ for Euler's constant and $F,f$ for the standard upper and lower linear sieve functions normalized by $F(s)=2e^\gamma/s$ for $1\le s\le3$. Sending $\varepsilon$ to zero gives $s=18/5$ and

$$
\limsup \frac{L B_X}{H}
\le 6e^{-\gamma}F(18/5)
=\frac{10}{3}\left(1+\int_0^{3/5}h(t)\,dt\right)<3.54596,\qquad
h(t)=\frac{\log(1+t)}{2+t}.
$$

Write $b=\lim CL/X$. The integrals for the product counts in §5 of the preceding note give

$$
b=\log5+\int_0^3 h(t)\,dt+
  \int_0^2 h(t)\log\frac5{3+t}\,dt>2.36736 .
$$

For the last integral, the count for four factors is the integral of the three-factor function $b_3(v)=\int_0^{v-3}h(t)\,dt$ against $dv/v$ from 3 to 5. Exchange the two integrals.

Here are reproducible bounds for the numerical comparisons. Put $M_a(g)=\frac a{64}\sum_{i=0}^{63}g(a(2i+1)/128)$. On $[0,3]$, $h$ is concave and $|h''|\le3/2$. On $[0,2]$, $|(h(t)\log(5/(3+t)))''|\le2$. Both follow by differentiation, using $|h'|\le1/2$ and $0\le h\le1$ on the latter interval. Thus the upper integral is bounded by its midpoint sum. For the two lower integrals subtract $(27\cdot3/2+8\cdot2)/(24\cdot64^2)$ from the sum of the midpoint rules. Evaluate $\log x$ at each rational argument by $2\sum_{j=0}^{12}u^{2j+1}/(2j+1)$, where $u=(x-1)/(x+1)\ge0$, adding $2u^{27}/(27(1-u^2))$ for upper bounds. These rational bounds give a lower value above $2.3673655$ for $b$ and an upper value below $3.5459504$ for the sieve constant.

Consequently

$$
\limsup_{X\to\infty}\frac{T_A(\mathcal C)}{SC}
\le\frac{3.54596}{2.36736}-1<0.498.
$$

The Lean result `balanced_ceiling` also budgets $H/10000$ each for the proper powers and short-term error. This upper bound still permits the cancellation of the entire twin count.

## 4. A second sieve with explicit loss

Take $Z=X^{1/50}$ and $U=\lfloor Z^8\rfloor$. In the Lean predicate the integer threshold is $\lceil Z\rceil$. Let $\mathcal D$ contain $m\in\mathcal C$ with $n=m-2$ squarefree and all its prime factors at least $Z$. Each such $n$ has at most 50 prime factors for large $X$, since $Z^{51}>2X$. Every prime predecessor is retained.

For a general cutoff $V$ put

$$
Q_V(n)=\sum_{d\mid n,\ d\le V}\mu(d)\log(n/d)
      -\sum_{\substack{d\ell\mid n\\d,\ell\le V}}\mu(d)\Lambda(\ell),
\qquad Q_V(s)=\sum_{m\in s}Q_V(m-2).
$$

For $n>V$, Vaughan's identity is $\Lambda(n)=Q_V(n)+t_V(n)$. Thus

$$
T_A(\mathcal C)-T_U(\mathcal D)=Q_U(\mathcal D)-Q_A(\mathcal C)
  +\sum_{m\in\mathcal C\setminus\mathcal D}\Lambda(m-2). \tag{2}
$$

The last term is nonnegative and $O(\sqrt X L^2)$, and $Q_A(\mathcal C)=SC+o(C)$ by the preceding note. We bound $Q_U(\mathcal D)$ without a twin-prime input.

### 4.1. Distribution and the sieve error

It is harmless to remove the squarefree requirement temporarily. Among $Z$-rough $n$, repetitions cost $O(X/Z+\sqrt X)$ numbers, each carrying $O_\epsilon(X^\epsilon L^2)$ absolute weight by the divisor bound. The total is $o(C)$ for small fixed $\epsilon$. The contribution $\log(n/X)$ in the first term of $Q_U$ is also $o(C)$ after summation. Indeed each rough $n$ has at most 50 prime factors, so its divisor count is bounded by $2^{50}$. The rough count within $\mathcal C$ is $O(C/\log Z)$ by the following upper sieve with $e=1$.

All divisors $d,\ell$ used on these rows must be $Z$-rough. For each $Z$-rough $e\le U^2$ count $m\in\mathcal C$ with $e\mid n$ and $n$ free of primes below $Z$. The base model is $C/\varphi(e)$. Sifting by an odd squarefree modulus $k$ supported below $Z$ gives density $1/\varphi(k)$ relative to this model because $(k,e)=1$. The integers $n$ are already odd. Here and below, a restriction on primes dividing 1 is vacuous. Take level $Y/U^2$, where $Y=\sqrt X/L^{80}$, so the sieve parameter tends to $9$ and the local product is

$$
W(Z)=\prod_{2<p<Z}(1-1/(p-1))\sim S e^{-\gamma}/\log Z.
$$

Use both sides of the dimension-one linear sieve, choosing the side separately according to the sign of each coefficient. The total error in replacing the counts by $C W(Z)/\varphi(e)$ is bounded by the sum of absolute model weights times $\max(F(9)-1,1-f(9))+o(1)$, plus $o(C)$. Indeed each combined modulus $ek\le Y$ has a unique such split, and the coefficients grouped at $e$ in the two sums are bounded respectively by $L$ and $\log e$. Thus the progression remainders cost $O_\epsilon(L X/L^7)=o(C)$ by (3) of the preceding note, with the sieve approximation parameter fixed before passing to the limit. See [Wu, Lemma 2.2](https://www.impan.pl/shop/en/publication/transaction/download/product/82961) for the linear sieve inequalities and differential equations.

### 4.2. Evaluation of the signed model

Write $\rho$ for Dickman's function, equal to one on $[0,1]$ with $v\rho'(v)=-\rho(v-1)$ for $v>1$. In this paragraph a star restricts the summation variables to $Z$-rough integers. For fixed $v\in[0,8]$,

$$
M_Z(v)=\sum_{d\le Z^v}^{*}\frac{\mu(d)}{\varphi(d)}
\longrightarrow \sum_{j=0}^{\lfloor v\rfloor}\frac{(-1)^j}{j!}
 \int_{\substack{t_i\ge1\\ \sum t_i\le v}}\prod_{i=1}^j\frac{dt_i}{t_i}
=\rho(v).
$$

The empty term is one. This is the reciprocal prime sum on the scale $t_i=\log p_i/\log Z$. The errors from repeated primes and using $1/(p-1)$ in place of $1/p$ are $o(1)$. Multiplying the derivative by $v=\sum t_i$ on each boundary and using symmetry gives the displayed delay equation. The absolute sum through $U$ is at most $\prod_{Z\le p\le U}(1-1/p)^{-1}=8+o(1)$, permitting dominated convergence.

In the first model, integrating $M_Z(v)$ up to 8 and adding $(50-8)M_Z(8)$ evaluates the $\log(X/d)$ weight divided by $\log Z$. In the second model,

$$
\sum_{\ell\le U}^{*}\frac{\Lambda(\ell)}{\varphi(\ell)}
=(7+o(1))\log Z.
$$

This follows from the prime number theorem by partial summation, since proper powers here have prime base at least $Z$. We may replace $1/\varphi(d\ell)$ by $1/(\varphi(d)\varphi(\ell))$ at relative cost at most $1/Z$ on the absolute model. The only common prime possible is the base of $\ell$. Combining both terms gives the model divided by $SC$ as

$$
e^{-\gamma}\left(35\rho(8)+\int_0^8\rho(v)\,dv\right)+o(1).
$$

The corresponding sum of absolute model weights divided by $SC$ is at most $e^{-\gamma}8(50+7)+o(1)$.

### 4.3. Constants

The identity $v\rho(v)=\int_{v-1}^v\rho(t)\,dt$ for $v\ge1$ follows by differentiation. It gives positivity and, together with the delay equation, monotonicity and $\rho(k)\le1/k!$ for positive integers. The integral representation above gives the Laplace transform $s^{-1}\exp(-\int_s^\infty e^{-t}dt/t)$ for $s>0$ by integrating the series termwise. The same finite expansion applies at each fixed $v>8$, and the transformed series of absolute values is finite. Letting $s\downarrow0$ gives $\int_0^\infty\rho(v)\,dv=e^\gamma$ by the standard exponential integral expansion. Hence the tail from 8 is at most $2/8!$.

The sieve equations give $s(F(s)-f(s))/(2e^\gamma)=\rho(s-1)$ for $s\ge1$, by the same initial values and delay equation. In particular the relative error is bounded by $F(9)-f(9)\le 2e^\gamma/(9\cdot8!)$. Adding the model and sieve errors in (2) now gives

$$
\limsup\frac{|T_A(\mathcal C)-T_U(\mathcal D)|}{SC}
\le\frac{37}{8!}+\frac{912}{9\cdot8!}<0.0035. \tag{3}
$$

The estimate is for the signed sum. The sum of absolute row differences need not be small.

## 5. What is left on the smaller list

On the squarefree list $\mathcal D$, a prime predecessor has $t_U(n)=0$. For composite $n$ write

$$
M(n)=\sum_{d\mid n,\ d\le U}\mu(d),\qquad
J(n)=\sum_{\substack{q\mid n,\ q>U\\q\ {\rm prime}}}\log q.
$$

Then $t_U(n)=-M(n)J(n)$. Indeed each large prime $q\mid n$ leaves $n/q>1$. Its divisors through $U$ are exactly those of $n$ through $U$ because $q>U$. Squarefreeness ensures the only nonzero $\Lambda$ terms are primes. In particular, the relevant sum admits a description with no primality test at the two shifted positions. Enumerate the lower products of 2 through 50 distinct primes at least $Z$, requiring that their product plus two lie in $\mathcal C$.

For example, if $n=p_1p_2q$ with $Z\le p_1<p_2\le U<q$ and $p_1p_2>U$, then $M(n)=-1$ and $t_U(n)=\log q$. If $n=q_1 q_2$ with both primes above $U$, then $M(n)=1$ and $t_U(n)=-\log n$. Both types are permitted. The sign rule does not say which type is more frequent under the shifted product constraint.

By (3), $\liminf T_U(\mathcal D)/(SC)\le0.2965$ suffices for the requested $0.30$ bound. For infinitude alone the weaker hypothesis $\liminf T_U(\mathcal D)/(SC)\le0.30$ suffices. To see this, use the bounds from §6 of the preceding note. The weight $L$ times the candidate count is eventually at least $3.105H$. The corresponding five-factor count costs at most $0.0043H$, and $SC\le 2.37H$. By §4, $Q_U(\mathcal D)$ plus the omitted proper powers is eventually at most $1.0035SC$. On arbitrarily large windows with $T_U(\mathcal D)\le0.3001SC$, the weight $L$ times the twin count is therefore at least

$$
(3.105-0.0043-1.3036\cdot 2.37)H>0.011H.
$$

This is the implication in `twins_of_screened`. Conversely, if there are only finitely many twin primes, the same inequalities force

$$
\liminf\frac{T_U(\mathcal D)}{SC}\ge \frac{3.105-0.0043}{2.37}-1.0035>0.3047 .
$$

**Open step.** The signed average of $-M(n)J(n)$ over the indicated composite products still needs an independent upper bound. The progression estimates control the two short terms in (2). They do not estimate the imbalance of the two signs on this restricted list. No Hardy–Littlewood asymptotic, GUE law, or simplicity hypothesis has been used.
