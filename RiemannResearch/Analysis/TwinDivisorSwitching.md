# Large factors of composite companions and the signed TP-06 remainder

Use $L=\log X$, $D=\lfloor\sqrt X/L^6\rfloor$, $R=\sqrt{2X+2}$ and $I=(X,2X]$. Letters $p,q,r,\ell$ denote primes. Write $N$ for the number of $p\in I$ with $p+2$ composite and $P^+(p+2)>D$. Write $H(\eta)$ for the count with $P^+(p+2)>X^{1-\eta}$, including prime companions. Write $P$ for the *weighted* sum $\sum_{p\in I,\ p+2\ \mathrm{prime}}\log p\log(p+2)$.

This note gives paper proofs. The companion [Lean module](TwinDivisorSwitching.lean) separates finite identities and the conditional count transfer from the analytic estimates. The starting points are the [half-mass calculation](TwinDivisorProgressions.md) and [corrected surplus](TwinDivisorSurplus.lean).

## Results and dependencies

* The uniform switch and the bound on collisions below are unconditional. In particular $H(\eta)\le 11\eta X/L+O(X/L^2)$ for $0\le\eta\le1/4$.
* With Dirichlet GRH and classical estimates, the limiting count satisfies
  $$
  0.55928 < \liminf NL/X \le \limsup NL/X \le 4\log(5/4).
  $$
  The lower bound uses the second moment of the contribution from small factors. Even the elementary switch with the half-mass input already improves $1/2$ strictly.
* Importing the uniform shifted-prime comparison of Hughes, Theorem 3, separately gives $NL/X=\log 2+O_\epsilon(L^{-1/2+\epsilon})$, including uniform bounds over prime-factor intervals in every fixed reduced progression. This uses a recent preprint as an external input. Combining that comparison with GRH also gives an asymptotic for either parity of the cofactor in each fixed band.
* With every correction retained, $P=B+T_1-T_2$ where the $T_a$ involve composite companions only and $B$ is an observed calibration. Under GRH, $B=\frac34 X\log 3+O(X/L^4)$. Strict positivity of the exact difference on arbitrarily large blocks is open.

## 1. Uniform switch including the endpoint

Let $m$ be a positive odd integer and define
$$
A(m)=\prod_{\ell\mid m,\ \ell>2}\frac{\ell-1}{\ell-2},\qquad
C_2=\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right).
$$
Let $U_m$ count $r$ with $p=mr-2\in I$ also prime. Even $m$ give zero for large $X$. Put $Y=X/m$. Uniformly in odd $m$ with $Y$ large,
$$
U_m\le \left(16C_2+O\left(\frac{\log\log Y}{\log Y}\right)\right)
 A(m)\frac{Y}{\log^2Y}. \tag{1}
$$
Indeed the interval for $r$ has length $Y$ and lower end $(X+2)/m$. Sieve $r(mr-2)$ with $\nu(\ell)=1$ for $\ell\mid 2m$, and $2$ otherwise. For squarefree $d$ the number of hits is $Y\nu(d)/d+O(\nu(d))$ by CRT. Sifting at $z=\sqrt Y/\log^6 Y$ misses no desired pair.

Here is the Selberg calculation used twice below, following the standard square majorant (see [Ford, Sieve Methods, p. 43](https://ford126.web.illinois.edu/sieve2023.pdf#page=43)). Write $\alpha(d)$ for the multiplicative density on squarefree integers, $g(\ell)=\alpha(\ell)/(1-\alpha(\ell))$ and $G(z)=\sum_{d\le z}\mu^2(d)g(d)$ over allowed primes. Use the nonnegative majorant $(\sum_{d\mid f,\ d\le z}\lambda_d)^2$, $\lambda_1=1$, with squarefree support. Here $f$ is the integer being sifted. The main quadratic form is
$$
\sum_{d,e}\lambda_d\lambda_e\alpha([d,e])
=\sum_j\frac1{g(j)}
\left(\sum_{j\mid d}\lambda_d\alpha(d)\right)^2.
$$
Set the inner sums to $\mu(j)g(j)/G(z)$. Inversion gives the form $1/G(z)$ and
$$
\lambda_d=\frac{\mu(d)}{G(z)}\prod_{\ell\mid d}(1+g(\ell))
\sum_{\substack{b\le z/d\\(b,d)=1}}\mu^2(b)g(b).
$$
In particular $|\lambda_d|\le1$ by including all products of $b$ with divisors of $d$ in $G(z)$. In (1) the total error is $O((\sum_{d\le z}\tau(d))^2)=O(z^2\log^2 z)$.

For $m=1$, convolve $\mu^2g$ with the Dirichlet inverse of $\tau(d)/d$. The residual Euler polynomials are $(1+g(\ell)u)(1-u/\ell)^2$. For odd primes, all nonconstant coefficients are $O(\ell^{-2})$, giving absolute summability with log moments. Their product at $u=1$ including $\ell=2$ is $1/(2C_2)$. Thus $G_1(z)=\log^2 z/(4C_2)+O(\log z)$ by $\sum_{d\le v}\tau(d)/d=\frac12\log^2 v+O(\log(2v))$. At each odd $\ell\mid m$ replace $2/(\ell-2)$ by $1/(\ell-1)$. Writing either sum as $U(z)+g(\ell)U(z/\ell)$ with $U$ nondecreasing shows the old/new ratio is at most $(\ell-1)/(\ell-2)$. This proves (1) with absolute constants, without any bound on the number of factors of $m$.

Expanding $A(m)=\sum_{d\mid m}b(d)$ with $b$ supported on odd squarefree $d$ and $b(\ell)=1/(\ell-2)$ for odd primes gives
$$
\sum_{\substack{m\le M\\m\ \mathrm{odd}}}\frac{A(m)}m
=\frac{\log M}{2C_2}+O(1).
$$
Indeed $\sum b(d)/d=1/C_2$, $\sum b(d)\log(2d)/d<\infty$, and the inner harmonic sum is over odd integers. An exceptional factor forces $m\le3X^\eta$. Partial summation with $(1-\log m/L)^{-2}$ in (1) gives, uniformly for $0\le\eta\le1/4$,
$$
\frac L X H(\eta)
\le \frac{8\eta}{1-\eta}
 +O\left(\eta\frac{\log L}L+\frac1L\right)
\le 11\eta+O(1/L). \tag{2}
$$
In particular $U_1=O(X/L^2)$. This is an upper bound only.

### A smaller constant using Dirichlet GRH

One can keep $r$ prime and sieve just $mr-2$. Use primes $\ell\nmid 2m$ and squarefree $d$ composed of them. The hit $r\equiv 2m^{-1}\bmod d$ has count
$$
\frac{\int_{(X+2)/m}^{(2X+2)/m} dt/\log t}{\varphi(d)}
+O(\sqrt Y\log^2 Y)
$$
by the GRH prime progression estimate for $d\le\sqrt Y$. Take $z=Y^{1/4}/\log^4Y$ so the error after squaring the weights is $O(z^2\sqrt Y\log^2Y)$. Here $g(\ell)=1/(\ell-2)$ on the allowed primes. For $m=1$, convolution with $1/d$ yields $G_1(z)=(\log z)/(2C_2)+O(1)$, since the residual Euler polynomials are $(1+u/(\ell-2))(1-u/\ell)$ for odd primes and $1-u/2$ at 2. Omitting the primes of $m$ costs at most $A(m)$ by the same monotone comparison. Hence (1) holds with $8C_2$ in place of $16C_2$, and the first right side in (2) with $4\eta/(1-\eta)$ in place of $8\eta/(1-\eta)$. This also gives $0\le P\le(8C_2+o(1))X$. It supplies no lower bound on $U_1$.

## 2. The collision term and what the half mass measures

At most two prime factors above $D$ occur, even with multiplicity, since $D^3>2X+2$ eventually. Two such factors force $p+2=ars$ with $a\le 3L^{12}$ and $D<r,s\le 3\sqrt X L^6$. Count by $a,r$ using (1) on $s$ with multiplier $ar$, retaining $ar\le(2X+2)/D$ so $\log(X/(ar))\asymp L$. Since $A(ar)\le A(a)A(r)$, $A(r)\le2$, Mertens' estimate gives
$$
J\ll\frac{X}{L^2}\sum_{\substack{a\le3L^{12}\\a\ \mathrm{odd}}}\frac{A(a)}a
\sum_{D<r\le3\sqrt X L^6}\frac1r
\ll \frac{X(\log L)^2}{L^3}. \tag{3}
$$
This bounds the number of starts even when $r=s$. The combined weight per row is bounded by $\log p\log(p+2)$, so the double rows cost $O(X(\log L)^2/L)=o(X)$ in weighted mass. The exact prime-divisor sum counts a repeated prime only once. Higher powers stay in the power correction.

Write
$$
T_a=\sum_{\substack{p\in I,\ p\equiv a\bmod3\\p+2\ \mathrm{composite}}}
\log p\sum_{\substack{r>D\\r\mid p+2}}\log r,\qquad T=T_1+T_2 .
$$
The difference between the repository's composite mass and $T$ is bounded by
$$
O\left(\sqrt X L^3+
L^2\sum_{\substack{D<q^j\le 2X+2\\j\ge2}}(X/q^j+1)\right)
=O(X^{3/4}L^5).
$$
For the reciprocal sum use $O(1/D)$ per base up to $\sqrt D$ and $O(1/q^2)$ above. Thus under the half-mass hypothesis $T\sim XL/2$. Retaining one cap for every ordinary row and the full cap for the exceptions gives
$$
\frac{T}{\log^2(4X)}\le (1-\eta)N+\eta(H(\eta)+J). \tag{4}
$$
This proves the proposed asymptotic inequality, including its missing correction. For example $\eta=1/32$ and the coarse version of (2) give $\liminf NL/X\ge 501/992$. For a stronger direct bound, integrate the tail cap. For the largest exponent $t=\log P^+(p+2)/L$,
$t\le 1-b+\int_0^b {\bf1}_{t>1-u}\,du+O(1/L)$.
Discarding the second factor costs $o(X/L)$ in normalized exponent sum by (3). Hence
$$
\frac12\le(1-b)\liminf NL/X+8[-b-\log(1-b)].
$$
Taking $b=1-e^{-1/16}$ gives $\liminf NL/X\ge 8(e^{1/16}-1)>1/2$. The one-dimensional version under GRH replaces 8 by 4 and gives $4(e^{1/8}-1)$ at $b=1-e^{-1/8}$.

## 3. A distribution bound from GRH

For a uniformly chosen prime $p\in I$, write $A$ for the event that a prime $r>R$ divides $p+2$. This prime is unique. Let $t=\log r/L$ on $A$ and zero otherwise. The difference between $\Pr(A)$ and $NL/X$ is $o(1)$ by (1), the PNT, and the following estimate. The [Brun–Titchmarsh inequality](https://web.math.princeton.edu/~gyujino/Selbergsieve.pdf) applied to $p\equiv-2\bmod r$ gives
$$
\#\{p\in I:\exists D<r\le R,\ r\mid p+2\}
\ll (X/L)\sum_{D<r\le R}1/r\ll X\log L/L^2. \tag{5}
$$
It also gives $O(\delta)+o(1)$ probability for $R<r\le X^{1/2+\delta}$ when $0<\delta<1/4$. At the upper endpoint use (2). In particular no weak subsequential limit of the subprobability law of $t$ restricted to $A$ has endpoint atoms. Write $\mu$ for such a limit and $n=\mu([1/2,1])$. By (3)–(5) and the half mass, $\int t\,d\mu=1/2$. We claim
$$
d\mu(t)\le 4\,dt/t,\qquad 1/2<t<1 . \tag{6}
$$

Fix $1/2<\alpha<\beta<1$. Count pairs with $X^\alpha<r\le X^\beta$ and $p=mr-2\in I$. Partition the relevant odd $m$ into intervals $(M,(1+\delta)M]$, padding both ends by at most one interval, with fixed $0<\delta<1/4$. Use the enlarged prime range
$$
(X+2)/((1+\delta)M)<r\le (2X+2)/M.
$$
Write $V=X/M$ and $K$ for the number of these primes. Here $X^\epsilon\ll M\ll X^{1/2-\epsilon}$ for a fixed $\epsilon>0$. Sieve $mr-2$ on odd squarefree $d\le Q=\sqrt X/L^{20}$ with density $1/d$. All $r>d$. The number of hits is
$$
\frac{\delta M K}{2d}
+ O\left(\frac{K\tau(d)}{\varphi(d)}
+\sqrt X L^2\sqrt{1+M/d}\right).
$$
Indeed the principal character counts odd $m$ coprime to $d$ by inclusion-exclusion. On each nonprincipal character, GRH and partial summation give a prime sum $O(\sqrt V L^2)$ for $r$. By orthogonality the mean square of the $m$ sums over all characters is at most $O(M(1+M/d))$, by counting congruent pairs. Apply Cauchy–Schwarz.

Use the preceding Selberg majorant with $z=\sqrt Q$. Here $G(z)=\sum_{d\le z,\ d\ \mathrm{odd}}\mu^2(d)/\varphi(d)=\frac12\log z+O(1)$, by convolution with $1/d$ as before (residual product $1/2$). Each error occurs at most $3^{\omega(d)}$ times from the lcm. Its sum is
$$
\ll K L^6+\sqrt X L^4(Q+\sqrt{MQ})=o(X/L^3)
$$
by the Euler product for $\sum_{d\le Q}\mu^2(d)6^{\omega(d)}/\varphi(d)$ and partial summation of $\sum_{d\le Q}3^{\omega(d)}\ll Q\log^2(2Q)$. Thus the bound per interval is $(8+o(1))\delta M K/(2L)+o(X/L^3)$. By the PNT,
$K=(2-1/(1+\delta)+o(1))V/\log V$ uniformly. Summing with mesh $\log(1+\delta)$ in $\log M$ gives
$$
\limsup\frac L X\#\{p\in I:A,\ \alpha<t\le\beta\}
\le4\frac{\delta(2-1/(1+\delta))}{\log(1+\delta)}\log(\beta/\alpha).
$$
Letting $\delta\downarrow0$ proves (6), by applying the bound to open intervals. The factor $1/2$ in the count of odd $m$ is essential.

In particular $\nu(dt)=t\mu(dt)$ has total mass $1/2$ and density at most $4$. Filling an interval of length $1/8$ at the right or left endpoint minimizes or maximizes the integral of $1/t$ against $\nu$, as follows by subtracting its value at the cut. Thus
$$
4\log(8/7)\le n\le 4\log(5/4).
$$
More generally a Borel set $E\subset[1/2,1]$ has $\nu(E)$ between $\max(0,1/2-4|E^c|)$ and $\min(1/2,4|E|)$, with complement taken in this interval. This bounds concentration on intervals.

## 4. A stronger lower bound from small and medium factors

Write $w_q=\log q/L$. On the same prime probability space let
$$
W=\sum_{\substack{q\le\sqrt D\\q\mid p+2}}w_q,\qquad
\mathcal Y=\{w_q:\sqrt D<q\le D,\ q\mid p+2\},\qquad Y_0=\sum_{y\in\mathcal Y}y .
$$
Use each prime only once. GRH, the PNT and partial summation give
$$
EW\to 1/4,\qquad EW^2\to (1/4)^2+1/32=3/32,\qquad
E\sum_{y\in\mathcal Y}f(y)\to\int_{1/4}^{1/2}f(y)\frac{dy}{y} \tag{7}
$$
for fixed continuous $f$ on a neighborhood of this interval. For single odd primes the probability is $\mathrm{Li}(I)/((q-1)\#\{p\in I\})+O(L^3/\sqrt X)$, where $\mathrm{Li}(I)=\int_X^{2X}du/\log u$. For distinct small primes the denominator $q-1$ is replaced by $(q-1)(q'-1)$. The aggregate error is $O(D L^3/\sqrt X)=o(1)$. In the second moment the diagonal gives $\int_0^{1/4}u\,du$ and removing the repeated term of the independent product costs $O(1/L^2)$. Prime 2 is absent.

Moreover $W+Y_0+t=1+o_{L^1}(1)$. To see this, use (5) for the omitted strip, and count repeated powers $q^j$ with $j\ge2$ up to $D$ by GRH. Their expected log contribution divided by $L$ is $o(1)$ since $\sum_{q,j\ge2}(\log q)/\varphi(q^j)<\infty$ (here $q$ is prime and $j\ge2$). Above $D$ use the power bound in section 2. All variables are bounded. Subtracting the medium diagonal $\int_{1/4}^{1/2}y\,dy=3/32$ gives
$$
E\left[t^2+2tY_0+2\!\!\sum_{\{y,z\}\subset\mathcal Y} yz\right]\to \frac12. \tag{8}
$$

Use the exact rational choices
$$
k=13/125,\qquad u=157/500,\qquad
c=\sqrt k\, e^{(u-2k)/(4k)},\qquad
a(y)=u-2k\max(0,\log(c/y)).
$$
Here $1/4<c<1/2$. For $y,z\in[1/4,1/2]$,
$$
a(y)\le y,\qquad a(y)+a(z)\le u+2yz .
$$
Indeed $a(1/4)<1/4$ and its slope is at most $8k<1$. Removing the positive-part truncations bounds the second left side above by $u+2k(1+\log(yz/k))$. Use $\log v\le v-1$.

On $A$, $2tY_0\ge\sum a(y)$ up to $o(1)$. Off $A$,
$$
2\sum_{\{y,z\}\subset\mathcal Y}yz\ge\sum_y a(y)-u-o(1).
$$
For zero or one factor this follows from $a\le u$, and for two it is the pair inequality. For $j\ge3$ factors sum the pair inequalities and divide by $j-1$. The surplus needed is covered by $4\sum_{\{y,z\}}yz/(j-1)\ge j/8>u$. All endpoint errors are uniform since at most four medium factors occur and the lower endpoint tends to $1/4$.

Finally let $l=5/6,\ h=23/24$. On $A$ use
$$
t^2\ge(l+h)t-lh-(t-l)_+(h-t)_+ .
$$
By (6) the expected cost in the limit is at most $4[(h^2-l^2)/2-lh\log(h/l)]$. Insert all three inequalities into (8) and use $\int a(y)\,dy/y=u\log 2-k\log^2(4c)$ over the medium range. We obtain
$$
\boxed{
n\ge
\frac{(l+h-1)/2+4[lh\log(h/l)-(h^2-l^2)/2]
 +u(\log2-1)-k\log^2(4c)}{lh-u}
>0.55928 .} \tag{9}
$$
For a rational check use $\log(4c)=\tfrac12\log(16k)+(u-2k)/(4k)$ and bound each $\log x$ by $2\sum_{i=0}^{11}z^{2i+1}/(2i+1)$ from below and that sum plus $2z^{25}/(25(1-z^2))$ from above, $z=(x-1)/(x+1)$. The value is approximately $0.55928917$.

### Fixed progressions under GRH

In fact (6)–(9) hold if the prime is sampled in any fixed reduced class $p\equiv a\bmod b$, normalizing the count by $X/(\varphi(b)L)$. To see this, set $b'=[2,b]$ and use the odd lift of $a$. The proof of (7) works by CRT after omitting the finitely many primes dividing $b'$, whose distinct weights are $O_b(1/L)$. Repeated powers of these primes have bounded expected logarithmic contribution by summing progression estimates at $[b',q^j]$ up to $D$ and applying the earlier tail estimate above it. Therefore $E t\to1/2$ by $E(W+Y_0)\to1/2$ and the bounded total log identity. Endpoint estimates (2), (3) and (5) remain negligible in the required limits since $b$ is fixed.

For (6) split the prime variable $r$ into unit classes modulo $b'$. For each such class exactly one progression of $m$ modulo $b'$ satisfies $mr\equiv a+2\bmod b'$. Sieve only on $(d,b')=1$. The main term of the hit count, summed over the classes of $r$, becomes $\delta M K/(b'd)$. The character error has the same order up to a fixed factor. Indeed twisting a nonprincipal character modulo $d$ by any character modulo $b'$ leaves it nonprincipal by CRT. The mean square over $m$ in a progression is bounded by the same count of congruent pairs. Now $G(z)\sim (\varphi(b')/b')\log z$, which exactly compensates for the new progression density after normalization, since $\varphi(b')=\varphi(b)$. This proves the asserted transfer. In particular the lower bound of (9) persists within class $1\bmod3$ where no twin can occur.

## 5. Stronger distribution with a separate recent input

Here we import **Theorem 3** of S. D. Hughes, [Two-point Chowla and multiplicative functions at shifted primes](https://arxiv.org/pdf/2612.15815), pp. 1–2 (December 2026 preprint). The comparison is uniform over multiplicative $|f|\le1$, including tests depending on $X$. The quantitative bound (10) is conditional on that external result, whose proof has not been independently checked here. No GRH input is needed for (10).

For fixed modulus $b\ge1$ and reduced class $a$, set
$$
V_{q,a}=\sum_{\substack{p\in I,\ p\equiv a\bmod b\\p+2\ \mathrm{composite}\\q\mid p+2}}\log p .
$$
Then for any fixed $0<\epsilon<1/2$,
$$
\boxed{\sum_{D<q\le 2X+2}\left|V_{q,a}-\frac{X}{\varphi(b)q}\right|
\ll_{\epsilon,b}X L^{-1/2+\epsilon}.} \tag{10}
$$
In particular this controls arbitrary subsets of prime factors, even if selected after seeing the discrepancies.

First take $q>R$ and allow prime companions. For any subset $S$ of these primes choose the completely multiplicative function $f_S$ zero on $S$ and one on all other primes. On the block $1-f_S(n+2)$ is exactly the number of members of $S$ dividing $n+2$. The test $\mathbf{1}_{n\equiv a\bmod b}$ is a fixed linear combination of bounded multiplicative functions of $n+2$. Indeed for each $\ell^j\Vert b$ impose the valuation of $n+2$ truncated at $j$. The indicators $1_{v_\ell\le i}$ are multiplicative, and differences or complements give the required levels. If the required valuation is $i<j$, expand the unit condition on $(n+2)/\ell^i$ by characters modulo $\ell^{j-i}$ applied to the multiplicative unit part $m\mapsto m/\ell^{v_\ell(m)}$. Multiply these expansions. For $b=3$, the class $2$ test on prime or presieved starts is simply $1_{3\nmid n+2}$.

Apply Hughes at both endpoints with the same $w=(2L)^B$ for a sufficiently large fixed $B$. This replaces the prime log weight by $\Lambda_w(n)=\mathbf{1}_{(n,\prod_{\ell\le w}\ell)=1}\prod_{\ell\le w}(1-1/\ell)^{-1}$ on the whole test with error $O_{\epsilon,b}(XL^{-1/2+\epsilon})$. Take $S$ separately where the original-minus-model difference is positive and negative to obtain an absolute sum over $q$.

For each $R<q\le X\exp(-L^{1/3})$ the model sum for $q\mid n+2,\ n\equiv a\bmod b$ is
$$
\frac{X}{q\varphi(b)}+
 O_{A,b}\left(\frac{X}{qL^A}+\exp(O_{A,B}((\log L)^2))\right)
$$
for any fixed $A$. To verify this, ignore primes dividing $b$ in the exclusion since the class is reduced. Truncate inclusion-exclusion at two adjacent depths $\asymp C_A\log L$ of opposite parity. Each squarefree product $d$ has CRT count $X/(qbd)+O(1)$. The main-term truncation error is bounded using $(\sum_{\ell\le w}1/\ell)^j/j!$ at depth $j$, times the normalizing factor $O(\log L)$. There are at most $w^{O_A(\log L)}$ terms. The surviving density at primes dividing $b$ gives $b/\varphi(b)$. Summing the errors is harmless. For larger $q$, the trivial count $3X/q$, the same normalizing factor and Mertens give $O(X\log L/L^{2/3})$ in total. Finally remove the twins using (1), and add back $D<q\le R$ using Brun–Titchmarsh summed over this strip as in (5). This proves (10).

Write $N_a$ for the version of $N$ restricted to $p\equiv a\bmod b$. Since $\log p=L+O(1)$ and a row can repeat only as in (3), Mertens yields
$$
N_a=\frac{X}{\varphi(b)L}\log 2+O_{\epsilon,b}(X/L^{3/2-\epsilon}).
$$
Uniformly for $1/2\le\alpha\le\beta\le1$, the analogous composite count with $X^\alpha<P^+(p+2)\le X^\beta$ has $\log(\beta/\alpha)$ in place of $\log 2$. Consequently $LH(\eta)/X=-\log(1-\eta)+O_\epsilon(L^{-1/2+\epsilon})$ uniformly on $[0,1/4]$, using (1) for the twins. The limiting conditional distribution of $\log P^+(p+2)/L$ among the $N$ rows has density $1/(t\log 2)$ on $(1/2,1)$. The complementary factor has exponent $1-t+O(1/L)$.

For a shrinking endpoint there is a complementary input. Assume Theorem 1.2 of B. Pouly, [Prime counts in a fixed residue class and the factorization of the quotient](https://hexagonmath.org/pdf/2612.06027v1), p. 2, another recent preprint. Then
$$
H(\eta)\sim \eta X/L
\qquad (\eta\to0,\ \eta L/\log L\to\infty).
$$
Indeed set $\delta=\sqrt{\eta\log L/L}$. For $X^{1-\eta}<q\le X^{1-\delta}$ use the prime-modulus assertion with $s=1$, residue $-2$, endpoint $2X$ and dyadic $q\asymp Q$. The sum of absolute progression errors for $p\in I$ is $o(X/L^2)$ per dyadic interval, uniformly since $\log(2X/Q)/\log\log(2X)\to\infty$ even for the largest $Q$. There are $O(\eta L)$ intervals. The main term uses $\sum_q1/(q-1)=\log((1-\delta)/(1-\eta))+O(1/L)\sim\eta$ on this range. The discarded endpoint costs $O((\delta+1/L)X/L)$ by (2). The same equivalence holds after deleting the twins. This argument requires a growing range of cofactors and stops before fixed $m$.

### Testing the cofactor itself

Assume Hughes's comparison and Dirichlet GRH in this paragraph. Let $J=(T,U]\subset (R,2X+2]$, allowing $T=R$, and $F$ be any multiplicative function of modulus at most one. Set $J_m=J\cap((X+2)/m,(2X+2)/m]$, and interpret the integral over the empty set as zero. Uniformly in $J,F$,
$$
\sum_{\substack{p\in I,\ q\in J\\q\mid p+2}}\log p\ F((p+2)/q)
=2 C_2\sum_{\substack{m<R\\m\ \mathrm{odd}}}
 A(m) F(m)\int_{J_m}\frac{dt}{\log t}
+O_\epsilon(XL^{-1/2+\epsilon}). \tag{10a}
$$
In this sum both $p$ and $q$ are prime, and $m=1$ is included. To prove it, define two multiplicative functions agreeing with $F$ on prime powers of bases at most $R$. At primes above $R$ set the first to one, the second to zero in $J$ and one otherwise. Assign higher powers there zero in both. Their difference on $n+2$ is exactly the required test since $q>R$ forces $m<R$. Use Hughes and switch the resulting presieved sum to $m,q$.

Even $m$ contribute zero. For odd $m$, the primes dividing $2m$ impose no exclusion on $q$ since $q>R>w$. Each other prime $\ell\le w$ excludes one unit class, $q\equiv 2m^{-1}\bmod\ell$. Truncate as before. The main density after normalization is $2C_2(w)A_w(m)$, with both products restricted to primes at most $w$. The aggregate GRH error is
$X^{o(1)}\sum_{m<R}\sqrt{X/m}=X^{3/4+o(1)}$.
The Bonferroni tail is smaller than $X/L^A$ for each fixed $A$ by choosing the depths accordingly, using $\sum_{m<R}X/(mL)\ll X$. Replacing both truncated products costs a relative $O((1+L)/w)$ uniformly by bounding the number of prime factors of $m$ by $O(L)$. Take $B$ sufficiently large. This proves (10a).

For $F=\lambda$, the Liouville function, the main term in (10a) is $O(X/L)$. In fact
$$
\sup_{V\ge1}\left|\sum_{m\le V,\ m\ \mathrm{odd}}\lambda(m)A(m)/m\right|<\infty .
$$
First $\sum_{d\le V}\mu(d)/d=O(1)$ by $\sum_{d\le V}\mu(d)\lfloor V/d\rfloor=1$. Use $\lambda(n)=\sum_{j^2\mid n}\mu(n/j^2)$ and sum $1/j^2$ to get bounded harmonic partial sums for $\lambda$. Removing evens preserves boundedness by complete multiplicativity. Expand $A$ as in section 1 and use $\sum b(d)/d<\infty$. In the main term change variables $s=mt$ and sum first over $s/U\le m<s/T,\ m<R$ for fixed $s\in(X+2,2X+2]$. The extra weight $1/\log(s/m)$ is monotone and $O(1/L)$, so partial summation proves the assertion.

Consequently for each fixed $1/2\le\alpha<\beta\le1$, the composite rows with largest prime factor in $(X^\alpha,X^\beta]$ and either prescribed parity of the cofactor's $\Omega$ each number
$$
\frac{X}{2L}\log(\beta/\alpha)+O_\epsilon(X/L^{3/2-\epsilon}).
$$
Use (5) for the lower strip and (1) for the removed unit cofactor. This separates the two parity classes but leaves the unit cofactor mixed with $\Omega(m)=2,4,\ldots$ before removal. Taking $F(m)=z^{\Omega(m)}$ for $|z|=1$ and extracting the constant coefficient in (10a) isolates $m=1$. For $J=(R,2X+2]$ its model main term is of order $X/L$, below the comparison error.

## 6. Where the single pair enters

For $p\in I$ put $\chi(p)=1$ in class 1 modulo 3 and $-1$ in class 2. Retain the observed calibration
$$
B=\sum_{p\in I}\chi(p)\log p\left[
\sum_{\substack{d\le D\\d\mid p+2}}\Lambda(d)
+\sum_{\substack{d>D,\ d\mid p+2\\ d\ \mathrm{not\ prime}}}\Lambda(d)-\log(p+2)\right].
$$
By the divisor identity the bracket is the negative of the prime tail. Every twin start above 3 belongs to class 2. Thus for $X\ge3$ with $D\le X+1$ the exact signed equation is
$$
\boxed{\mathrm{measured}-\mathrm{signedError}-\mathrm{leakage}
=P=B+T_1-T_2.} \tag{11}
$$
In particular $T_2-T_1\le B$ and either equality holds or the gap is at least $L^2$. Here **both** prime factors of a double row stay in $T_a$. Dropping the second one at the single-pair scale is unjustified.

Under GRH the observed total with sign $\chi$ is $O(\sqrt X L^3)$ by partial summation. Every odd prime power $d\le D$ coprime to 3 has equal main terms in the two classes by CRT modulo $3d$ and a difference $O(\sqrt X L^2)$ in the prime log sums. Even $d$ contribute zero. The accumulated error is $O(D\sqrt X L^2)=O(X/L^4)$ by $\sum_{d\le D}\Lambda(d)\ll D$. For $d=3^j$ only class 1 contributes. The main term is
$$
X\log3\sum_{3^j\le D,\ j\ge1}\frac1{\varphi(3^j)}
=\frac34 X\log3+O(X/D).
$$
The higher powers above $D$ obey the bound in section 2. Hence
$$
P=\tfrac34 X\log3-(T_2-T_1)+O(X/L^4). \tag{12}
$$
A deficit of $\epsilon X$ below this main benchmark on arbitrarily large blocks would suffice. A deficit below it by $\omega(X/L^4)$ along a sequence would also suffice. Neither is forced by (9) or (10). Indeed the error of (10) after weighting by $\log q$ is of order at most $XL^{1/2+\epsilon}$, larger than $X$. Even an arbitrary fixed number of pairs can be hidden in the error of (12).

A calibration with fewer progressions is available by changing the composite statistic. Let $T_a^*$ count the entire log weight of factors other than 3, with multiplicity, on the same composite rows in class $a$, now **including** rows with no factor above $D$. Then
$$
P=B^*+T_1^*-T_2^*,\qquad
B^*=(\log3)\sum_{j\ge1}\sum_{\substack{p\in I\\3^j\mid p+2}}\log p
-\sum_{p\in I}\chi(p)\log p\log(p+2).
$$
This follows by subtracting the 3-adic part before splitting by class. There are $O(L)$ nonempty power ranges, so GRH gives $B^*=\frac34 X\log3+O(\sqrt X L^3)$. This is still insufficient to resolve one pair.

For comparison the original correction itself satisfies
$|\mathrm{measured}-P|\ll X/L^4+\sqrt X L^3$ under GRH. Apply the same accumulated GRH error to the unsigned short sum and count proper powers at either site for the leakage. This is an upper bound for the error, with no sign assertion.

### The total at the next order

There is a common offset in the two classes. Put
$$
K_X=L/2+6\log L+3\log2-1+\gamma
-\sum_{q>2}\frac{\log q}{(q-1)^2},
$$
where $\gamma$ is Euler's constant. Under GRH one has
$$
T_1+T_2+P=X K_X+O(X/L^4),\quad
T_1=\frac X2(K_X-\tfrac34\log3)+O(X/L^4),\quad
T_2+P=\frac X2(K_X+\tfrac34\log3)+O(X/L^4).
$$
Indeed $\sum_{p\in I}\log p\log(p+2)=X(L+2\log2-1)+O(\sqrt X L^3)$ by partial summation. Subtract the short divisor term with the above accumulated error, and the late powers as in section 2. Its short main coefficient is
$$
\sum_{\substack{d\le D\\d\ \mathrm{odd}}}\frac{\Lambda(d)}{\varphi(d)}
=\log D-\gamma-\log2+\sum_{q>2}\frac{\log q}{(q-1)^2}
+O(D^{-1/2}\log^2 D).
$$
For clarity, $\sum_{d\le D}\Lambda(d)/d=\log D-\gamma+O(D^{-1/2}\log^2D)$ by summation of the RH estimate for $\psi$. Its constant is the constant term of $-\zeta'(1+s)/\zeta(1+s)$ at $s=0$, by partial summation against $d^{-s}$ and $s\downarrow0$. Remove the powers of two and add the correction $1/\varphi(q^j)-1/q^j=1/(q^j(q-1))$ for odd primes. The truncated tail is $O(D^{-1/2}\log^2D)$ by splitting the bases at $\sqrt D$. Finally use $\log D=L/2-6\log L+O(1/D)$ and (12). These formulae distinguish the class whose composite mass can be calibrated directly from the class whose mass still includes the unknown twin contribution.

## 7. A signed cofactor test at single-pair resolution

For any real function $f$ on the positive integers let
$$
F(f)=\sum_{p\in I}\log p\sum_{\substack{r>D\\r\mid p+2}}\log r\ f((p+2)/r).
$$
Exactly $F(1_{m=1})=P$. There is also a polynomial test requiring no primality check on the cofactor. Let
$$
f_k(m)=\prod_{j=1}^k\frac{(2j+1)/m-1}{2j}.
$$
This is a degree $k$ polynomial in $1/m$. It equals one at $m=1$ and vanishes on the odd integers from 3 through $2k+1$. For odd $m>2k+1$ each numerator lies in $(-1,0)$. Since every cofactor is odd,
$$
0\le (-1)^k(F(f_k)-P)\le\frac{X\log^2(2X+2)}{2^k k!}.
$$
This uses $\sum_{r\mid p+2}\log r\le\log(p+2)$ and therefore includes all multiple rows. For any odd $k$ with $2^k k!>X\log^2(2X+2)/L^2$, positivity of $F(f_k)$ is equivalent to a hit on that block. The Lean lemmas `switchedTest_bounds` and `switchedTest_hit` take the one-sided approximation as input and use the slightly larger cap $\log(4X)$ for a uniform block budget. The least such odd $k$ is asymptotic to $L/\log L$ by Stirling. A positive lower bound for the actual signed sum remains open.

Finally, the full distribution statement (10) is stable under deleting every twin. Their total prime-start log weight is $O(X/L)$ by (1). The same stability holds for every fixed-band conclusion above. Hughes's Proposition 4 also gives a uniform obstruction to an $o(X/L)$ comparison over arbitrary multiplicative tests. It does not exclude a sharper estimate for an individual test. TP-06 still requires a strict sign in (11), or equivalently a positive signed cofactor test, on arbitrarily large blocks.

## 8. A specific multiplicative test for the remaining sign

In the notation of section 5, let $f_R(m)=1_{(m,\prod_{\ell\le R}\ell)=1}$. This is multiplicative and for $n\in I$ its value at $n+2$ is **exactly** the prime indicator there, since $R^2=2X+2$. Define
$$
M=\sum_{n\in I}\Lambda_w(n) f_R(n+2),\qquad
\Delta=\sum_{p\in I}(\log p)f_R(p+2)-M.
$$
The exact one-log test is $\Delta>-M$. A hit has $\Delta+M\ge L$. Under GRH the model itself can be evaluated at much higher precision than the uniform comparison. For $w=(2L)^B$ with fixed $B>0$,
$$
M=2\prod_{2<\ell\le w}\left(1-\frac1{(\ell-1)^2}\right)
\int_{X+2}^{2X+2}\frac{dt}{\log t}+O_{A,B}(X/L^A)
\qquad(A>0).
$$
Indeed sum over primes $r=n+2$ and impose $\ell\nmid r-2$ for odd $\ell\le w$. The condition at 2 is automatic. In the Bonferroni truncations of section 5 each squarefree odd $d$ imposes $r\equiv 2\bmod d$, with relative density $1/\varphi(d)$. The moduli and the number of terms are each at most $\exp(O_{A,B}((\log L)^2))=X^{o(1)}$, so the total GRH remainder is $X^{1/2+o(1)}$. The normalized product is as displayed.

Thus a cofinal one-sided estimate $\Delta\ge-(2C_2-\epsilon)X/L$ for some fixed $\epsilon>0$ would suffice. It is stronger than necessary for infinitude. For sufficiently large fixed $B$, Theorem 3 of Hughes supplies $|\Delta|\ll_\epsilon XL^{-1/2+\epsilon}$, which allows $\Delta=-M$. The relevant target is the sign for this particular roughness test, with the exact $M$ retained for a single-pair conclusion.
