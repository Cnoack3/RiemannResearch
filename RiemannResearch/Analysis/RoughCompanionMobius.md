# A signed Möbius sum on rough composite companions

**Status on 30 December 2026.** Equation (11) in the supplied *Twin primes at gap two* remains open. This note gives the upper bound $\limsup R_D/(SC)<0.54$ under RH and Dirichlet GRH. A bound of $0.30$ on a subsequence would suffice for infinitude. The requested $0.125$ is stronger still.

The [Lean module](RoughCompanionMobius.lean) proves the finite identities, the error comparison, and implications with explicit hypotheses. The asymptotic estimates below are paper arguments. In particular, the formal statements do not derive the analytic inputs from GRH.

## 1. The problem and the reduction

Put $L=\log X$, $z=(3X)^{1/6}$, $I=(X+2,2X+2]$, $D=\lfloor X^{1/16}\rfloor$, and

$$
S=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right),\qquad U=X/L^2,\qquad H=SLU.
$$

All products indexed by $p$ are over primes. Let $C_j$ contain the integers in $I$ with exactly $j$ prime factors counted with multiplicity, each at least $z$. Set $\mathcal C=C_2\cup C_3\cup C_4$, $C=|\mathcal C|$. Use $\mu$ for the Möbius function, $\Lambda$ for the von Mangoldt function, and $\varphi$ for Euler's totient. For $m\in\mathcal C$ write $n=m-2$. The signed sum is

$$
R_D=\sum_{m\in\mathcal C}\sum_{d\mid n,\ d>D}\mu(d)\log(n/d).
$$

Taking $k=n/d$ recovers (10) exactly. Both factors are odd for large $X$, and $k=1$ contributes zero. Equation (11) asks for $\liminf R_D/(SC)\le 1/8$.

Set $Y=\sqrt X/L^{80}$ and $A=B=\lfloor\sqrt Y\rfloor$. We will show

$$
R_D=T_{A,B}+o(C),\qquad
T_{A,B}=\sum_{\substack{d>A,\ r>B\\ dr+2\in\mathcal C}}
\mu(d)\sum_{\ell\mid r,\ \ell>B}\Lambda(\ell). \tag{1}
$$

In particular both factors exceed $X^{1/4}/L^{40}$ and both are strictly below $2X^{3/4}L^{40}$. This removes every fixed cofactor simultaneously. The remaining estimate concerns the cancellation between positive and negative values of $\mu(d)$ on these products.

## 2. The exact correction

Let $S_a$ be the part complementary to $R_a$ with $d\le a$. Write $w(e)=\sum_{d\ell=e,\ d\le A,\ \ell\le B}\mu(d)\Lambda(\ell)$ and $N(e)=\#\{m\in\mathcal C:e\mid m-2\}$. For $B\le X$ the exact identity is

$$
R_D=T_{A,B}+S_A-S_D-\sum_{e\le AB}w(e)N(e). \tag{2}
$$

Indeed, first move the cutoff from $D$ to $A$. Expand $\log r=\sum_{\ell\mid r}\Lambda(\ell)$. For each $\ell\le B$ dividing $n$, we have $n/\ell>1$. Hence the Möbius sum over $d>A$ dividing $n/\ell$ equals **minus** the sum over $d\le A$. This proves (2), including the sign. Moreover $|w(e)|\le\sum_{\ell\mid e}\Lambda(\ell)=\log e$. This grouping of Vaughan's identity is implemented in `window_identity` and `correction_error`. See also [Tao, Notes 3, Lemma 18](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/).

## 3. Distribution up to $Y$

Here are details for the particular moving lists, so that estimates for primes alone need not be assumed for their products. For each $2\le j\le5$ and any prefix $J=(X+2,t]\subseteq I$, put $M=|C_j\cap J|$. Under Dirichlet GRH,

$$
\sum_{\substack{e\le Y\\e\ {\rm odd}}}
\left|\#\{m\in C_j\cap J:m\equiv2\bmod e\}-\frac{M}{\varphi(e)}\right|
\ll X/L^7 . \tag{3}
$$

* Partition primes in $[z,3X]$ by geometric intervals with ratio $1+L^{-9}$. There are $O(L^{10})$ intervals. Use ordered $j$-tuples with weight $1/j!$. Repeated prime factors cost at most $\sum_{z\le p\le\sqrt{3X}}(X/p^2+1)\ll X^{5/6}$ integers. Even summed over moduli the loss is $O_\epsilon(X^{5/6+\epsilon})$ by the divisor bound on $m-2$ and $\sum_{e\le Y}1/\varphi(e)\ll L$.
* Discard boxes intersecting an endpoint in product coordinates. Their products lie in two intervals of total length $O(X/L^9)$. The weight per integer is at most one. Counting all integers in one residue class, and bounding the model separately, costs $O(X/L^8+Y)$ after summing over moduli. This estimate is uniform in $t$.
* For each remaining box and nonprincipal character modulo $e$, the classical GRH explicit formula gives $\sum_{p\le v}\chi(p)\ll\sqrt v\,L^2$ at the interval endpoints. This follows from the corresponding $\Lambda$ estimate by removing proper powers and partial summation. Inducing a character removes only primes dividing $e$. The product of the upper endpoints of a contributing box is $O(X)$. The product of the character sums is therefore $O(\sqrt X L^{2j})$. Character orthogonality divides by $\varphi(e)$ when summing the characters. The nonprincipal error over all boxes and moduli is $O(Y\sqrt X L^{12j})=O(X/L^{20})$ or smaller.
* The principal character counts only reduced residues. For each product $m$, the correction to the unrestricted mean is at most $\sum_{p\mid m}\sum_{e\le Y,\ p\mid e}1/\varphi(e)\ll L/z$, since $\varphi(pu)\ge(p-1)\varphi(u)$ and $m$ has at most five prime factors. This proves (3).

The bound for the sum of $1/\varphi(e)$ follows by summing $e/\varphi(e)=\sum_{a\mid e}\mu^2(a)/\varphi(a)$ with weight $1/e$. For the GRH input see Montgomery and Vaughan, *Multiplicative Number Theory I*, Chapter 13, on Dirichlet $L$-functions under GRH.

## 4. Evaluation of the short terms

For $a=D,A$, (3) and partial summation with $\log((m-2)/d)$ show that

$$
S_a=\sum_{m\in\mathcal C}\sum_{d\le a} c_d\log((m-2)/d)+O(X/L^6),
\qquad c_d=\mathbf1_{2\nmid d}\mu(d)/\varphi(d).
$$

The boundary weights are $O(L)$, the integrated derivative has bounded mass, and (3) holds at every integration endpoint. Even moduli give zero. For $F(y)=\sum_{d\le y}c_d$ one has $F(y)\ll y^{-1/4}$ under RH. Indeed,

$$
\sum c_d d^{-s}=\frac{G(s)}{\zeta(1+s)},\quad
G(s)=\frac1{1-2^{-1-s}}\prod_{p>2}\frac{1-p^{-s}/(p-1)}{1-p^{-1-s}}.
$$

The coefficients of $G$ are absolutely summable with weight $n^{1/4}$, since the odd local coefficient at $p^j$ is $-p^{-j}/(p-1)$ for $j\ge1$. Convolve with $\mu(k)/k$, whose sum through $y$ is $O(y^{-1/4})$ by the classical RH bound on the Mertens function and partial summation. Differentiation at zero gives $-\sum c_d\log d=G(0)=S$. The cutoff costs $O(L a^{-1/4})$ per row. Thus $S_a=SC+o(C)$, using $C\asymp X/L$ as proved below.

By (3) and the weight bound, the final term of (2) is

$$
C\sum_{\substack{\ell\le B\\\ell\ {\rm odd}}}\Lambda(\ell)
\sum_{\substack{d\le A\\d\ {\rm odd}}}\frac{\mu(d)}{\varphi(d\ell)}
+O(X/L^6).
$$

Common prime factors matter here. For $\ell=p^j$ odd let $F_p(y)$ omit multiples of $p$ from $F(y)$. Splitting the squarefree index $d$ according to $p\mid d$ gives

$$
F_p(y)=F(y)+\frac{F_p(y/p)}{p-1},\qquad
\sum_{\substack{d\le A\\d\ {\rm odd}}}\frac{\mu(d)}{\varphi(dp^j)}
=\frac1{\varphi(p^j)}
\left(F(A)+\frac{F_p(A/p)}{p(p-1)}\right).
$$

Indeed, for $p\mid d$ the reciprocal totient of the product has an extra factor $1-1/p$ compared with the product of reciprocal totients. Iteration gives $F_p(y)\ll y^{-1/4}$ uniformly, since $p^{1/4}/(p-1)\le3^{1/4}/2<1$ and $F_p(y)=0$ below one. The model is $O(C A^{-1/4}L^2)=o(C)$. This proves (1). The Lean equivalence `balanced_iff` takes this short-term error estimate as its hypothesis.

## 5. Size of the composite list

For $2\le j\le5$, the prime number theorem gives $|C_j|=(b_j+o(1))X/L$ with

$$
b_j=\frac{6}{j!}\int_{\substack{t_i\ge1,\ i<j\\ \sum_{i<j}t_i\le5}}
\frac{dt_1\cdots dt_{j-1}}{t_1\cdots t_j},\qquad t_j=6-\sum_{i<j}t_i.
$$

To see this, discard repetitions as in §3 and order the factors. Fix the first $j-1$ primes with product $a$ and set $t_i=\log p_i/\log z$. The last prime count is asymptotic to $X/(a\log(X/a))$ away from the cutoff hyperplane on the admissible side. In the feasible region $X/a\ge z/3$, so the count is always $O(X/(aL))$. Mertens' reciprocal prime sum gives the limiting measure $dt_i/t_i$ on bounded intervals. A shrinking strip about the hyperplane contributes $o(X/L)$ by this bound and the zero limiting measure of the hyperplane.

We need $2.365<b=b_2+b_3+b_4<2.37$ and $b_5\le1/960$. The upper bound for $b$ follows from $b\le 6\omega(6)-1$ by subtracting the primes from the rough integers. Apply the rough-number estimate at both endpoints of $I$ with the same $z$, using continuity of Buchstab's function and $\omega(6)\le0.561522$ from [Wu, Lemma 2.10](https://www.impan.pl/shop/en/publication/transaction/download/product/82961).

For the lower bound, $b_2=\log 5$. Cancelling one denominator by symmetry using $6=\sum t_i$, then integrating, gives $b_3=\int_0^3 h(t)\,dt$ where $h(t)=\log(1+t)/(2+t)$. The function is concave on $[0,3]$ since

$$
(2+t)^3 h''(t)=2\log(1+t)-2(2+t)/(1+t)-(2+t)^2/(1+t)^2<0.
$$

The 16-panel trapezoid sum gives $b_3>0.6822$. For $b_4$ put $y_i=t_i-1$ so $\sum y_i=2$. On this simplex the mean of $\prod(1+y_i)$ is $1+2+24/20+32/120+16/840$ by integrating monomials. Jensen's inequality for the reciprocal, with simplex volume $2^3/3!$, gives $b_4\ge 1/[3(1+2+24/20+32/120+16/840)]>0.0743$. Together with $\log5>1.6094$ this gives the lower bound. Finally the simplex for $b_5$ has $\sum y_i=1$, volume $1/24$ and $\prod(1+y_i)\ge 2$, proving $b_5\le 6/(120\cdot24\cdot2)$.

## 6. Sieve bounds and the remaining interval

Let $B_X$ count primes $X<p\le2X$ with $p+2$ free of prime factors below $z$. Let $N_5$ count those with $p+2\in C_5$, and $T_X$ count twin starts. Because $z^6=3X>2X+2$ for $X>2$, and prime companions are rough for large $X$,

$$
P_X=\#\{m\in\mathcal C:m-2\text{ prime}\}=B_X-N_5-T_X.
$$

Apply the Rosser–Iwaniec linear sieve to $p+2$ with odd sieving primes, density $1/(q-1)$ at prime $q$, and level $Q=X^{4/7-\delta}$ for small fixed $\delta>0$. The sieve product is asymptotic to $S e^{-\gamma}/\log z$ by Mertens' theorem. The Bombieri–Friedlander–Iwaniec theorem for well-factorable weights controls both signed sieve remainders for the fixed reduced residue $-2$. Restriction to primes below $z$ in the support of squarefree moduli is effected by restricting the prime factors in each convolution factor. Equivalently use the well-factorable Rosser–Iwaniec weights on the sieving primes. Apply the progression estimate at $2X$ and $X$ with the same weights, **before** using the lower bound. See [Wu, Lemmas 2.2 and 2.7, and §11](https://www.impan.pl/shop/en/publication/transaction/download/product/82961). The main term for the prime interval is $\operatorname{li}(2X)-\operatorname{li}(X)\sim X/L$.

Let the sieve error parameter and $\delta$ tend to zero after taking limits in $X$. Then $s=\log Q/\log z\to24/7$. The usual linear sieve functions in this range give

$$
\frac72\log(17/7)\le\liminf\frac{B_X}{SU}
\le\limsup\frac{B_X}{SU}
\le\frac72\left(1+\int_0^{3/7}h(t)\,dt\right).
$$

Indeed $s f(s)/(2e^\gamma)=\log(s-1)$ and $s F(s)/(2e^\gamma)=1+\int_0^{s-3}h(t)\,dt$. The left constant exceeds $3.105$ and the right is below $3.632$ by the midpoint upper bound for the concave $h$. All logarithmic comparisons here and in §5 can be checked rationally. For $x\ge1$ set $u=(x-1)/(x+1)$. Use $2\sum_{i=0}^{12}u^{2i+1}/(2i+1)$ for a lower bound for $\log x$ and add $2u^{27}/(27(1-u^2))$ for an upper bound.

For $N_5$, sieve $m-2$ with $m\in C_5$ to the same $z$, now at level $Y$. The same local density applies by (3), and the total progression error is $o(U)$. Here $s\to3$, so the upper sieve gives

$$
\limsup N_5/(SU)\le 6 e^{-\gamma} F(3)b_5=4b_5\le1/240.
$$

The prime-power error in $\sum_{m\in\mathcal C}\Lambda(m-2)$ is $O(\sqrt X L^2)$, since there are $O(\sqrt X L)$ proper powers. Replacing the prime logarithms by $L$ costs at most $(\log 2)B_X=O(U)$. Consequently

$$
\frac{R_D}{SC}=\frac{L P_X}{SC}-1+o(1),
\qquad
\limsup \frac{R_D}{SC} \le \frac{3.632}{2.365}-1<0.54. \tag{4}
$$

The upper bound uses only $P_X\le B_X$. The Lean lemma `weak_upper` uses slightly looser finite inputs including the proper powers.

For infinitude it would suffice to prove $\liminf T_{A,B}/(SC)\le0.30$. Indeed (1) and (4) then give

$$
\limsup \frac{T_X}{SU}
\ge \frac72\log(17/7)-\frac1{240}-1.30\,(2.37)>0.020.
$$

The Lean theorem `twins_of_balanced_bound` uses $0.301$ on arbitrarily large windows and rounded eventual bounds, preserving a positive margin. The separate `twins_of_eleven` uses the original, weaker sieve inputs from the supplied note. Neither theorem establishes its signed hypothesis.

## 7. What still needs a proof

Distribution in §3 suffices for the correction because $AB\le Y$. In the remaining sum one must control a signed weight on $d$ and a divisor weight on $r$ simultaneously at the fixed shift $dr+2$. Treating $d$ as a modulus and replacing counts by progression means leaves the second weight untreated. Also the range of $d$ extends past $Y$. Dropping that weight or its dependence on $d$ would lose the conclusion.

Another way to see the required precision is to encode the list using the coefficients of degrees two through four in $w^{\Omega(m)}\mathbf1_{P^-(m)\ge z}$. Its natural multiplicative majorant on $|w|=1$ has reciprocal prime sum $O(1)$ up to $2X+2$. In [Hughes, Theorem 7](https://arxiv.org/pdf/2612.15815), condition (1.1) for this majorant allows no fixed positive density parameter as $X$ grows. At zero density the stated comparison scale $X L^{-1+\eta}$ for fixed $\eta>0$ is too large for (1). This observation concerns that application only. It rules out no other proof under RH and GRH.

Thus (4) bounds the signed sum, while the needed additional saving to $0.30$ for infinitude or to $1/8$ for (11) remains open. Neither Hardy–Littlewood, GUE, nor simplicity is assumed.
