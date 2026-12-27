# How close the Mellin test comes to strictness

**TP-06 · paper 3101 · 26 December 2026**

The strict limsup for the actual prime weights is **open**. The leading
positive correction goes to zero. It persists even under the hypothesis
that all sufficiently large windows contain no pairs. Here we compute the
next correction, obtain an explicit interval of width $(25/49)^j$ across
which the nature of the test changes, and give a separate criterion stable
under absolute errors of polynomial size.

## 1. The exact signed identities

We use the [original test](TwinMellinMargin.md). For $j\ge1$ let
$$
 I_j=(j,3^{10j}]\cap\mathbb N,\quad
 w_j(n)=\frac{(2\log n)^{2j}}{(2j)!\,n^2},\quad
 M_j(f)=\sum_{n\in I_j}w_j(n)f(n).
$$
Write $\Lambda(p^k)=\log p$ for $p$ prime, $k\ge1$, and zero elsewhere.
Let $Q(n)$ equal $\Lambda(n)\Lambda(n+2)$ if at least one argument is
a proper prime power, and zero otherwise. Set
$$
\begin{aligned}
 H(n)&=(\Lambda(n)-1)(\Lambda(n+2)-1)-Q(n),\\
 U(n)&=\Lambda(n)+\Lambda(n+2)-1,\\
 T(n)&=\mathbf1_{\{n,n+2\text{ prime}\}}\log n\log(n+2)=H(n)+U(n),\\
 b_j&=\frac{1}{2\cdot4^j},\quad
 d_j=M_j(U)-4^j+b_j,\quad a_j=(4/25)^j,\\
 R_j&=\frac{4^j+M_j(H)-b_j}{a_j},\qquad D_j=d_j/a_j.
\end{aligned}
$$
In particular
$$
 \boxed{R_j=\frac{M_j(T)}{a_j}-D_j.} \tag{1}
$$
In the notation $x_j=(25/36)^j$, $y_j=(25/49)^j$, put
$$
 E_j=\frac{D_j-6/5}{x_j},\qquad
 F_j=\frac{E_j+13/3}{(36/49)^j},\qquad
 C_j(c)=-\frac65+\frac{13}3 x_j-c y_j.
$$
Then for **every** real $c$
$$
 \boxed{R_j-C_j(c)=\frac{M_j(T)}{a_j}+(c-F_j)y_j.} \tag{2}
$$

## 2. The sharp transition for fixed $c$

The linear calculation below gives $F_j\to90/7$, hence $E_j\to-13/3$
and $D_j\to6/5$.

* If $c>90/7$, (2) gives $R_j>C_j(c)$ for all sufficiently large $j$,
  solely by nonnegativity.
* If $c<90/7$, the inequality $R_j\ge C_j(c)$ for arbitrarily large $j$
  is **equivalent** to infinitude. Indeed, $F_j>c$ eventually and a
  successful index then forces $M_j(T)>0$. It locates a pair with
  $j<p\le3^{10j}$. The converse follows from §3.

In particular the lower bound with $c=13$ holds eventually. The bound with
$c=12$ at unbounded orders remains open. The two right sides differ by
exactly $y_j$. The criterion with $c=0$ also suffices. No conclusion at
$c=90/7$ is needed for this statement.

If there are only finitely many pairs, $M_j(T)=0$ eventually. Thus
$$
 R_j=-6/5+(13/3)x_j-(90/7+o(1))y_j\longrightarrow -6/5
$$
**from above**. In fact $R_j\ge-6/5+4x_j$ eventually in either case.
This is why pointwise strictness alone cannot prove the strict limsup.

## 3. A single pair and a stable criterion

Let $p,p+2$ be prime and $j=\lfloor\log p\rfloor\ge1$. As in the
original test, $p\in I_j$. Monotonicity for $m\ge1$ of the Stirling
sequence $m!/(\sqrt{2m}(m/e)^m)$ bounds it above by $e/\sqrt2<3$.
Consequently
$$
 (2j)!\,e^{2j}\le6\sqrt j(2j)^{2j},\qquad p^2\le9e^{2j}.
$$
Because both logarithms in $T(p)$ are at least $j$,
$$
 M_j(T)\ge w_j(p)T(p)\ge \frac{j\sqrt j}{54}. \tag{3}
$$
This increases with $j$, improving on the previous $(2/9)^j/9$.
More precisely, writing $\log p=j+u$ with $0\le u<1$, Stirling's
formula gives
$$
 w_j(p)T(p)=\frac{j^{3/2}}{2\sqrt\pi}
   (1+O(j^{-1}))(1+u/j)^{2j}e^{-2u}
 =\frac{j^{3/2}}{2\sqrt\pi}(1+O(j^{-1})).
$$
The last estimate is uniform by Taylor's formula for the logarithm.

Infinitely many pairs give (3) at unbounded orders. Thus, even if only
an eventual upper bound for $D_j$ is known, (1) gives $\limsup R_j=+\infty$
in the infinite case. With the limit of $D_j$ in §2, the extended
limsup belongs to $\{-6/5,+\infty\}$, and its value determines infinitude.

There is also a finite-sum result that needs **no** information on $D_j$.
Let $A_j$ be any approximation satisfying, eventually,
$$
 |A_j-(M_j(H)+M_j(U))|\le j\sqrt j/216.
$$
Then infinitely many twins are equivalent to $A_j\ge j\sqrt j/108$
for arbitrarily large $j$. Indeed at the orders from (3) the approximation
is at least $3j\sqrt j/216$, whereas a successful order in the test gives
$M_j(T)\ge j\sqrt j/216>0$. The tolerance is absolute. Relative to
the separate sums of size about $4^j$ it is still very small.

## 4. Computation of the linear term on paper

Set $A(s)=-\zeta'(s)/\zeta(s)$ and
$A_4(s)=A(s)-(\log2)2^{-s}-(\log3)3^{-s}$. For $\Re s>1$,
substituting $m=n+2$ in the shifted series and expanding through
degree six gives
$$
 \mathcal U(s)=\sum_{n\ge2}\frac{U(n)}{n^s}
 =A(s)-\zeta(s)+1+A_4(s)
 +\sum_{r=1}^{6}\frac{2^r(s)_r}{r!}A_4(s+r)+R(s),
$$
where $(s)_r=\prod_{i=0}^{r-1}(s+i)$. The remainder is holomorphic
on $\Re s>-6$ since $2/m\le1/2$ and the Taylor remainder of
$(1-2/m)^{-s}$ is $O_K(m^{-7})$ on compact $s$-sets $K$.

On $|s-2|\le15/2$, there are no poles from nontrivial zeros.
The first positive ordinate exceeds 14, as recorded in the
[zero tables](https://www.lmfdb.org/zeros/zeta/) with
[verification details](https://www.lmfdb.org/zeros/zeta/Source).
The [functional equation](https://dlmf.nist.gov/25.4.E1)
gives simple zeros at the negative even integers. At $s=1-r$ the
shifted pole cancels against $(s)_r$. The remaining residues are

| $s$ | Contributions | Sum |
|---|---|---:|
| $1$ | $1-1+1$ | $1$ |
| $-2$ | $-1-1$ | $-2$ |
| $-3$ | $-2(-3)$ | $6$ |
| $-4$ | $-2-2(-4)(-3)$ | $-26$ |
| $-5$ | $-2(-5)-(8/6)(-5)(-4)(-3)$ | $90$ |

Set $s=2-2z$. For a residue $r_b$ at $b$, the coefficient of $z^{2j}$
in $r_b/(2-2z-b)$ is $r_b(2/(2-b))^{2j}/(2-b)$.
Subtract the five principal parts and use Cauchy's estimate on
$|z|=15/4$. Termwise differentiation of the original series near
$z=0$ is justified by normal convergence. The coefficient obtained is
$$
 4^j-b_j+\frac65(4/25)^j-\frac{13}3(1/9)^j
       +\frac{90}7(4/49)^j+O((16/225)^j).
$$
The coefficient initially includes all $n\ge2$. Put $k=2j$.
Omitting $n\le j$ costs $O((2\log j)^k/k!)$ by absolute summability
of $|U(n)|/n^2$. For the tail $n>3^{10j}$ put $a=5\log3$.
Use integral comparison for the decreasing summand, then the change
of variables $t=\log n$. The cost is
$$
 \ll \frac{2^k}{k!}\int_{ak}^\infty t^{k+2}e^{-t}\,dt
 \ll k^2(2ae^{1-a})^k .
$$
Indeed the logarithmic derivative of the integrand there is at most
$-1/2$ for large $k$ and $k!\ge(k/e)^k$. Since $a>5$,
$2ae^{1-a}<10e^{-4}<4/15$, so both omissions fit the error above.
We conclude that
$$
 \boxed{
 D_j=\frac65-\frac{13}3(25/36)^j+
     \frac{90}7(25/49)^j+O((4/9)^j).
 }
$$
In particular $F_j=90/7+O((196/225)^j)$, proving the limit used in §2.

## 5. What information is lost in a proof using only separate row bounds?

Here is a test of the method on paper. Under RH, one can change the weights
on a subset of the primes, using **one common sequence** for both shifts,
in a way that preserves the five poles above and the usual square-root
error scale for individual character sums. Yet the modified prime-pair
product is eventually zero. This identifies a limitation of replacing
the exact coefficients by estimates. The modified weights do not equal
the natural logarithms prescribed by the problem.

More precisely, there are weights $0\le a(p)\le 4\log p$ and an extension
$A_*(p^k)=a(p)$, zero off the prime powers, such that

1. $a(p)a(p+2)=0$ for every sufficiently large twin pair.
2. For $x\ge2$, all Dirichlet characters $\chi\bmod q$ and all real $\alpha$,
   with $e(t)=\exp(2\pi i t)$ and $\Delta=A_*-\Lambda$,
   $$
   \left|\sum_{n\le x}\Delta(n)\chi(n)e(\alpha n)\right|
   \ll \sqrt{x\log x\log(2qx)} .
   $$
3. The change to $\mathcal U(s)$ is holomorphic for $\Re s>-6$.
   Hence all terms displayed in §4 through the error bound persist.

**Construction.** Work above a sufficiently large cutoff. Partition the
integers into successive slabs with endpoints $6\cdot2^k+3$ and
$6\cdot2^{k+1}+3$. Write $X$ for the left endpoint. Partition each slab
into blocks $[b,b+H)$ of lengths $H\asymp X^{2/3}$, also with endpoints
congruent to $3\bmod 6$. Such a partition follows by dividing into
$\asymp X^{1/3}$ nearly equal numbers of six-integer cells. Every large
twin starts at $5\bmod 6$, so no twin crosses a cut and the pairs are
disjoint.

For each pair replace $(\log p,\log(p+2))$ independently by $(L,0)$
or $(0,L)$ with probabilities $\log p/L$ and $\log(p+2)/L$, respectively,
where $L=\log p+\log(p+2)$. Leave all other primes unchanged for now.
Call this the random part. Each changed prime has mean-zero perturbation.
For fixed integer $x,q,\chi,\alpha$, group by pairs, including a possible
partial pair at $x$. The sum of squared bounds for these independent
increments is $O(x\log x)$ by $\sum_{p\le x}\log p\ll x$. Applying
[Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830)
to the real and imaginary parts gives failure probability
$\ll(2qx)^{-10}$ for the bound in item 2 with a sufficiently large
constant. Union over at most $q$ characters and a mesh of $O(x^3)$
points in $[0,1]$, and sum over $q,x$. Borel–Cantelli gives a
realization with the stated bound, adjusting the constant for finitely
many exceptions. The derivative in $\alpha$ costs $O(x^2)$ by the
same prime sum. This removes the mesh restriction. Taking integer parts
handles real $x$.

**Moment corrections.** Process the blocks in increasing order. Every
proper power in the current block has its base prime below the block, so
its final weight is already fixed. Set $u_n=(n-b)/H$. We will impose
$$
 \sum_{b\le n<b+H}\Delta(n)u_n^r=0,\qquad 0\le r<21. \tag{4}
$$
For the provisional prime weights the absolute residual of each equation
is $O(\log X)$ because each pair preserves its total weight and the two
values of $u^r$ differ by at most $2r/H$. Add the prescribed proper
powers. If $V_b$ is the sum of $|\Delta|$ over these powers, the residual
is now $O(\log X+V_b)$. Inductively $V_b\ll \sqrt X$ since the sum of
$\log p$ over all proper powers $p^k\le 3X$ is $O(\sqrt X)$ by Chebyshev's
bound, summing the $k=2$ term and then the $O(\log X)$ remaining
$O(X^{1/3})$ terms. We also have $\sum_b V_b\ll\sqrt X$ within the slab.

Choose 21 distinct points of $(0,1)$ and small disjoint intervals around
them. Under RH each corresponding subinterval of the block contains
$\gg H/\log X$ primes by the [classical estimate for the Chebyshev
function](https://arxiv.org/abs/1410.7015),
$\vartheta(x)=x+O(\sqrt x\log^2 x)$. At least half that order survive
with positive provisional weight, since a pair occupies at most two
places and only the endpoints can split a pair. For each interval
use as a column the average of $(1,u,\ldots,u^{20})^t$ over the surviving
primes there. These columns form a matrix with uniformly bounded inverse
by continuity at the Vandermonde matrix, choosing the intervals small
once and for all. Solve the 21 equations with the negative residuals on
the right and distribute each column's coefficient equally among its
survivors. The total absolute change per block is $O(\log X+V_b)$, and
the change per survivor is
$O((\log X+\sqrt X)\log X/H)=o(1)$. Choosing the starting slab large
ensures positivity and the claimed inductive bound $a(p)\le4\log p$.
No zero weight is reactivated. This proves item 1. The total correction
on primes and all proper-power perturbations in a slab together cost
$O(X^{1/3}\log X+\sqrt X)$ in absolute value. Summing slabs proves item 2.

**Continuation.** For large $n$ the two appearances of $\Delta(n)$
in the changed series carry the weight $n^{-s}+(n-2)^{-s}$. On any
compact $K\subset\{\Re s>-6\}$, with $\sigma_0=\min_K\Re s$, its
Taylor polynomial of degree 20 about the block's left endpoint leaves
an error $O_K(X^{-\sigma_0}(H/X)^{21})$. The polynomial contributes
zero by (4). Since $\sum_{n\text{ in slab}}|\Delta(n)|\ll X$,
the sum over all blocks of the absolute values of the block contributions
is $O_K(X^{-6-\sigma_0})$. This is summable over the slabs.
For $\Re s>1$ the grouping agrees with the absolutely convergent
Dirichlet series, proving item 3 by locally uniform convergence. The
truncation estimates of §4 apply unchanged.

Finally, define a completely additive function
$\ell_a(n)=\sum_{p^r\parallel n}r\,a(p)$. The divisor expansion
$A_*(n)=-\sum_{d\mid n}\mu(d)\ell_a(d)$ follows by expanding the
squarefree divisors and using $(1-1)^m$ over the other distinct primes.
It yields the same form of Pareto jump representation with altered
coefficients. Applying the proper-power correction with $A_*$, the
modified version of $T$ vanishes eventually by item 1. Its normalized
score thus converges to $-6/5$ despite items 2 and 3. This does not
address all consequences of RH or GRH for the true $\Lambda$. In
particular it does not preserve the exact Euler product logarithm.

## 6. Verification boundary

[Lean source](TwinMellinLimsup.lean) establishes the exact balances,
(3), the stable test, and the limit implications in §§1–3 with
the relevant linear limit written explicitly as a hypothesis. The
asymptotic constant in §3, the analytic continuation and tail estimates
in §4 and the obstruction in §5 are paper arguments.
See the [theorem catalog](../THEOREM_CATALOG_TWIN_MELLIN_LIMSUP.md).
The outstanding question is whether the true weights pass the hard
side of (2) at unbounded orders, for example with $c=12$.
