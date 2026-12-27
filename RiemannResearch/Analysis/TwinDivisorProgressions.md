# A progression lower bound for shifted divisors

For Mixed TP-06, use the Dirichlet GRH version of the prime number theorem
in progressions from [PrimorialProjectionGRH](PrimorialProjectionGRH.lean)
and the single-pair correction from [PrimorialParseval](PrimorialParseval.md).
The finite identities and inequalities below are in
[TwinDivisorProgressions.lean](TwinDivisorProgressions.lean).

## The exact split

Let $I=(X,2X]\cap\mathbb N$, $X\ge2$, and $0\le D\le X+1$. Define

$$
A_d=\sum_{n\in I,\ d\mid n+2}\Lambda(n),\quad
H_X=\sum_{n\in I}\Lambda(n)\log(n+2),\quad
L_D=H_X-\sum_{1\le d\le D}\Lambda(d)A_d.
$$

For every $n\in I$ the divisor $n+2$ exceeds $X+1$ and every proper
divisor is at most $X+1$. The sum of $\Lambda$ over all divisors is
$\log(n+2)$. Consequently

$$
L_D=P_X+\mathcal L_X+\sum_{D<d\le X+1}\Lambda(d)A_d,
\qquad
P_X=\sum_{X<p\le 2X,\ p,p+2\ \mathrm{prime}}\log p\log(p+2).
$$

Here $\mathcal L_X$ is the exact [prime-power leakage](TwinPowerTransfer.lean)
from either endpoint of the raw Mangoldt pair. All displayed masses are
unnormalized, so $P_X=XW_X$ in the projection note.

Set $M_d=X\,1_{(d,2)=1}/\varphi(d)$, $E_d=A_d-M_d$, and
$G_d=4C\sqrt X\log^2(6dX)+\log(3X)$. Under Dirichlet GRH a single $C>0$
gives $|E_d|\le G_d$ simultaneously for all $X\ge2$ and $d\ge1$.
The signed identity and the lower estimate are

$$
\begin{aligned}
L_D
 &= H_X-\sum_{d\le D}\Lambda(d)M_d-\sum_{d\le D}\Lambda(d)E_d,\\
L_D
 &\ge (X-G_1)\log X-\sum_{d\le D}\Lambda(d)(M_d+G_d)=:F_D.
\end{aligned}
$$

The second line uses the progression of modulus one for the total mass.
Even moduli have zero model term and retain their errors.

By the recommended write-up's corrected band theorem, eventually for
every positive $q$ and every allowed $D$,

$$
L_D>\mathcal L_X+\sum_{D<d\le X+1}\Lambda(d)A_d
\ \Longleftrightarrow\
\operatorname{corrected}(X,q)>\frac{\log^2 X}{2X}.
$$

Replacing $L_D$ on the left by its lower bound $F_D$ is sufficient.
The Lean implication to TP-06 has this strict surplus as a hypothesis.

## Does the main term survive deletion of all prime companions?

Yes. The finite deletion inequality is also a theorem in the Lean file.
Write $L_D^{\rm comp}$ for the same divisor remainder as $L_D$, retaining
only $n$ with $n+2$ composite. For any $1\le q\le X$, a prime $n+2$ is a
unit modulo $q$. For $D\le X+1$ the exact deletion is

$
L_D-L_D^{\rm comp}
=\sum_{\substack{n\in I\\ n+2\ {\rm prime}}}\Lambda(n)\Lambda(n+2).
$

It is independent of $D$ and includes prime powers at the first site.
The cost of deleting such rows is at most

$$
\log(2X+2)
\sum_{\substack{a\bmod q\\(a+2,q)=1}}
\left(\frac{X}{\varphi(q)}1_{(a,q)=1}+G'_q\right).
$$

Here $G'_q$ has the form of $G_q$ and can use a second uniform constant.
Indeed the divisor remainder at $n$ is bounded above by
$\Lambda(n)\log(2X+2)$ before this deletion. Sum over classes and apply
the same progression theorem. Subtract this cost from $F_D$ to get an
independent lower bound for $L_D^{\rm comp}$.

## Asymptotic interpretation (paper argument)

Take $D=\lfloor\sqrt X/\log^6 X\rfloor$ for sufficiently large $X$.
Chebyshev's bound gives
$\sum_{d\le D}\Lambda(d)G_d\ll D\sqrt X\log^2 X=o(X)$.
One has

$$
\sum_{d\le D,\ d\ {\rm odd}}\frac{\Lambda(d)}{\varphi(d)}
=\log D+O(1).
$$

Indeed sum $\log n=\sum_{d\mid n}\Lambda(d)$ over $n\le D$, replace
$\lfloor D/d\rfloor$ by $D/d$ with total error $O(D)$, and use
$\log(D!)=D\log D+O(D)$. The change from $1/d$ to $1/\varphi(d)$
is bounded in total by $\sum_p(\log p)/(p-1)^2<\infty$. Omitting
powers of two also costs a bounded amount. Thus $F_D\sim X\log X/2$.
Since $\log(n+2)=\log X+O(1)$ uniformly on $I$, the signed identity
gives $L_D\sim X\log X/2$ too.

Now take a **fixed** product $q$ of the odd primes through $y$. Divide
the deletion cost by $X\log X$ and let $X$ tend to infinity. The error
tends to zero for this fixed $q$. By CRT the main coefficient is

$$
\frac{\#\{a\bmod q:(a(a+2),q)=1\}}{\varphi(q)}
=\prod_{3\le p\le y}\frac{p-2}{p-1}.
$$

This tends to zero as $y\to\infty$ by divergence of the prime reciprocal
sum. The order of limits matters. There is no need to take a growing
modulus inside a fixed-modulus estimate. For $D\le X+1$ every
discarded contribution is nonnegative by the divisor identity. Therefore

$$
\boxed{L_D^{\rm comp}\sim L_D\sim \tfrac12 X\log X.}
$$

In particular the first-order lower bound remains valid even after
removing every twin. This does not say the difference vanishes.

There is a prime-only consequence. Starts $n=p^a$ with $a\ge2$ contribute
$O(\sqrt X\log^3 X)$ by counting powers and bounding the two logarithms.
For higher powers $r^a>D$ in the companion divisor sum, the contribution
is at most
$$
O\!\left(\log^2 X\sum_{D<r^a\le 2X+2,\ a\ge2}(X/r^a+1)\right)
=O\!\left(\log^2 X(X/\sqrt D+\sqrt X\log X)\right).
$$
For $r\le\sqrt D$ the reciprocal tail is $O(1/D)$ per base, and for
larger bases it is $O(r^{-2})$. This is $o(X\log X)$. Each surviving
prime start contributes at most $\log(2X)\log(2X+2)$. It follows that at
least $(1/2-o(1))X/\log X$ prime starts have a **composite** companion
with a prime factor exceeding $D$. The factorization $p+2=mr$ in these
rows has $m>1$. To deduce TP-06 one must also exhibit $m=1$ at arbitrarily
large scales. No comparison of these two leading terms proves that.

The large-modulus signed average in section 6 of the recommended note
has the same issue. Its off-diagonal progressions are accessible to GRH,
while the zero translation retains the pair term. Nothing here establishes
the cofinal strict inequality.
