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

$$
L_D-L_D^{\rm comp}
=\sum_{\substack{n\in I\\ n+2\ {\rm prime}}}\Lambda(n)\Lambda(n+2).
$$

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

## What survives deletion at the square-root cutoff

Take $D=\lfloor\sqrt X/\log^6 X\rfloor$ and put
$R_D=\sum_{D<d\le X+1}\Lambda(d)A_d$.
Under Dirichlet GRH, as $X$ tends to infinity through the integers,

$$
\boxed{
\frac{F_D}{X\log X},\quad
\frac{L_D}{X\log X},\quad
\frac{L_D^{\rm comp}}{X\log X},\quad
\frac{R_D}{X\log X}
\ \longrightarrow\ \frac12 .
}
$$

Here $C$ for $F_D$ can be any fixed nonnegative constant in the limit
calculation. The inequality $F_D\le L_D$ uses a valid GRH constant.
The four limits are proved in [TwinDivisorLimits.lean](TwinDivisorLimits.lean)
by `lower_limit`, `large_limit`, `composite_limit` and `proper_limit`.

### Proof

1. [TwinDivisorMertens.lean](TwinDivisorMertens.lean) gives
   $\sum_{d\le D,\ d\ {\rm odd}}\Lambda(d)/\varphi(d)=\log D+O(1)$.
   Compare to the Mangoldt reciprocal sum. Write
   $w(n)=1_{\{n\ {\rm not\ prime}\}}\Lambda(n)/n$ for $n\ge1$.
   The absolute difference of the two summands is at most
   $w(d)+2w(d^2)$, including at $d=2$. The partial sums of $w$ are
   bounded by the higher-power part of the Mertens estimate.
2. [TwinDivisorCutoff.lean](TwinDivisorCutoff.lean) gives
   $\log D/\log X\to1/2$ including the floor. For large $X$ we have
   $G_d\le(36C+2)\sqrt X\log^2X$ for $1\le d\le D$.
   Using just $\Lambda(d)\le\log X$ gives
   $\sum_{d\le D}\Lambda(d)G_d\le (36C+2)X/\log^3 X=o(X)$.
   The modulus-one estimate and $\log X\le\log(n+2)\le\log(4X)$
   imply $H_X/(X\log X)\to1$. Substitution gives the first two limits.
3. [TwinDivisorSieve.lean](TwinDivisorSieve.lean) applies the repository's
   prefix sieve bound and the exact prime-power estimate to obtain
   $0\le P_X+\mathcal L_X=O(X)$. This bounds the deletion loss as well.
   Thus $L_D^{\rm comp}$ and $R_D=L_D-(P_X+\mathcal L_X)$ have the
   same leading term. This proof bypasses any limit in the auxiliary
   modulus $q$ in the finite deletion bound.

### A count with composite companions

Let $N_X$ count primes $p\in I$ such that $p+2$ is composite and admits
a prime divisor $r>D$. [TwinDivisorPowers.lean](TwinDivisorPowers.lean)
proves $\sum_n w(n)<\infty$ and bounds $A_d$ by $8X\log X/d$ for
$1\le d\le2X+2$. [TwinDivisorCompanions.lean](TwinDivisorCompanions.lean)
then gives

$$
L_D^{\rm comp}\le N_X\log^2(4X)
 +6X\log X\sum_{n\in I}w(n)
 +8X\log X\sum_{d>D}w(d).
$$

Indeed the second term bounds nonprime starts. For prime starts with
no prime divisor of $p+2$ above $D$, all surviving divisor weights come
from higher powers, covered by the third term. Both tails tend to zero
after dividing the inequality by $X\log X$. Since
$\log(4X)/\log X\to1$, `many_composite_companions` proves, under GRH,

$$
\forall c<\tfrac12,\qquad N_X>cX/\log X
\quad\text{for all sufficiently large }X .
$$

### The remaining signed difference

Keep the observed $H_X$ and define $U_X=H_X-\sum_{d\le D}\Lambda(d)M_d-R_D$.
The exact equation `measured_exact` and the GRH limit `measured_limit` are

$$
U_X-P_X=\sum_{d\le D}\Lambda(d)E_d+\mathcal L_X,\qquad
\frac{U_X-P_X}{X}\longrightarrow0 .
$$

This locates the difference at a finer scale. Each start counted by $N_X$
has $p+2=mr$ with $m>1$. TP-06 requires $m=1$ for arbitrarily large
starts. Even the last limit allows $P_X=0$ eventually. Proving a strict
surplus in the exact split on arbitrarily large blocks remains open.
