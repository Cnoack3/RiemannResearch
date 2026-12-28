# Exact forward phase and a quadratic twin test

Source — the user's exact-phase proposal, building on the [reversible tuple
argument](PrimeShiftReversible.md) at [dd2e65fa](https://github.com/Cnoack3/RiemannResearch/commit/dd2e65fadd3a7f2a4314b0b54d75bc37b68f65df).
The Lean namespace is `RiemannResearch.Analysis.PrimeShift.Reversible.Forward`.
All logarithms below are natural except where a base is indicated.

**Conditional result.** Assume RH. For each fixed positive integer width $k$,
including $k=2$, the series of quadratic energies diverges exactly when there
are infinitely many twin primes. The strict arithmetic lower bound is open,
including with Dirichlet GRH. The height, degree and filter play different
roles in the proof.

## 1. Forward phase

Let $X\ge3$ be an integer. At positive height $H$, sort every copy of each
positive zeta ordinate up to $2H$, counting multiplicity. Keep the indices
$s$ with $H<\gamma_i\le2H$. Keep the original zero-based indices when
forming tuples $B_b=\{i\in s:\lfloor i/k\rfloor=b\}$. Put
$K_{ij}=1/|B_b|$ within the same nonempty tuple and zero across tuples.
This convention includes the two possibly partial boundary tuples.
Each row sums to one, $K=K^\top=K^2$, and counting measure is reversible.

With $n=p+2$, put $t=\log p$, $u=\log(1+2/p)$, and
$c_H(n)=-2\pi\sqrt n/(H\log n)$. Define

$$
 A_{H,k}(p)=c_H(n)\sum_{i,j\in s}K_{ij}\cos(\gamma_i t+\gamma_j u).
$$

Reversing both ordinate signs with labels fixed preserves the summands.
Exchanging $t,u$ preserves the total by symmetry of $K$. The individual
off-diagonal phases need not be symmetric. Since $t+u=\log n$, the
row-sum identity gives the signed remainder exactly,

$$
 A_{H,k}(p)-B_H(n)=c_H(n)\sum_{i,j}K_{ij}
 \left[\cos(\gamma_i t+\gamma_j u)-\cos(\gamma_i\log n)\right],
 \qquad B_H(n)=c_H(n)\sum_i\cos(\gamma_i\log n).
$$

Here $B_H$ is the diagonal comparison using the entire row mass. Merely
keeping the $i=j$ summands of $K$ would give different weights.

The cosine is 1-Lipschitz. The checked travel estimate is
$\sum K_{ij}|\gamma_j-\gamma_i|\le kH$. For $X\le p\le2X$, use
$0<u\le2/p$, $\sqrt{p+2}\le2\sqrt p$ and $\log n\ge\log p$ to obtain

$$
 |A_{H,k}(p)-B_H(n)|\le \frac{8\pi k}{\sqrt X\log X}.
$$

This step needs neither RH nor a lower bound on zero gaps.

## 2. A uniform recovery bound

Take $a>0$ from [`signal_bound`](PrimeShiftOrdinateSpacing.lean).
Its proof permits $a=96\pi C$ for the constant $C$ in `integer_landau_bound`.
These constants are existential. There is no numerical cutoff asserted here.
For $1<T\le Y^2$, $1<n\le Y$, RH gives

$$
 |S_T(n)-b(n)|\le aY\log Y/T,\qquad
 b(n)=\Lambda(n)/\log n,\qquad S_T(n)=\Re\,\mathrm{signal}(T,n).
$$

In `band_eq`, $B_H=2S_{2H}-S_H$. With $Y=3X$, $1<H$ and $2H\le(3X)^2$,

$$
 |B_H(n)-b(n)|\le 2aY\log Y/H\le 12aX\log X/H.
$$

In particular $H=X^2/2$ yields, uniformly over **all** integers $X\le p\le2X$,

$$
 |A_{H,k}(p)-b(p+2)|\le
 \epsilon_{X,k}:=\frac{8\pi k}{\sqrt X\log X}+24a\frac{\log X}{X}
 \le\frac{8\pi k+384a}{\sqrt X\log X}.
$$

The last inequality follows from $\log X\le4 X^{1/4}$ by applying
$\log y\le y-1$ at $y=X^{1/4}$.
See [`coupling`, `band_error`, `recovery` and `error_bound`](PrimeShiftForwardPhase.lean).

## 3. Exact filter and energy

Let $R_X$ consist of primes $X<p\le2X$, $p\equiv5\bmod6$, for which
$p+2$ is **not** $b^e$ for any integers $b,e\ge2$. The predicate is a
bounded integer comparison. If $n=b^e$, then $b\le n$ and
$e<2^e\le n$, so searching $2\le b,e\le n$ is exact. A prime is never
removed. The base need not be prime. For a retained composite $n$, any
nonzero $\Lambda(n)$ would give $n=q^e$ with $q$ prime. The case $e=1$
contradicts compositeness and $e\ge2$ contradicts retention. Thus
$b(p+2)=b_p=\mathbf1_{\mathbb P}(p+2)$ on $R_X$.

Every twin start $p>3$ has residue $5\bmod6$ since one of $p,p+2$
would otherwise be divisible by 2 or 3. Hence $\sum_{R_X} b_p=T_X$,
the number of twin starts in $(X,2X]$, including a possible pair with
its right endpoint beyond $2X$. The input tests only start primality
and shifted perfect powers. The bit $b_p$ is used for the proof.

Write $A_p=A_{X^2/2,k}(p)$, $r_p=A_p-b_p$ and $E_X=\sum_{R_X}r_p^2$.
The finite identity and bounds in [`PrimeShiftForwardEnergy`](PrimeShiftForwardEnergy.lean) give

$$
 Q_X:=\sum_{R_X}A_p^2=T_X+2\sum_{R_X} b_pr_p+E_X,
 \qquad E_X\le X\epsilon_{X,k}^2.
$$

If $T_X=0$, then $Q_X=E_X$ exactly. If $\epsilon_{X,k}\le1$ then
$Q_X\ge(1-\epsilon_{X,k})^2T_X$. The signed cross term explains why the
quadratic alone does not have a proved summable absolute count error.

## 4. Summation and comparison

Let $X=2^j$, $D_k=(8\pi k+384a)/\log 2$. For $j\ge2$,

$$
 E_{2^j}\le D_k^2/j^2.
$$

Whenever $j>2D_k$ and $j\ge2$, an empty block has $Q_{2^j}<1/4$ and an
occupied one has $Q_{2^j}>1/4$. Dyadic blocks partition the tail. Finitely
many twins imply a summable series by comparison, while infinitely many
give arbitrarily late terms bounded below. Therefore

$$
 \lim_{L\to\infty}\sum_{j<L}Q_{2^j}=+\infty
 \quad\Longleftrightarrow\quad
 (\forall M)(\exists j\ge M)\ Q_{2^j}>1/4
 \quad\Longleftrightarrow\quad
 (\forall N)(\exists p>N)\ p,p+2\text{ prime}.
$$

This is [`divergence_iff` and `crossing_iff`](PrimeShiftForwardDyadic.lean).
The finite prefix $j<2$ has no bearing on convergence.

A single cubic $P(t)=t^2(3-2t)$ additionally gives a count approximation.
For $|t-b|\le1/4$ and $b\in\{0,1\}$ one has $|P(t)-b|\le4(t-b)^2$.
Thus $\left|\sum_{R_X}P(A_p)-T_X\right|\le4 E_X$ eventually, an
absolutely summable error on **all** dyadic blocks (`summable_cubic_error`).

| Feature | [Earlier vote](PrimeShiftTupleVote.lean) | Forward phase |
|---|---|---|
| Height $H$ | $X\log^2 X$ | $X^2/2$ in the main theorem |
| Diagonal frequencies | $\log p\pm 2/p$ | $\log(p+2)$ |
| Shifted prime powers | separated by a fourth-power seed and iterations | removed by bounded power comparisons |
| Polynomial degree in each score | $4\cdot3^{\lfloor\log_2(2j)\rfloor+1}$ for $j\ge1$ | 2 for detection, 3 for summable count error |
| Absolute count error on every late block | $\le 1/(4X)$ | $\le4D_k^2/j^2$ with the single cubic |

The simpler statistic costs more ordinate height and a power filter.
The more general band estimate also permits $H=X^{3/2}\log^2 X$ for
all sufficiently large $X$. It yields the same dyadic order, with
$8\pi k+12a$ replacing $8\pi k+384a$.

### Two refinements on paper

First, the travel constant can be halved. In a tuple of size $m$ with
ordered values $y_1,\ldots,y_m$, the contribution is
$\frac2m\sum_{r<m}r(m-r)(y_{r+1}-y_r)\le\frac m2(y_m-y_1)$.
Sum over the ordered tuples to get at most $kH/2$.
Also $u\le2\sinh(u/2)=2/\sqrt{p(p+2)}$ because $u\ge0$
and $\cosh v\ge1$. Together these give
$2\pi k/(\sqrt X\log X)$ for the coupling, or $4\pi/(\sqrt X\log X)$
at width two. The Lean bound above uses the original travel estimate.

Second, on any finite collection of consecutive dyadic blocks $J,\dots,L$
with $J\ge2$, the reverse triangle inequality applied to the concatenated
vectors of scores and bits gives

$$
 \left|\sqrt{\sum_{j=J}^L Q_{2^j}}-\sqrt{\sum_{j=J}^L T_{2^j}}\right|
 \le \sqrt{\sum_{j=J}^L E_{2^j}}
 \le D_k/\sqrt{J-1}.
$$

The last step uses $1/j^2\le1/(j-1)-1/j$. In particular a finite tail
block with energy above $D_k^2/(J-1)$ forces a twin in that block.
If either cumulative sum diverges, their ratio tends to one.

## 5. Inversion and the single arithmetic inequality

[`inverse_comparison`](PrimeShiftForwardDyadic.lean) equates the late
threshold $Q_{2^j}>1/4$ with the existing [inverse Mellin
certificate](PrimeShiftTupleInversion.lean). Write $X=2^j$, $Y=2X+2$,
$m=\mathrm{testOrder}(Y)$. For an RH-dependent $B>0$ its inequality is

$$
 \mathrm{readout}(B,Y,m)>\tfrac12\mathrm{ratio}(X)^m .
$$

This is a signed threshold on actual data. For an elementary explanation
of the limitation of inversion, take $\mathcal R=\bigcup_{j=J}^L R_{2^j}$
and let $A_p$ use the height of the unique block containing $p$. Then

$$
 \lim_{U\to\infty}\frac1{2U}\int_{-U}^U
 \left|\sum_{p\in\mathcal R} A_p p^{-it}\right|^2dt
 =\sum_{j=J}^L Q_{2^j}.
$$

Each cross term has the factor
$\sin(U\log(p/q))/(U\log(p/q))$, tending to zero for $p\ne q$.
The same equality for the residuals preserves the finite error budget.
Inversion is compatible with a finite-energy tail whenever the twin
bits vanish there.

### Nearest integer and Dirichlet GRH

Use the exact quantities of [`PrimeShiftGrid`](PrimeShiftGrid.lean) and
[`PrimeShiftProgressions`](PrimeShiftProgressions.lean). The parameter $B$
below is chosen from the uniform Fourier recovery theorem. Write
$L=\log X$, $d=\mathrm{drift}(X)$,
$\ell=\mathrm{lowerTest}(B,X,1)$ and
$W_X=X^{-1}\sum_{X<p\le2X,\ p,p+2\ \mathrm{prime}}\log p\log(p+2)$.
At every sufficiently large $X$ under RH, for each integer $m$,

$$
 F_X(m)=4X\ell+2mLd-(mL)^2,\qquad
 F_X(m)+(d-mL)^2=4XW_X .
$$

Choose the one integer $m_X=\lfloor d/L+1/2\rfloor$. Its loss is at most
$L^2/4$. When $T_X=0$ one gets $F_X(m_X)=-(d-m_XL)^2\le0$.
When $T_X\ge1$, $XW_X\ge L^2$, giving $F_X(m_X)\ge15L^2/4$.
Thus even the sign at this single, predetermined tangent suffices.
Dirichlet GRH places the point in the original allowed grid for some
$c>0$ by $d^2\le4X\mathrm{tol}(c,X,1)^2$ and

$$
 (m_X L)^2\le 2d^2+2(d-m_X L)^2
 \le 8X\mathrm{tol}(c,X,1)^2+2L^2 .
$$

See [`rounding`, `nearest_allowed`, `nearest_gap`,
`nearest_comparison` and `nearest_divergence`](PrimeShiftForwardNearest.lean).
The **open lower bound** for the $B$ from the recovery theorem is

$$
 \forall J\ \exists j\ge J,\qquad
 4X\ell+2m_XLd-(m_XL)^2>0,\qquad X=2^j .
$$

The bound on $d$ leaves the sign of the mixed term inside $\ell$ undetermined.

### Where GRH does force growing energy (paper)

There is a positive result before imposing primality at the start. Fix
$\eta>0$ and allow **any** $6\mid q\le\sqrt X/\log^{2+\eta}X$.
Use the same forward score on starts
$X<n\le2X$ with $n\equiv-1\bmod q$, excluding proper powers at $n+2$.
Call this set $R_X(q)$ and the sum of squares there $Q_X(q)$.
Uniformly over these moduli, for fixed $k$ under RH and Dirichlet GRH,

$
 Q_X(q)\sim\frac{X}{\varphi(q)\log X},\qquad
 \#\{n\in R_X(q):n\text{ prime}\}\sim\frac{X}{\varphi(q)\log X}.
$

Indeed [`progression_error`](../NumberTheory/GRHProgressions/Progression.lean)
at the two endpoints of $(X+2,2X+2]$ for residue $1$ gives Mangoldt mass
$X/\varphi(q)+O(\sqrt X\log^2 X)$. There are at most
$\sqrt{3X}+(3X)^{1/3}\log_2(3X)=O(\sqrt X)$ proper powers up to $3X$,
by splitting off exponent two. Removing their weights costs
$O(\sqrt X\log X)$. Since $X/\varphi(q)\ge\sqrt X\log^{2+\eta}X$,
all errors are uniformly lower order. Each prime weight in the interval
is $\log X+O(1)$. Hence the sum of squared target bits is asymptotic to
$X/(\varphi(q)\log X)$. The difference between the square roots of
this count and $Q_X(q)$ is at most $\sqrt X\,\epsilon_{X,k}=O_k(1/\log X)$
by the same recovery estimate, which holds for composite starts too.
This proves the first formula. Applying the progression estimate to
$-1\bmod q$ in $(X,2X]$ gives the second, since omitting all starts with
a proper power at the other end removes at most $O(\sqrt X)$ starts.

Taking $q=6$ recovers the full residue restriction. The missing step
is to keep positive energy above leakage on the **intersection** with
the prime starts. Both large marginal counts are compatible with an
empty intersection on cardinality grounds.

### A direct sign test in character coordinates (paper)

For $X=2^j\ge4$, identify the odd integers of $(X+2,2X+2]$ with
$G=(\mathbb Z/X\mathbb Z)^\times$, of size $M=X/2$, by reduction.
Let $U=\{p+2:p\in R_X\}$, let $V$ be all primes in that shifted
window, and put $\widehat U(\chi)=\sum_{u\in U}\chi(u)$, likewise for $V$.
Character orthogonality gives the exact signed identity

$$
 MT_X=|U||V|+\Re\sum_{\chi\ne\chi_0}
     \widehat U(\chi)\overline{\widehat V(\chi)} .
$$

Thus the real sum must exceed $-|U||V|$ cofinally. A Cauchy–Schwarz
estimate after removing the principal character permits magnitude up to
$\sqrt{|U|(M-|U|)|V|(M-|V|)}$. When $|U|+|V|\le M$ this is at least
$|U||V|$. The finite identity and separate norm bounds therefore allow
exact cancellation. They do not rule out the possibility that the actual
arithmetic data satisfy a stronger constraint.

The repository's [two-endpoint Dirichlet construction](DirichletBlockGram.lean)
uses a different modulus $2\lfloor(X+3)/2\rfloor$ and reconstructs the
actual shifted prime Gram matrix under GRH. For each fixed $X$, its
eventually exact off-diagonal $(0,2)$ entry is $T_X$. The order of
quantifiers matters. Eventual recovery at every fixed $X$ gives no
positive entry at a new $X$ without a strict arithmetic estimate.

### What a one-point estimate can miss (paper)

There is a symbolic comparison for progression estimates. Twin pairs with
start above 3 are disjoint because one of $p,p+2,p+4$ is a multiple of
3. In each such pair replace the prime weights $(\log p,\log(p+2))$
by $(2\log p,0)$ or $(0,2\log(p+2))$, independently with equal probabilities.
Keep all other von Mangoldt weights, including the proper powers, unchanged.
After the perfect-power filter the modified prime support has no late twins.

For a fixed prefix $N\ge3$ and one residue class, the change is a signed
sum of at most $N$ independent terms, each coefficient of magnitude
$\le2\log N$. This remains true for a pair straddling $N$. From
$\cosh v\le\exp(v^2/2)$ and the exponential Markov inequality, the
probability that the change has magnitude above $t$ is at most
$2\exp(-t^2/(8N\log^2 N))$. At $t=8\sqrt N(\log N)^{3/2}$ the bound
is $2N^{-8}$. There are at most $N^2$ classes over all moduli $q\le N$.
The union bound over all $N\ge3$ costs at most $\sum 2N^{-6}<1$.
For $q>N$ at most one term occurs. Consequently one deterministic
weighting has the stated perturbation bound simultaneously for all these
progressions, leaving estimates of order $\sqrt N\log^2(2qN)$ intact.

This tests the information in one-point error bounds. The altered
weights are not the von Mangoldt function and need not obey the
Dirichlet explicit formula. This comparison does not decide whether
the full RH and GRH hypotheses imply twin infinitude.
