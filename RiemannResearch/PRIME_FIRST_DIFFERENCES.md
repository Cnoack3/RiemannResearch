# How often can the prime reading rise?

Write $Y_n=(E_n-P_n)/R_n$ with the finite prime sum and scales of [the fixed contour test](PRIME_RUNS_FIXED_CONTOUR.md). Use $\Delta_n=Y_{n+1}-Y_n$. The [first-difference criterion](Analysis/RunFiniteDifference.lean) makes sparse rises above one equivalent to RH. The results below bound the number of rises unconditionally and give a second test on prescribed progressions. **RH remains open.**

## 1. An unconditional count

Let $C>0$ be fixed and put $q=2^{2^{199}-1}$. The [increment budget](Analysis/RunIncrementBudget.lean) proves

$$
\#\{a\le n<a+L:\Delta_n>C\}\le A_C+\left\lfloor\frac{L+1}{q}\right\rfloor+1.
$$

The prefix cost $A_C$ is independent of $a,L$. Beyond a finite prefix, even $|\Delta_n|\ge C$ requires $q\mid n$ or $q\mid n+1$. The proof gives no numerical starting index. The uniform asymptotic upper fraction $1/q$ is positive, however small. Establishing arbitrarily small fractions on selected intervals would settle RH.

The [even-grid zero window](Analysis/XiEvenGridZeroWindow.lean) proves the critical-line assertion through $H_0=1007/50$ within Lean. For each slope $4\le j\le 202$ the inequality $2j+3/4\le H_0^2$ makes every Gaussian mode decay. Thus $|Y_n-1/2|<C/2$ holds eventually for these slopes, with one tail index for the finite list. Larger slopes require $2^{199}\mid v_2(n)+1$ and hence $q\mid n$.

A direct union bound on the two endpoints would lose a factor of two. Instead charge each rise to $n$ if $Y_n<1/2-C/2$, and otherwise to $n+1$, where $Y_{n+1}>1/2+C/2$. Two rises selecting the same vertex would require it to be both low and high. This gives the count on the $L+1$ possible vertices.

## 2. Testing a fixed slope

Use the [increment spectrum](Analysis/RunIncrementSpectrum.lean). For $j\ge4$ set

$$
v_k=2^{j-4}(2k+3)-1,\qquad n_{k,r}=2^{v_k}(2r+1),\qquad 0\le k\le j.
$$

Each $v_k$ is positive. Each selected index has slope $j$, and the next has slope four. For $b\ge0$, let $S(j,b)$ mean that for **each** of these $j+1$ progressions, the fraction of $r$ satisfying
$$
\Delta_{n_{k,r}} > \exp(b H_{n_{k,r}})
$$
is arbitrarily small on arbitrarily late, arbitrarily long intervals of $r$. Equivalently there are arbitrarily long blocks with no such strict rise. The blocks may differ between progressions. The number of progressions is finite. The length requirement is unbounded.

For a nontrivial zero $\rho=\sigma+i\gamma$ with $0<\gamma\le2j$, write
$$
d_j(\rho)=\sigma-\tfrac12+\frac{\sigma^2-\gamma^2-1/4}{4j}.
$$
The fixed-slope result is the exact equivalence
$$
S(j,b)\quad\Longleftrightarrow\quad
d_j(\rho)<b\ \text{ for every such zero}.
$$

At fixed $v=v_k$, the comparison for slope $j$ and the limiting value $1/2$ at the next odd sample give $\Delta_n=-\operatorname{runTrace}(j,H_n)+o(1)$. In particular $e^{-bH_n}\Delta_n\to0$ whenever all rates are strictly smaller than $b$. A sufficient unconditional budget at every fixed slope is
$$
2j+3/4\le H_0^2+4jb.
$$

## 3. Why equality fails the test

Suppose the maximal rate $d$ at slope $j$ is at least $b$. Let $F(t)=\sum_{\rho}2m_\rho\cos(x_\rho t)$ be the wave of the $M$ distinct leaders with their analytic multiplicities, where $x_\rho=\gamma(1+\sigma/(2j))>0$. Take the largest frequency $\omega$. The [strict trough estimate](Analysis/RunTrough.lean) uses the nonnegative weight

$$
W(t)=(4\cos(\omega t)-3)^2=17-24\cos(\omega t)+8\cos(2\omega t).
$$

The product $W(t)(F(t)+4/3)$ has constant coefficient at most $68/3-24=-4/3$. The term at $\omega$ extracts at least one unit of multiplicity, and no leader has frequency $2\omega$. Only the nonzero frequencies in
$$
\{\omega,2\omega\}\ \cup\ \bigcup_\rho
\{x_\rho,x_\rho\pm\omega,x_\rho\pm2\omega\}
$$
can contribute other terms. For each such frequency, [stride uniqueness](Analysis/RunResonance.lean) excludes at most one valuation. On every remaining progression the sums of the nonconstant terms are bounded uniformly in block start and length. The negative constant then forces $F<-4/3$ somewhere in each sufficiently long block.

There are at most $5M+2$ excluded valuations. Since $d\ge0$, each leader has $\gamma^2<2j+3/4$. The [certified reciprocal sum](Analysis/ReciprocalHeightExclusion.lean) gives
$$
\frac{M}{2j+7/4}<\frac{231}{5000}.
$$
Consequently $5M+2\le j$ for integer $j\ge4$, using $M=0$ at $j=4$. At least one of the prescribed progressions survives. Along it $e^{-dH_n}\Delta_n=-F(H_n)+o(1)$. The strict margin leaves room for the error even if $d=b$. Upward violations then occur with bounded gaps in $r$, contradicting sparsity on that progression.

## 4. Returning to ordinary jumps from a single relaxed test

The theorem `SparseRises.rise_count` gives a quantitative implication without passing through RH. Suppose $S(j,1/j)$ holds at just one slope. For every $e\ge0$ with $102(3+e)\le101j$, the count in Section 1 holds with $q=2^{2^e-1}$, with a prefix depending on the slope and tolerance.

Indeed, if a mode had nonnegative rate at some $4\le i\le 3+e$, put $\delta=\sigma-1/2$ and $A=\gamma^2+1/4-\sigma^2$. That mode would have $\delta>0$, hence $\gamma\ge H_0$ and $A>404$. The same zero is included at $j$. The two rate inequalities give
$$
4i\delta\ge A,\qquad 4j\delta<A+4.
$$
Consequently $i\delta>101$ and $(j-i)\delta<1$, contradicting $i\le101(j-i)$. All lower slopes in the prefix therefore converge to the square correction. The injective counting argument applies to the original sequence, at every fixed $C>0$.

## 5. What remains

Taking $b=1/j$ gives $S(j,1/j)$ unconditionally for $4\le j\le204$. This follows from the budget $2j+3/4\le (1007/50)^2+4$. The first slope it misses is 205.

The Lean theorem `sparse_rises_iff_RH` says
$$
\mathrm{RH}\quad\Longleftrightarrow\quad
S(j,1/j)\ \text{for arbitrarily large }j.
$$
Indeed, any off-line zero, reflected to the right if necessary, has rate tending to a strictly positive number and eventually enters every cutoff. Under RH all mode rates are strictly negative. The more general strip theorem allows thresholds $\exp(b_j H_n)$ for $b_j\to b\ge0$ with $b_j\ge b$ eventually.

**Open arithmetic estimate.** For arbitrarily large $j$, show directly from the finite prime sums that each of the $j+1$ specified sequences has arbitrarily long blocks with $\Delta_n\le e^{H_n/j}$. Neither the fixed exceptional fraction nor extending the finite range by one slope implies this statement.
