# A single real prime inequality on arbitrarily long runs

**Paper theorem · 12 December 2026.** This criterion uses one finite prime sum per index, one sign and a predetermined list of centers. There is no determinant and no moving choice of frequency in the statement. The proof of the criterion does not prove the required sign on long runs.

**Formal update.** [`prime_runs_iff_RH`](Analysis/RunPrimeCriterion.lean) proves the long-run equivalence through [a separate fixed-slope contour](PRIME_RUNS_FIXED_CONTOUR.md). The proof needs no uniform error over all slopes. The stronger eventual statement and the character extension in this note use the paper argument below. The [marked edge](PRIME_RUNS_MARKED_EDGE.md) reads the same closed-strip threshold.

## Statement

Write $v_2(m)$ for the exponent of 2 in a positive integer $m$. For $n=1,2,\ldots$ put
$$
 v=v_2(n),\qquad j=4+v_2(v+1),\qquad
 H=n\left(1+\frac{\sqrt2}{v+2}\right),\qquad W=H/j.
$$
Define
$$
 P_n=\frac1{\sqrt{\pi W}}\sum_{p\le e^{2H}}(\log p)
                  e^{-(\log p-H)^2/W},\qquad E_n=e^{H+W/4}.
$$

**RH is equivalent to the existence of arbitrarily long intervals of consecutive positive integers on which**
$$
 \boxed{P_n\le E_n.}
$$
On RH the inequality holds strictly for all large $n$. Otherwise every sufficiently late interval of some fixed finite length contains a strict violation. The length may depend on the zeros. The centers satisfy $n<H<2n$, so there are only $O(\log X)$ tests with $e^H\le X$. Consecutive refers to the indices, since the centers need not be monotone.

## Why the construction works

Write
$$
 B_n=(E_n-P_n)e^{-H/2-W/16},\quad
 \lambda_j(\rho)=\rho-1/2+(\rho^2-1/4)/(4j),\quad
 D=\sup_{\rho}|\Re\rho-1/2|.
$$
The signed multiset here contains all nontrivial zeta zeros with analytic multiplicity. Since $W\to\infty$ and $H/W\ge4$, the [Gaussian contour estimate](HeatPrimeTest.md) in the notation of [the two-scale calculation](FourPrimeReadings.md) gives
$$
 B_n=\tfrac12+\sum_\rho e^{H\lambda_j(\rho)}+o(1).
$$
Indeed $j\le4+\log_2(1+\log_2 n)$, so the bandwidth tends to infinity even when the selected slope increases. The pole is removed in $E_n-P_n$. The constant $1/2$ comes from the omitted squares. On RH the absolute zero sum is bounded by $\sum_\rho e^{-W\gamma^2/4}\to0$ by Gaussian summability and absence of a central zero. This proves the easy direction.

Suppose $D>0$. Fix a sufficiently large integer $j$ so that
$$
 d_j=\max_\rho\Re\lambda_j(\rho)>0.
$$
This maximum exists because of the negative quadratic ordinate term, and $d_j\to D$ by testing each fixed right-hand zero and using $d_j\le D+3/(16j)$. Only finitely many distinct zeros attain $d_j$. Their frequencies $\omega=\Im\lambda_j(\rho)=\gamma(1+\beta/(2j))$ are nonzero. Group identical frequencies with total multiplicities $m_\omega$. Conjugation makes the resulting sum real. Along the indices with this fixed $j$,
$$
 e^{-H d_j}B_n=S(H)+o(1),\qquad S(H)=\sum_\omega m_\omega e^{i\omega H}.
$$
For the remaining zeros, dominated convergence applies to the absolute values $e^{H(\Re\lambda_j-d_j)}$, dominated for $H\ge1$ by the summable family at $H=1$. There is no assumption on spacing as $j$ varies.

**Choosing a progression.** Every fixed $j\ge4$ occurs at infinitely many distinct $v$, namely $v+1=2^{j-4}(2a+1)$, $a\ge0$. For such a fixed $v$ the indices are $n=2^v(2r+1)$, $r\ge0$, and
$$
 H=s_v(r+1/2),\qquad s_v=2^{v+1}\left(1+\frac{\sqrt2}{v+2}\right).
$$
The ratio of any two distinct strides is irrational. Otherwise comparing the coefficients of $1$ and $\sqrt2$ after removing the powers of two forces the two indices to agree. For any fixed nonzero $\xi$, at most one stride can have $s_v\xi\in2\pi\mathbb Z$. Discard those finitely many $v$ forbidden by the frequencies and their nonzero differences. Fix any remaining $v$. This selection is used only in the proof. All indices occur in the arithmetic test.

**Forcing both signs.** Let $S_r=S(s_v(r+1/2))$. Over any $M$ consecutive values of $r$, the finite geometric sum gives
$$
 \operatorname{avg} S_r=O_{j,v}(M^{-1}),\qquad
 \operatorname{avg} S_r^2=\operatorname{avg}|S_r|^2
     =\sum_\omega m_\omega^2+O_{j,v}(M^{-1}).
$$
Both estimates are independent of the starting index. Put $A=\sum m_\omega$ and $C=\sum m_\omega^2$. Since $|S_r|\le A$, the average of $|S_r|$ is at least $C/(2A)$ once $M$ is large. Taking $M$ so that also $|\operatorname{avg} S_r|\le C/(4A)$, the averages of both positive and negative parts are at least $C/(8A)$. Thus every such block contains values of both signs with magnitude at least $C/(8A)$.

Fix this $M$. Every sufficiently late interval of $2^{v+1}M$ consecutive integers contains $M$ of the selected progression indices. At one of them $B_n\le-[C/(16A)] e^{H d_j}$, and at another $B_n\ge[C/(16A)] e^{H d_j}$. This proves the claim. The bounded-gap conclusion allows no sequence of growing intervals on which the fraction of violations goes to zero.

## Exact recovery on arbitrary moving intervals

For either sign separately and any sequence of finite integer intervals $I$ whose lengths tend to infinity,
$$
 \lim_{|I|\to\infty}\ \max_{n\in I}
     \frac{\log(1+[\pm B_n]_+)}{H_n}=D
$$
**provided $\min I\to\infty$**, where $H_n$ is the center above. For the lower bound first fix $j$ as above and use the bounded-gap conclusion. Then let $j\to\infty$. For the upper bound every zero has $|\gamma|>1$, so $\Re(\rho^2-1/4)\le-\gamma^2/4$. The entire absolute sum is at most $e^{HD}\sum_\rho e^{-W\gamma^2/16}=O(e^{HD})$ for $W\ge1$. Nonnegativity suffices for the lower bound when $D=0$.

**Closed strips.** For each $b\ge0$, all nontrivial zeta zeros lie in $|\beta-1/2|\le b$ exactly when $B_n\ge-e^{bH}$ on arbitrarily long runs. The other one-sided bound $B_n\le e^{bH}$ gives the same equivalence. Indeed at $D\le b$ with $b>0$ the preceding summable Gaussian estimate gives $e^{-bH}B_n\to0$, even at the boundary. At $D=b=0$ use $B_n\to1/2$. If $D>b$, fix $j$ with $d_j>b$ and apply both sign estimates on its selected progression.

**A version without logarithms of sums.** Write $V_n$ for the indicator of $P_n>E_n$. Then
$$
 \mathrm{RH}\quad\Longleftrightarrow\quad
 \liminf_{M\to\infty}\ \inf_{a\ge0}\ \frac1M\sum_{a<n\le a+M} V_n=0
$$
where $a$ and $M$ are integers. Indeed off the line every block of one fixed length in the tail incurs a violation. Partition any interval into such blocks, losing at most a fixed prefix and one final block. Conversely on RH every sufficiently late interval has zero violations.

## Fixed primitive characters

For a primitive nonprincipal $\chi$ replace $\log p$ by $(\Re\chi(p))\log p$ in $P_n$, and set $E_n=0$. The same construction gives criticality of this character exactly when $B_n\le\log(2+n)$ on arbitrarily long runs. Indeed the signed multiset is now the union for $\chi$ and $\bar\chi$ with half weights, and the square remainder is bounded. On criticality a central zero contributes only a fixed constant. Off the line a leading real zero contributes a positive constant to the normalized sum, so the positive-part conclusion still holds. More explicitly, discard resonances for nonzero frequencies and nonzero differences. If the constant coefficient is positive, the uniformly converging block mean alone yields a positive peak. Otherwise the mean-square proof applies. This uses no assertion about zeta criticality.

## Next step

The open estimate concerns prime sums only. For each fixed length $M$, find a starting index with $P_n\le E_n$ simultaneously on those $M$ consecutive indices. The number of indices needed in the contrary direction is allowed to depend on the hypothetical off-line zero. A single successful index at each scale does not settle this. The analytic continuation, Gaussian remainder and progression argument here are paper proofs. The [finite-power Lean modules](THEOREM_CATALOG_TILT_DENSITY_20261212.md) address a different sampling schedule.
