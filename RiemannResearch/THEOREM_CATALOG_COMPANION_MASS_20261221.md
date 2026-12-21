# How close does the distinct-zero sum have to be?

This continues the [companion lower bounds](THEOREM_CATALOG_COMPANION_LOWER_20261221.md). **The requested cofinal estimate is open.** The theorems here verify a finite range, determine the boundary coefficient and identify what a success at that boundary would say about multiplicity.

Assume RH. Let $\gamma$ run over the distinct ordinates of nontrivial zeta zeros of both signs, with multiplicity $m_\gamma$ used only where indicated. Put

$$
q=q_n=2n+\tfrac32,\qquad
w_q(y)=\frac{q^2}{q^2+y^2},\qquad
P(q)=\frac q2\log\frac{q}{2\pi}.
$$

The companion counts each location once. The full sum comes from the logarithmic derivative of the completed xi function.

$$
M(q)=\sum_\gamma w_q(\gamma),\qquad
F(q)=q\,\Re\frac{\xi'}{\xi}(q+\tfrac12)=\sum_\gamma m_\gamma w_q(\gamma).
$$

The [exact gap identity](Analysis/CompanionPoisson.lean) is

$$
G(q)=F(q)-M(q)=2\sum_{\gamma>0}(m_\gamma-1)w_q(\gamma).
$$

## The requested inequality on a finite range

[CompanionFiniteRange](Analysis/CompanionFiniteRange.lean) proves the following statements.

* `initial_nodes` gives $M(q)\ge P(q)-1/4+1/q$ for $0\le n\le3$ under RH, using two certified distinct positive ordinates and their conjugates.
* `gap_scaling` gives $q^2 G(r)\le r^2 G(q)$ for $1/2\le q\le r$. Each summand after division by the squared scale is decreasing. Thus $G(q)\le q^2\Delta$, where $\Delta=4G(1/2)=2\log(L/|C(1)|)$, $L=\exp(1+\gamma_E/2)/(2\sqrt\pi)$.
* `lower_with_error` and `test_of_budget` give $M(q)\ge P(q)+7/4-1/(2q)-\Delta q^2$ for $n\ge4$. The desired bound follows if $\Delta q^2+3/(2q)\le 2$.
* `published_nodes` gives the desired inequality for **every** $0\le n\le425805$, ending at $q=851611.5$. It uses RH and two explicit inputs in [CompanionCountBound](Analysis/CompanionCountBound.lean). [Platt and Trudgian](https://doi.org/10.1112/blms.12460) report simplicity through $3\cdot10^{12}$ and [Bellotti and Wong, Theorem 1.1, second estimate](https://arxiv.org/pdf/2412.15470v2#page=1) control the counting error. Their proofs are external to this Lean deduction.

The inputs yield $\Delta\le2\cdot1378846/10^{18}$. Wolfram puts the large root of the sufficient inequality at $851612.30306664\ldots$ for that upper estimate. Lean uses rational inequalities on two subintervals. The next node is outside this sufficient range. Its truth remains undecided by this calculation.

## All sufficiently large nodes

[CompanionAsymptoticLower](Analysis/CompanionAsymptoticLower.lean), `fraction_lt` and `eventual_lower`, give under RH

$$
M(q)\ \ge\ \frac{83625035183970582286}{10^{20}}P(q)+\frac75
\qquad(n\ \text{sufficiently large}).
$$

This is a rational evaluation of the existing [Alpöge–Furman Theorem D](https://arxiv.org/abs/2608.13637) coefficient, transferred by [CompanionProportion](Analysis/CompanionProportion.lean). For $x=1/\sqrt2$, degree-bounded sine and cosine sums with certified remainders put the indicated fraction below $5/4-x\cot(x)/2$. The loss from coefficient one still grows with $q$.

The conditional theorem `external_lower` permits the same additive $7/5$ with any $0.83\le c<34302470793/40000000000$ multiplying $P(q)$, given the cumulative distinct proportion reported by [Sofia de la Cerda, December 20](https://www.riemannzeta.fun/submissions/distinct-shared-gram-k24-r146-v2). That input remains explicit. It is not needed elsewhere.

## The sharp margin

[CompanionExpansion](Analysis/CompanionExpansion.lean), `full_cubic`, proves for every $n\ge4$

$$
F(q)=P(q)+\frac74+\frac{1}{48q}+\frac{9}{16q^2}+R(q),
\qquad |R(q)|\le\frac{12}{q^3}.
$$

The estimate for the logarithmic derivative itself requires no zero-location hypothesis. At $s=q+1/2=2(n+1)$ the exact reading is

$$
F(q)=q\left(\frac1s+\frac1{s-1}+
  \frac{H_n-\gamma_E}2-\frac{\log \pi}2-
  \sum_{j\ge1}\frac{\Lambda(j)}{j^s}\right).
$$

Wolfram suggested the coefficients by expanding the nonprime part. Lean bounds the prime contribution using $s^4\sum_{j\ge1}\Lambda(j)j^{-s}\le10$ for integral $s\ge10$. The proof starts with the existing estimate at ten and uses $(s+1)^4\le 2s^4$ term by term. Digamma Bernoulli bounds and the third-order log polynomial control the remaining error.

[CompanionCriticalScale](Analysis/CompanionCriticalScale.lean) defines

$$
S(q)=q^2\left(M(q)-P(q)+\frac14-\frac1{48q}\right).
$$

Then `score_estimate` gives $S(q)=q^2(2-G(q))+9/16+q^2R(q)$. A multiple zero at positive height $y$ forces $G(q)\ge2q^2/(q^2+y^2)$. Consequently

$$
S(q)<2y^2+\frac9{16}+\frac{12}{q}.
$$

This is `sharp_multiple`. In particular a single success at the original margin gives simplicity throughout the closed range

$$
0<y,\qquad y^2\le\frac{47q}{96}-\frac9{32}-\frac6q.
$$

The new `sharp_cutoff` improves the earlier $y^2\le q/4$ at large $q$. It does not extend the Platt–Trudgian verification record.

If all zeros are simple, $G(q)=0$ and $S(q)\ge q^2$ at every node with $n\ge4$. Thus `simple_iff_score` identifies simplicity with **unboundedness above** of $S(q_n)$. Equivalently, by `simple_iff_margin`, for each fixed $c>1/48$,

$$
\text{all nontrivial zeros simple}\iff
M(q_n)\ge P(q_n)-\frac14+\frac c{q_n}
\quad\text{for arbitrarily large }n.
$$

In particular $c=1/47$ suffices for the original $c=1$ question. The two subsequences need not be specified in advance.

## What happens exactly at the boundary?

[CompanionExcessBudget](Analysis/CompanionExcessBudget.lean), `budget_iff`, proves for every integer $k\ge0$

$$
\sum_{\gamma>0}(m_\gamma-1)\le k
\iff
M(q_n)\ge P(q_n)+\frac74-2k+\frac1{48q_n}
\quad\text{for arbitrarily large }n.
$$

The left side means that every finite subsum is at most $k$. There is no assumption that finitely many exceptions exist. If the budget holds, $G(q)\le2k$ and the positive $9/(16q^2)$ exceeds the possible negative remainder for $q\ge24$. Conversely, for a finite set $A$ of positive ordinates put $e_\gamma=m_\gamma-1$. The lemma `finite_cost` gives

$$
q^2\left(2\sum_{\gamma\in A}e_\gamma-G(q)\right)
\le2\sum_{\gamma\in A} e_\gamma\gamma^2.
$$

If the finite set has $k+1$ or more extra copies, the proposed lower bound forces the left side to grow without bound on the successful nodes.

At $k=1$, `critical_iff_one` shows that $c=1/48$ permits one double conjugate pair. If a positive multiple zero at $y$ exists in this case, `read_exception` proves it is double, all other positive zeros are simple and $G(q)=2q^2/(q^2+y^2)$. It also proves the quantitative reconstruction

$$
\left| S(q)-\left(\frac9{16}+2y^2-\frac{2y^4}{q^2+y^2}\right)\right|
\le\frac{12}{q}.
$$

Thus the limit of $S$ would give $y^2=(\lim S-9/16)/2$.

**Open analytic step.** Prove that $S(q_n)$ is unbounded above for the actual distinct zeros. The finite estimate and the proportional lower bound do not supply this. GRH and ERH were not needed for the deductions. No simplicity, pair correlation conjecture or GUE assumption enters the unrestricted estimates.
