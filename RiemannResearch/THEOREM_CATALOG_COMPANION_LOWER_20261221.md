# Companion lower bounds and simplicity

This supplement continues [the endpoint identity](THEOREM_CATALOG_COMPANION_ENDPOINT_20261221.md). The lower bound with zero error remains open. The results below use the canonical genus-one product $C$ with one factor per distinct nontrivial zero and the normalization of [SquarefreeXiCompanion](Analysis/SquarefreeXiCompanion.lean). Write

$$
L=\frac{\exp(1+\gamma_E/2)}{2\sqrt\pi},\qquad
D=\log\frac{L}{|C(1)|}.
$$

## Exact identity and a bound under RH

[CompanionLower](Analysis/CompanionLower.lean) proves `norm_identity` and `lower_iff_simple` without any zero-location hypothesis. We have $|C(1)|=L\exp(-D)$, where $2D$ is the nonnegative deficit of [CompanionEndpoint](Analysis/CompanionEndpoint.lean). Consequently $|C(1)|\ge L$ is equivalent to simplicity of every nontrivial zeta zero.

Under RH write $\rho=1/2+i\gamma$ and $m_\gamma=\operatorname{ord}_\rho\zeta$. Summing once per distinct positive ordinate gives

$$
\log |C(1)|=\sum_{\gamma>0}\frac1{1/4+\gamma^2},
\qquad
D=\sum_{\gamma>0}\frac{m_\gamma-1}{1/4+\gamma^2}.
$$

These are `log_sum_positive` and `loss_sum_positive`. Keeping two certified distinct ordinates with upper bounds $359/25$ and $221/10$ proves

$$
|C(1)|>\exp\!\left(\frac{86889950}{12611068517}\right)
\approx 1.0069137657400471.
$$

The Lean theorem `norm_lower` uses RH alone. No GRH, ERH or numerical zero table is required.

## A small explicit error with two external inputs

[CompanionCountBound](Analysis/CompanionCountBound.lean) proves `published_lower` with RH and two explicit hypotheses.

* `PlattTrudgianInput` is the finite critical-line and simplicity verification through $H=3\cdot10^{12}$ reported by [Platt and Trudgian, Bull. Lond. Math. Soc. 53 (2021)](https://doi.org/10.1112/blms.12460). The published abstract states simplicity.
* `BellottiWongInput` is the second estimate of [Bellotti and Wong, Theorem 1.1](https://arxiv.org/pdf/2412.15470v2#page=1), restricted to $t\ge H$. For the inclusive count with multiplicity, it bounds the absolute error from $\frac{t}{2\pi}(\log(t/(2\pi))-1)$ by $E(t)=0.112\log t+0.12567\log\log t+3.77417$.

Lean checks the deduction from those inputs. Their proofs are external. The jump of $N$ at $\gamma>H$ is at most $2E(\gamma)$ by comparison with its left limit. Integer rounding gives $m_\gamma\le14$ through $H_1=6\cdot10^{12}$ and $m_\gamma\le15$ through $H_2=2^{48}$. We keep the first copy at each location. This bounds the fractions $(m_\gamma-1)/m_\gamma$ by $13/14$, $14/15$, and $1$ on the successive ranges. With [the reciprocal-square tail estimate](Analysis/ZeroCountReciprocalSquareTail.lean)

$$
U(t)=\frac{\log(t/(2\pi))+1}{2\pi t}+\frac{2\log t+1/2}{t^2},
$$

the result of `deficit_of_counts` and `tail_bounds` is

$$
0\le D\le \frac{13}{14}U(H)+\frac1{210}U(H_1)+\frac1{15}U(H_2)
<\frac{1378846}{10^{18}}.
$$

Hence $L\exp(-1378846/10^{18})<|C(1)|\le L$. Wolfram independently evaluates the endpoints as approximately $1.02336448001518849478$ and $1.02336448001659955680$. The proofs use rational bounds. One hypothetical double zero at positive height $10^{13}$ contributes only about $10^{-26}$ to $D$, including its conjugate. A fixed positive error leaves this possibility open.

## A test at growing scale

[CompanionPoisson](Analysis/CompanionPoisson.lean) uses RH. For $q\ge1/2$, sum over the distinct zeros of **both** signs and set

$$
w_q(\gamma)=\frac{q^2}{q^2+\gamma^2},\qquad
M(q)=\sum_\gamma w_q(\gamma),\qquad
F(q)=q\,\Re\frac{\xi'}{\xi}(q+1/2).
$$

The identities `full_sum`, `miss_sum` and `endpoint` give

$$
F(q)=\sum_\gamma m_\gamma w_q(\gamma),\qquad
G(q)=F(q)-M(q)=\sum_\gamma(m_\gamma-1)w_q(\gamma),\qquad
G(1/2)=D/2.
$$

The gap $G$ is nondecreasing. Thus $L\exp(-2G(q))\le |C(1)|$. More importantly, any multiple zero at height $y>0$ costs at least $2q^2/(q^2+y^2)$ in $G(q)$. The factor two comes from conjugation. It follows that $q^2(2-G(q))\le 2y^2$ for every $q\ge1/2$. Conversely simplicity makes $G$ identically zero. This proves `lower_iff_unbounded` and provides a finite exclusion test at any single scale.

[CompanionMainTerm](Analysis/CompanionMainTerm.lean) evaluates the term with multiplicities at $q=q_n=2n+3/2$ for integers $n\ge4$. With $P(q)=\tfrac q2\log(q/(2\pi))$, `full_estimate` proves

$$
\left|F(q)-P(q)-\frac74\right|\le\frac1{2q}.
$$

Indeed, for $s=q+1/2=2(n+1)$ the exact expression for $F(q)/q$ is

$$
\frac1s+\frac1{s-1}+\frac{H_n-\gamma_E}2-\frac{\log\pi}2
-\sum_{k\ge 1}\frac{\Lambda(k)}{k^s}.
$$

The proof uses Bernoulli bounds for the digamma function and $s^2\sum_k\Lambda(k)k^{-s}\le1/10$ for integral $s\ge10$. The pole terms, logarithmic shift and digamma correction yield the constant $7/4$.

Combining these estimates gives `lower_iff_smooth` under RH.

$$
|C(1)|\ge L
\iff
M(q_n)\ge P(q_n)-\frac14+\frac1{q_n}
\quad\text{for arbitrarily large }n.
$$

At one successful node $q$, the upper bound for $F$ gives $q^2(2-G(q))\ge q/2$. Using the exact denominator in the cost strengthens this to $4y^2>q$ for any multiple zero. The theorem `simple_through` certifies the closed range $0<y\le\sqrt q/2$. Arbitrarily large successful nodes exclude every fixed exception. The margin $1/q$ matters because a single extra conjugate pair has cost approaching two from below.

## Progress on the distinct side

[CompanionProportion](Analysis/CompanionProportion.lean) transfers counts to the same kernel. Under RH, if $c\ge0$, $B\ge0$ and $cN(T)-N_{\rm dist}(T)\le B$ at every height, then `mass_of_count` gives

$$
cF(q)\le M(q)+2B.
$$

For finite truncations, every nonempty positive superlevel set of $w_q$ on positive ordinates is an initial segment. Summing the initial-segment inequalities with nonnegative differences of weights gives the claim on that truncation. Summability and conjugation give the all-sign estimate. A cumulative lower proportion $d$ gives $M(q_n)\ge c F(q_n)$ eventually for each $0\le c<d$ by absorbing the bounded initial segment.

The imported [Alpöge–Furman Theorem D](https://arxiv.org/abs/2608.13637) supplies $d=$ `ThmD.GD 1` in `proved_proportion`. In particular `five_sixths` gives $M(q_n)\ge(5/6)P(q_n)$ eventually under RH alone. Any stronger cumulative proportion can be supplied to `mass_of_proportion` with its own hypotheses.

**Remaining problem.** The relative estimate permits a loss growing like $q\log q$. Even a relative error tending to zero can hide a single extra conjugate pair. It remains to prove the one-sided additive estimate on the distinct sum at unbounded nodes. None of the deductions here assume simplicity, pair correlation or GUE.
