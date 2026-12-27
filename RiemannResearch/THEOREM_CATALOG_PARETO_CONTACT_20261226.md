# The sharp half bound for the Pareto multiplicity flag

**Conditional research reduction.** This entry continues the
[Pareto multiplicity catalog](THEOREM_CATALOG_PARETO_MULTIPLICITY_20261226.md).
It treats the approximation problem posed by the user. The operators act
on the real Pareto space `ThresholdHilbert`. All references below are to
the modules in `RiemannResearch/Analysis`.

| Obligation | Status |
| --- | --- |
| Riemann hypothesis | Open, taken as a parameter |
| Ingham–Selberg count envelope | Available through `ingham_selberg_budget` under RH |
| Norm-continuous approximation with error at most one half | Constructed |
| Strict approximation at every height under RH | Open, equivalent to simplicity |
| Unbounded scaled margin at the origin under RH | Open, equivalent to the previous row |
| Simplicity of every nontrivial zero under RH | Open |

## From the Gram nullity to the jump

Use the inclusive cutoff $0<\Im \rho\le T$. Write $D(T)$ for its number
of distinct roots and $N(T)$ for the count with multiplicity. Write $P_n$
for projection onto the first $n$ physical Pareto coordinates. Under RH,

$$
 d(T)=\dim_{\mathbb C}\ker G_T=N(T)-D(T)
 =\sum_{0<\Im\rho\le T}(m_\rho-1),\qquad J(T)=P_{1+d(T)} .
$$

The sum is over distinct roots. `ParetoMultiplicityJumps` proves the exact
increment formula on $(s,t]$, right constancy on a neighborhood, and
left jump $m_\rho-1$ at a positive ordinate. RH identifies the root at
that ordinate uniquely. Let $M$ be the set of positive ordinates with
$m_\rho>1$. No minimum spacing is used.

## An operator with a fixed window

For any fixed $h>0$ take the Bochner integral in operator norm

$$
 F_h(T)=\frac1{2h}\int_{T-h}^{T+h}J(s)\,ds,\qquad
 E_h(T)=\|F_h(T)-J(T)\|.
$$

`SymmetricOperatorAverage.shift_identity` and the results in
`ParetoMultiplicityAverage` give

$$
 F_h(T)-F_h(S)=\frac1{2h}\int_S^T[J(u+h)-J(u-h)]\,du,
 \qquad \|F_h(T)-F_h(S)\|\le\frac{|T-S|}{2h}.
$$

The centered error has integrand
$(J(T-u)-J(T))+(J(T+u)-J(T))$ on $[0,h]$, with the same factor $1/(2h)$.
The two flag increments have orthogonal ranges for $u\ge0$. Their signed
sum has norm at most one by `ProjectionMidpoint.flag_three` in
`ParetoFlagMidpoint`. Thus
$E_h(T)\le1/2$. A central interval of constancy with radius $\delta\le h$
improves this to $(h-\delta)/(2h)$.

## Equality is forced

At $\gamma\in M$, write $P=J(\gamma-)$ and $Q=J(\gamma)$. For any
operator function $F$ continuous at $\gamma$ and within the closed
half bound everywhere, $A=F(\gamma)$ lies within $1/2$ of both $P$
and $Q$. For $x$ in the range of $Q-P$,

$$
 \|Ax-x/2\|^2+\|x\|^2/4
   =(\|(A-P)x\|^2+\|(A-Q)x\|^2)/2 .
$$

The right side is at most $\|x\|^2/4$. Hence $Ax=x/2$, both distances
are exactly $1/2$, and $\|A-A^2\|\ge1/4$. See `ProjectionMidpoint`
and `ParetoMultiplicity.forced_contact` in `ParetoMultiplicityContact`.
This covers nonsymmetric operators as well.

For the moving average, `ParetoMultiplicityStrict` gives strictness
almost everywhere and equality precisely on $M$. The stronger
`error_profile` in `ParetoMultiplicityErrorProfile` gives the exact
sublevel sets for $0\le\delta\le h$,

$$
 E_h(T)\le\frac{h-\delta}{2h}
 \quad\Longleftrightarrow\quad
 |\gamma-T|\ge\delta\quad(\gamma\in M).
$$

Indeed, at each jump $\|F_h(\gamma)-J(T)\|\ge1/2$, using separation
of distinct flags when necessary. The Lipschitz bound gives
$E_h(T)\ge(h-|\gamma-T|)/(2h)$. The reverse estimate uses the
central interval bound for every smaller radius, so endpoints are included.

## One observation point

Set $L(h)=h(1-2E_h(0))$. In `ParetoMultiplicityOrigin`, the alternatives
are exact for every $h>0$.

* If all zeros are simple then $L(h)=h$.
* Otherwise $M$ has a least element $\gamma_*$ and
  $L(h)=\min(h,\gamma_*)$. In particular $E_h(0)\to1/2$.

Thus a proof of $\sup_{h>0} L(h)=\infty$ would give simplicity. This is
a single-height estimate with a varying window. Strictness at zero for
each individual width is already guaranteed in either case.

## Conjugate charges and the density estimate

For the localized Mellin residual, let $S(2)$ be the limiting Cesàro
mean of $R_j\sin(R_j\log 2)$ and $\mathcal E$ the limiting Cesàro
mean of $R_j^2$. The latter is `QuadraticSelbergWindow.energy` by
`energy_limit`. Put

$$
 q_\rho=m_\rho(m_\rho-1)
 \frac{3-2\sqrt2\cos(\Im\rho\log2)}{1/4+(\Im\rho)^2},\qquad
 b(T)=\frac{47}{6}\log2
 \left(\frac{3-2\sqrt2}{1/4+T^2}\right)^2 .
$$

The Mellin expansion and the identity for the limiting Fourier
coefficient $c(\phi)$ are used via `QuadraticSelbergRigidity`.
In `ParetoMultiplicityParseval`, the terms from $\rho$ and $\bar\rho$
each contribute at least $q_\rho/2$ to $c(\Im\rho\log2)$. Coincident
frequencies contribute nonnegatively. Hence
$\mathcal E=\sum_\rho q_\rho c(\Im\rho\log2)$ dominates the sum of
$q_\rho^2$ over both signs. The existing `two_gap` bound and the
positive-height sum yield

$$
 S(2)\ge\frac{47}{48}\log2\,\mathcal E
 \ge \frac{47}{24}\log2\sum_{0<\Im\rho\le T}q_\rho^2
 \ge b(T)d(T).
$$

The last inequality uses $m^2(m-1)^2\ge4(m-1)$ for integer $m\ge1$.
Combining with Ingham–Selberg gives for $T\ge2$ and some $C>0$

$$
 d(T)\le \min\left\{S(2)/b(T),\ C\min(T\log T,T(\log T)^3)-D(T)\right\}.
$$

`ParetoMultiplicityCertified` proves $J(t)=P_1$ for all $t\le T$ when
$T\le 2583/100$ or $S(2)<b(T)$. The explicit interval uses the existing
vertical-window certificate. `ParetoMultiplicityDichotomy` places any
first contact above that interval and links its height to both bounds.

`ParetoMultiplicityBudgetLimit` proves $b(T)N(T)\to0$. If $S(2)>0$,
even $N(T)$ fits under both scalar majorants for all sufficiently large
$T$ after doubling the density constant. This describes the scope of
these inequalities alone. It does not show that multiple zeros exist
or that simplicity is logically independent of RH. No sign estimate
$S(2)\le0$ or unboundedness theorem for $L$ is claimed.
