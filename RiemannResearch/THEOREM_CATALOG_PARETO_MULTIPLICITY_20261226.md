# Pareto projections and zeta multiplicity

**Conditional research reduction.** The geometric construction and
the operator rank theorem hold without RH. The application to simplicity,
the Fourier criterion, and the Gram nullity interpretation use RH.
No Dirichlet or Dedekind zero hypothesis enters.

| Statement | Status |
| --- | --- |
| Riemann hypothesis | Open input to the zeta criteria |
| Ingham–Selberg envelope | Proved by `selberg_ingham_envelope` in `ActualSelbergOne.lean` |
| Continuous projection with the orders as ranks of its first corner at the zeros | Proved |
| Continuous projection with the orders as ranks of the entire ranges | Open, equivalent to simplicity under RH |
| Strict approximation within 1/2 or strict corner defect below 1/4 | Open, alternative criteria |
| Simplicity from RH and the inclusive density estimates | Open |

The application namespace is `RiemannResearch.Analysis.ParetoMultiplicity`.
The underlying operators are in `ParetoFlag`, `ProjectionRank`, and
`ProjectionDilation` under `RiemannResearch.Analysis`.

## The two ranks

Write $H$ for the real Pareto space `ThresholdHilbert`.
Let $P_n$ be `flag n`, the orthogonal projection onto the physical sites
$1,\ldots,n$. It has rank $n$, and $\|P_m-P_n\|=1$ for $m\ne n$.
For arbitrary continuous linear idempotents, distance less than one
makes each map injective on the other's range. The two inequalities of
cardinal dimensions give equality. Thus `ProjectionRank.constant_rank`
applies on every preconnected parameter space, including infinite rank.

Around each distinct nontrivial zero $\rho$, choose a radius $r_\rho\le1$
with $3r_\rho\le |\rho-\sigma|$ for every other such zero $\sigma$.
The tents $u_\rho(z)=\max(0,1-|z-\rho|/r_\rho)$ have disjoint positive
sets and locally finite supports. This uses only finiteness in bounded
height windows. In an active tent put $u=u_\rho(z)$, $m=m_\rho$,
$B=P_m-P_1$ and set

$$
 A=P_1+uB,\qquad C=\sqrt{u-u^2}\,B,\qquad
 \Pi=\begin{pmatrix}A&C\\ C&I-A\end{pmatrix}.
$$

Outside all positive sets use $A=P_1$ and $C=0$.
The identities $P_1 B=B P_1=0$ and $B^2=B$ give $A-A^2=C^2$ and $AC=CA$.
Theorems `continuous_lift`, `lift_idempotent` and `lift_symmetric` give a
norm-continuous orthogonal projection for the direct-sum inner product.
Lean uses the equivalent maximum norm on the product for continuity.

At each $\rho$, the two diagonal blocks are $P_m$ and $I-P_m$.
The first has rank $m$ by `corner_rank`. By `lift_infinite` the full
range always has infinite dimension. Hence constant rank of this
particular family concerns the full range only. In contrast,
`simple_of_family` applies to a family whose full rank is the prescribed
order. It uses the certified simple first zero as the reference point.

## Two sharp thresholds

By `error_identity`, $A-A^2=u(1-u)B$ in each tent, so the operator
norm of the defect is at most $1/4$. If $m_\rho>1$, the point
$z=\rho+i r_\rho/2$ has the same real part and attains that bound.
Under RH, `simple_iff_vertical_defect` proves

$$
 \text{Simple}\quad\Longleftrightarrow\quad
 \forall t\in\mathbb R,\quad
 \|A(1/2+it)-A(1/2+it)^2\|<1/4.
$$

Equality at even one point would defeat this criterion. The corner
equals $P_1$ throughout the plane in the simple case.

Let $G_T$ be the existing Pareto occurrence Gram matrix and
$d(T)=\dim_{\mathbb C}\ker G_T$. Use the common ambient space $H$
to form $J(T)=P_{1+d(T)}$. By `approximation_iff`, under RH simplicity
is equivalent to the existence of any norm-continuous operator function
$F(T)$ on the real line satisfying

$$
 \|F(T)-J(T)\|<1/2\qquad\text{for every }T.
$$

For $U$ near $T$, the distance from $F(U)$ to $J(T)$ stays below $1/2$.
Then $\|J(U)-J(T)\|<1$ and their ranks agree. Thus $d$ is locally
constant and $d(0)=0$. A common margin below $1/2$ is unnecessary.
The closed bound is always achieved by $F=I/2$ (`closed_half`).
If simplicity fails, `failure_witness` supplies a single positive zero
whose tent attains the quarter defect and from whose height onward
$\|J(T)-J(0)\|=1$ holds permanently.

## Density information and the Fourier obstruction

Write $D(T)$ for the number of distinct positive-height zeros in the
cutoff. Under RH, `lost_identity` and `boundary` give

$$
 d(T)=N(T)-D(T),\qquad
 N_{\ge}(\sigma,T)=\mathbf1_{\sigma\le1/2}\big(D(T)+d(T)\big).
$$

The proved Ingham–Selberg envelope in `ActualSelbergOne.lean` yields,
for one $C>0$ and every $T\ge2$,

$$
 D(T)+d(T)\le C\min(T\log T,T(\log T)^3).
$$

This bound controls the sum. It gives no separate estimate here
forcing $d(T)=0$.

For an occurrence $i$ of $\rho$ with $m=m_\rho$, the Gram kernel
projector has diagonal $p_i=1-1/m$. The theorem `charge_diag` gives
$q_\rho=m^2p_i w(\operatorname{Im}\rho)$, with $w$ the localized
Selberg multiplier. Theorem `diagonal_two` identifies this number with
the weighted radial limit of $a^2\zeta''(\rho+a)/\zeta(\rho+a)$ as
$a\downarrow0$, and proves

$$
 \frac{47}{48}(\log2)(q_\rho/2)^2
 \le S(2)\,\operatorname{aliasWeight}(\theta_\rho,\theta_\rho).
$$

By `family_iff_fourier` and `family_iff_germ`, existence of a
projection family with the prescribed range dimensions is equivalent under RH to vanishing of all
the residual Fourier coefficients, and also to right continuation of the
sine Dirichlet series at the endpoint $iQ$. No such continuation is assumed
or established here.
