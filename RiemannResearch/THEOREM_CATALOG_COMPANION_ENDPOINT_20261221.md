# Multiplicity from the companion at one and all positive gaps

Theorem catalog supplement, 21 December 2026.

[CompanionEndpoint.lean](Analysis/CompanionEndpoint.lean) and
[FullPositiveGap.lean](Analysis/FullPositiveGap.lean) connect two of the
Compact Orbit source statements with the
[vertical-window test](THEOREM_CATALOG_VERTICAL_WINDOWS_20261221.md).
All zeros here are nontrivial. Each declaration is under
`RiemannResearch.Analysis` in the namespace of its file.

## The endpoint

Let $C$ be exactly the genus-one companion of
[SquarefreeXiCompanion](Analysis/SquarefreeXiCompanion.lean),
with no additional exponential factor. The product includes distinct
complex locations with both signs of the ordinate. Set

$$
B=2+\gamma_{\rm E}-\log(4\pi),\qquad
w_\rho=\Re\frac{1}{\rho(1-\rho)}.
$$

Here $B$ is the all-sign constant from
[ActualZeroReciprocalConstant](Analysis/ActualZeroReciprocalConstant.lean).
For the conventional half-sum see also [Brent, *A sum over non-trivial
zeros of the Riemann zeta-function*](https://maths-people.anu.edu.au/~brent/pd/Brent-NTDU9.pdf#page=4).
The local result in
[ReciprocalLogDerivOrder](Analysis/ReciprocalLogDerivOrder.lean)
gives $R'(\rho)=1/m_\rho$ for $R=(\zeta'/\zeta)^{-1}$.

Write $E_1(z)=(1-z)e^z$. The involution $\rho\mapsto 1-\rho$
permutes the distinct locations. At $s=1$ it gives

$$
E_1(1/\rho)E_1(1/(1-\rho))=\exp\!\left(\frac1{\rho(1-\rho)}\right).
$$

Multiplying the full product by its reindexing squares it. Taking norms
and using absolute convergence gives `log_norm_companion`. Subtracting
from the weighted identity gives `deficit_slope`,

$$
\begin{aligned}
2\log |C(1)| &= \sum_{\rho\ \mathrm{distinct}} w_\rho,\\
B-2\log |C(1)| &= \sum_{\rho\ \mathrm{distinct}} (m_\rho-1) w_\rho
=\sum_{\rho\ \mathrm{distinct}} \left(\frac1{R'(\rho)}-1\right) w_\rho.
\end{aligned}
$$

Every weight is positive since $\Re(\rho(1-\rho))=\beta(1-\beta)+\gamma^2>0$.
There is no cancellation of excess multiplicity. Hence `simple_iff_norm`
proves **without RH**

$$
\text{every zero is simple}\quad\Longleftrightarrow\quad
|C(1)|=e^{B/2}=\frac{e^{1+\gamma_{\rm E}/2}}{2\sqrt\pi}.
$$

Wolfram Language independently estimated the right side as
$1.02336448001659955679\ldots$. Lean uses the exact expression.
Changing the product normalization by $e^{a s}$ changes the modulus at
one by $e^{\Re a}$ and can invalidate this test.

## Finite witnesses

Under RH, $w_\rho=1/(1/4+\gamma^2)$. A multiple zero at positive
height at most $T$ and its conjugate cost at least
$2/(1/4+T^2)$ in the all-sign deficit (`deficit_of_multiple`).
Thus any **finite set of distinct certified locations** $S$ satisfying

$$
\sum_{\rho\in S}w_\rho>B-\frac{2}{1/4+T^2}
$$

certifies simplicity through $T$ (`finite_test`). There is no requirement
to know the multiplicities or to list every zero through $T$. It may be
necessary to include locations well above $T$. The inequality is a
sufficient test at any given height. Existence of such a finite set for
every $T$ is equivalent to global simplicity under RH
(`finite_tests_iff`), by convergence of the full distinct sum.

## The correction at the full range of positive gaps

Write $N=N(T)$ for the number of positive copies through $T$ and
$D$ for the number of distinct ordinates. For each ordinate $a$, let
$m_a$ count all copies at that height and $e_a=m_a-1$. Then
$E=\sum_a e_a=N-D$. Without RH, different complex locations can share
an ordinate. By `extra_slopes`, $e_a$ equals the sum of the inverse slopes
over that ordinate minus one.

For $T>1$, choose $q_T=T\log T/(2\pi)$ as both the gap cutoff and the
normalizer in the repository's
[positive-gap correction](Analysis/MicroscopicPositiveGapProjection.lean).
The normalized gap is $(b-a)\log T/(2\pi)$. Every $a<b$ in the support
qualifies exactly once. Let $G(T)$ be the occurrence mass minus the
distinct-ordinate mass at this cutoff. Then `correction_exact` gives

$$
q_T G(T)
=\sum_{a<b}(m_a m_b-1)
=(D-1)E+\sum_{a<b}e_a e_b .
$$

The second term is retained in full. It is nonnegative. If $E\ge1$
and $D\ge2$, then
$(D-1)E-(N-2)=(D-2)(E-1)\ge0$. Thus a single double zero, with
all other ordinates singletons, attains the lower bound $N-2$ exactly.
A fixed microscopic cutoff can miss that same zero if it has no nearby
neighbor.

More generally, for $D\ge k+1$ and $E\ge k$, the identity gives

$$
k(N-k-1)\le q_T G(T)\le EN.
$$

The lower estimate uses $(D-k-1)(E-k)\ge0$, and the upper estimate
uses $\sum_{a<b} e_a e_b\le E^2$. The Lean proof uses the repository's
[Riemann–von Mangoldt normalization](Analysis/ActualZeroCountNormalization.lean)
$N/q_T\to1$, monotonicity of $E$, and growth of $D$.

* `finite_limit` gives $G(T)\to k$ if the excess stabilizes at $k$.
* `infinite_limit` gives $G(T)\to+\infty$ if the excess is unbounded.
* `frequently_below_one` gives RH and simplicity together if and only if
  some **fixed** $c<1$ satisfies $G(T)<c$ for arbitrarily large $T$.
  A moving bound tending to one does not supply this fixed margin.
* `one_width_iff` connects that condition to the unbounded vertical-window
  criterion. Under RH, `norm_iff_gaps` identifies it with the endpoint
  equality above.

**Open.** No estimate here proves the endpoint equality or the fixed
margin for the actual zeros. The simple zeros of $C$ and of the local
reciprocal derivative permit a nonzero deficit. A positive-density bound
for simple zeros also permits one isolated multiple zero.
