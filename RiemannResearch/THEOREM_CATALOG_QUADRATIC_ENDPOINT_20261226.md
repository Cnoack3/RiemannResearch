# The prime-two response and the endpoint of the Mellin spectrum

All declarations below are in `RiemannResearch.Analysis.QuadraticSelbergWindow`.
The zeta-function results take `RiemannHypothesis` as an explicit argument.
**Conditional research reduction.** RH is the sole zeta hypothesis in
the endpoint dichotomy and Fourier comparisons. The argument uses no
Dirichlet GRH.

| Obligation | Status |
| --- | --- |
| Riemann hypothesis | Open, assumed throughout the zeta applications |
| $S(2)\le 0$, equivalently right continuation at $iQ$ under RH | Open |
| Power saving for the signed sum over primes | Open, alternative sufficient input |
| Simplicity through a prescribed height | Open input only to the low-window corollary |
| Simplicity of all nontrivial zeros from RH | Open |

## Normalization

Write $R_j$ for `residual j`, $q_\rho$ for `charge`, and $Q=\sum_\rho q_\rho$.
Each charge includes the multiplicity factor $m_\rho(m_\rho-1)$.
With $L=\log 2$ and $\theta_\rho=L\operatorname{Im}\rho$,
`mellin_expansion` gives $R_j=\sum_\rho q_\rho\cos(j\theta_\rho)+o(1)$.
The mean square $E$ and the logarithmic samples are

$$
 E=\lim_{M\to\infty}\frac{\sum_{j=0}^M R_j^2}{M+1},
 \qquad S(n)=\lim_{M\to\infty}\frac{\sum_{j=0}^M R_j\sin(R_j\log n)}{M+1}
 \quad(n\ge 1).
$$

The limits are `energy_limit` and `tendsto_sineLimit`. In a sum over primes,
the limit defining each $S(p)$ has already been taken.

## One probability law and the sign

`peak_frequency` gives a positive lower density of indices with $R_j>b$
for each $b<Q$. The lower bound can depend on $b$. The law in `edge_law`
is supported on $[-Q,Q]$, has positive mass above each $b<Q$, and satisfies

$$
 E=\int x^2\,d\mu,\qquad
 S(n)=\int x\sin(x\log n)\,d\mu.
$$

`totalCharge_lt_half` obtains $Q<1/2$ by bounding the multiplicities and
removing the first simple conjugate pair from the reciprocal sum.
`two_gap` and `two_gap_lower` give

$$
 LE-S(2)=\int (Lx^2-x\sin(Lx))\,d\mu,\qquad
 \frac{53}{320}L^3 E^2\le LE-S(2)\le\frac1{48}LE.
$$

Thus a repeated zero forces a strictly positive response. The upper
estimate from `two_le_charge_sq` is $S(2)\le LQ^2<L/4$. This does not
exclude a positive response. The one-sided criterion
`small_prime_iff_localized` applies to every integer from 2 through 535.

## Quantitative Mellin and Fourier rigidity

Write $c(\phi)$ for `coefficient` and $a(\phi)$ for
`aliasWeight φ φ`, the mean square of $\cos(j\phi)$.
The two reflected phase contributions in the alias weight are retained.
`fourier_coefficient_sq_le` and `coefficient_two` give

$$
 c(\phi)^2\le E a(\phi),\qquad
 \frac{47}{48} L c(\phi)^2\le S(2)a(\phi).
$$

The weighted radial limit of $u^2\zeta''(\rho+u)/\zeta(\rho+u)$ as
$u\downarrow0$ equals $q_\rho$. In `radial_two` the lower bound
$c(\theta_\rho)\ge q_\rho/2$ transfers the second inequality to this
Mellin measurement. In the opposite direction `two_of_coefficients`
shows $S(2)\le LQC$ whenever $c(\phi)\le C$ for all $\phi$.
`two_iff_all_coefficients` identifies vanishing of the full Fourier
spectrum with the prime-two sign under RH.

## Locating the singularity

Set $D(z)=\sum_{n\ge1}\Lambda(n)S(n)n^{-1-z}$ for $\Re z>0$.
`RightGerm D b` requires a function analytic at $ib$ agreeing with $D$
in a neighborhood on the right. The definition places no condition on
the formal value of the series at the boundary.

By `sine_series_separation` the singular term is
$P(z)=\int x^2/(z^2+x^2)\,d\mu$ on the right. The remainder is analytic
for $\Re z>-1/2$. If $Q>0$, the formula above the segment satisfies

$$
 1-P(iQ e^{-w})=\sum_{n\ge0}e^{2nw}\int(x/Q)^{2n}\,d\mu
 \quad(\Re w<0,\ \operatorname{Im}(iQe^{-w})>Q).
$$

`rightGerm_above` gives agreement above the segment by analytic uniqueness.
`edge_hasSum` proves the displayed expansion. A right germ at $iQ$ would,
by the positive Laplace continuation theorem, make this series summable
at some real $y>0$. Taking $b=Qe^{-y}$ in the moment bound of `edge_law`
gives a uniform strictly positive lower bound for each summand at $y$.
This is the contradiction in `no_rightGerm_of_moments`.

Consequently `endpoint_dichotomy` gives two alternatives under RH.

* All nontrivial zeros are simple, $Q=S(2)=0$, and $D$ is zero.
* There is a multiple nontrivial zero, $0<Q<1/2$, $S(2)>0$, and $D$
  has no right germ at $iQ$.

The series has a right germ at every $ib$ with $b>Q$.
`two_iff_germ` proves $S(2)\le0$ if and only if there is a right germ
at $iQ$. Establishing that germ from RH alone is unresolved.
No conclusion about every point inside the segment is needed.

## Two estimates with explicit hypotheses

For $K\ge17$, let $H_K$ denote the harmonic number and $A=2K-1/2$.
`charge_partition` retains the low contribution exactly and
`chargeTail_le` proves under RH

$$
 \sum_{|\operatorname{Im}\rho|>A}q_\rho
 \le B_K=6\left[
 (3H_K/4-13/10)\frac{H_{K-1}-8/5}{A}
 +\frac9{44}\frac{H_K-3/5}{K}\right].
$$

`two_le_of_low_simple` gives $S(2)\le LB_K^2$ **if** every zero through
height $A$ is simple. No such family of low-window hypotheses is assumed
in the dichotomy.

`signed_prime_iff_localized` is an alternative criterion under RH.
It is sufficient and necessary that, for some $C>0$ and $r<1$,
$|\sum_{p\le N}(\log p)S(p)|\le CN^r$ for all sufficiently large integers $N$.
`signedPrimeSum_difference` keeps the proper prime powers when passing
to the von Mangoldt series. `repeated_signed_prime` gives violations at
arbitrarily large $N$ for each such $C,r$ if there is a repeated zero.
The signed power saving is unproved.
