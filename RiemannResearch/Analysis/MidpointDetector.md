# Multiplicity from the arithmetic convolution coefficients

**Status.** This is a conditional research reduction. The final inequality
in Section 3 is open. Neither Hardy–Littlewood nor GUE is an input.
The Lean declarations are in [MidpointDetector](MidpointDetector.lean)
and [MidpointMellin](MidpointMellin.lean).

## 1. Recovering the arithmetic weights

Write $h(n)=\psi(n)-\Lambda(n)/2$ and $F=\exp_*h$, with $F(1)=1$.
The derivation $Dg(n)=(\log n)g(n)$ gives $DF=(Dh)*F$ term by term,
since every ordered factorization contributing to a fixed coefficient
has bounded length. At $n>1$, this says

$$
 F(n)=h(n)+\sum_{\substack{d\mid n\\1<d<n}}
       \frac{\log d}{\log n}h(d)F(n/d).
$$

The triangular recursion defines the same coefficients uniquely.
Solving instead for $h(n)$ recovers it from the prefix of $F$.
The next recursion is
$\Lambda(n)=2(h(n)-h(n-1))-\Lambda(n-1)$, starting at zero.
These are the identities behind `log_coeff` and `recover_coeff`.

## 2. Exact analytic correction

For $\Re s>1$, absolute convergence gives

$$
 \mathcal F(s)=\sum_{n\ge1}\frac{F(n)}{n^{1+s}}
 =\exp\left(\sum_{n\ge1}\frac{h(n)}{n^{1+s}}\right).
$$

Indeed $0\le h(n)\le Cn$, so summing the absolute Dirichlet series
of the convolution powers divided by their factorials is bounded by
$\exp(\sum h(n)n^{-1-\Re s})$. This identification of the raw
series with the exponential and the formal product rule above are
paper arguments. The Lean definition `original` starts at the exponential
of the series of recovered coefficients.

Summing $h(n)+n\Lambda(n)$ through $N$ gives
$(N+\tfrac12)\psi(N)$ exactly. Abel summation therefore gives

$$
 \mathcal F(s)=\exp\!\left(-\frac{\zeta'(s)}{s\,\zeta(s)}+H(s)\right),
 \qquad
 H(s)=(s+1)\int_1^\infty
     (\lfloor x\rfloor+\tfrac12-x)\psi(x)x^{-s-2}\,dx .
$$

The integral is holomorphic for $\Re s>0$. For $z=\tfrac12+it$,
the logarithmic derivative has residue $m(t)$, the analytic order at
$z$, including zero at regular points. Consequently the ray
$s=z+u/z$ satisfies $D(t)=\lim_{u\downarrow0}|\mathcal F(s)|^u=e^{-m(t)}$
using continuation. This is a pointwise statement. It requires no
exchange of a limit with an infimum.

## 3. A sharper arithmetic upper bound under RH

Use the prime-side divided differences of [PrimeMultiplicity](PrimeMultiplicity.lean)
at center $t$ and initial width one, with the recovered $\Lambda$
as input. Write $R_j$ for these rows and $b_j=1+1/(j+1)$.
All Dirichlet series used in the rows converge absolutely. Their
spectral representation under RH has weights

$$
 W_j(d)=\frac{1}{1+d^2}\prod_{i=1}^{j}\frac{b_i^2}{b_i^2+d^2},
 \qquad R_j=\sum_\gamma m_\gamma W_j(t-\gamma),
$$
where the sum runs over distinct ordinates. Define

$$
 A=b_{n+2}^2(R_{n+1}-R_{n+2}),\qquad
 B=b_{n+2}^2\left[b_{n+1}^2(R_n-R_{n+1})-A\right].
$$

The identity $b_j^2(W_{j-1}-W_j)=d^2 W_j$ gives, for every real $c$,

$$
 R_{n+2}-2cA+c^2B =
 \sum_\gamma m_\gamma W_{n+2}(t-\gamma)
       (1-c(t-\gamma)^2)^2.
$$

The central term is unchanged. Minimization at $c=A/B$ gives

$$
 m(t)\le Q_n(t):= R_{n+2}-A^2/B \le R_{n+2},\qquad
 D(t)\ge e^{-Q_n(t)}.
$$

Use zero correction when $B=0$. In that case all noncentral terms
vanish, hence $A=0$. The improvement is strict whenever $A>0$
and $B>0$. The bounds squeeze $Q_n(t)$ to $m(t)$ pointwise.
Integrality turns the desired strict infimum into exactly

$$
 \boxed{\forall t\in\mathbb R\ \exists n\in\mathbb N:\ Q_n(t)<2.}
$$

The index can depend on the center. When $B>0$, the desired arithmetic
inequality is the strict sign test $(R_{n+2}-2)B<A^2$.
Adding the same constant to every row leaves $A,B$ unchanged and
translates $Q_n$ by exactly that constant. Thus bounds on differences
alone cannot fix the level of the limiting mass. At a hypothetical double zero
the contribution of that zero survives every quadratic correction.

## 4. Why character sum error bounds alone are insufficient

This section is a paper argument about altered weights. Fix $\tau>0$.
Leave any desired finite prefix through $P\ge16$ unchanged and put

$$
 \widetilde\Lambda(n)=\Lambda(n)
 (1-4n^{-1/2}\cos(\tau\log n)),\qquad n>P.
$$

The weights stay nonnegative with the same prime-power support, so the
corresponding convolution exponential also has nonnegative coefficients.
For every Dirichlet character the partial sums change by at most
$4\sum_{n\le X}\Lambda(n)/\sqrt n=O(\sqrt X)$, uniformly by Chebyshev's
bound and partial summation. This preserves estimates of the usual
GRH error scale, with a possible change of constant.

Yet, writing $P_0=-\zeta'/\zeta$, the new weight series equals

$$
 P_0(s)-2P_0(s+\tfrac12-i\tau)-2P_0(s+\tfrac12+i\tau)+E(s)
$$

with $E$ an entire Dirichlet polynomial correcting the prefix. At
$z=\tfrac12+i\tau$ the first shift hits the pole of $P_0$ at one
and the second shift is regular by nonvanishing on $\Re s=1$.
The same summation identity gives a regular correction for these weights,
so $\widetilde D(\tau)=e^{-m(\tau)-2}\le e^{-2}$.

This obstruction concerns positivity, support, finite prefixes and
twisted summatory error estimates. The altered weights are not the
von Mangoldt function. The example makes no claim of logical
independence from RH or GRH for the actual zeta and L-functions.
