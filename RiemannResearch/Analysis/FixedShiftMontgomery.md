# Fixed shifts and a prime-only simplicity test

Assume RH throughout. The external input to the Lean theorem
`fixedShiftLimit_of_montgomery` is the implication from RH to
`SmallSupport`. Write $\ell=\log T$, $L=\ell/(2\pi)$, and use
the form factor in [Montgomery (1973), (1) and the subsequent theorem](https://public.websites.umich.edu/~hlm/paircor1.pdf).
On $0\le a\le R\le1/2$ the uniform error is bounded by
$\epsilon_T(\ell e^{-2\ell a}+1)$ with $\epsilon_T\to0$.
Its integral is at most $\epsilon_T(1/2+R)$. This proves the input
on paper. It requires neither a large-frequency conjecture nor simplicity.

## Fourier calculation

For the convention $e^{-2\pi i a u}$ the inverse transform of
$R^{-1}(1-|a|/R)_+$ is $\operatorname{sinc}^2(\pi R u)$ by direct
integration. Its mass against $|a|$ is $R/3$. Subtracting radii
$1/4$ and $1/2$ in that order gives the stated test, transform value
$4-2=2$ at zero and moment $-1/12$.
Swapping the occurrence indices cancels the odd sine term. The exact
ordered-pair statistic for one radius is therefore
$$
\frac2R\int_0^R(1-a/R)\cos(\ell d a) F(a,T)\,da.
$$
The half integral of the spike with this window, before the factor $2/R$,
differs from $2/(4+d^2)$ by at most
$(2+|d|)/(2\ell R(4+d^2))$. Integrate by parts with primitive
$e^{-2\ell a}(-2\cos(\ell da)+d\sin(\ell da))/(4+d^2)$.
The ramp gives $R^2/6$ if $d=0$, and otherwise at most
$R/(\ell |d|)$ in absolute value by integration by parts.
The unshifted half-radius tent majorizes the normalized collision count,
so the latter is bounded. The tied term is exactly
$N^*(T) f(Ld)/(TL)$, zero at $d=0$ and $O_d(\ell^{-2})$ otherwise.
Thus the strictly positive two-sign statistic tends to
$2w(d)-\mathbf1_{d=0}/12$. No uniformity as $d\to0$ is claimed.

## A one-sided arithmetic criterion (paper proof)

The unit-weight comparison tends to $\sum_{0<\gamma\le H}m_\gamma(m_\gamma-1)$
over distinct ordinates. The following construction recovers the same
integer using only prime powers and elementary functions.

Put $\delta=1/T$, $X=\exp(T^2)$, $s=1/2+\delta+it$, and
$$
D_X(s)=\sum_{n\le X}\Lambda(n)n^{-s}-\frac{X^{1-s}}{1-s},\qquad
P(H,T)=\frac{\delta}{\pi}\int_0^{\max(H,0)+\sqrt\delta}
|D_X(s)^2-D_X'(s)|\,dt .
$$
The derivative holds $X$ fixed. For $D=-\zeta'/\zeta$, partial summation
with $E(u)=\psi(u)-u$ gives
$$
D(s)-D_X(s)=-E(X)X^{-s}+s\int_X^\infty E(u)u^{-s-1}\,du.
$$
First prove this for $\Re s>1$ and then continue to $\Re s>1/2$ away
from 1. The RH estimate $E(u)=O(\sqrt u\log^2 u)$
([Schoenfeld, 1976, Thm. 10](https://doi.org/10.1090/S0025-5718-1976-0457374-X))
ensures locally uniform convergence also after one derivative.
For fixed $H$ on the indicated segment both errors together are
$O_H(T^7 e^{-T})$ by integrating $(1+v^3)e^{-v/T}$ from $T^2$
to infinity, $v=\log u$. Since $D=O_H(T)$, replacing $D_X$ by $D$
in $P$ costs $O_H(T^7e^{-T})$.

Near each distinct zero $\rho=1/2+i\gamma$ of order $m$,
$D=-m/(s-\rho)+O_H(1)$ with analytic remainder. Thus
$$
D^2-D'=\zeta''/\zeta=\frac{m(m-1)}{(s-\rho)^2}
+O_H(1/|s-\rho|).
$$
Use disjoint fixed neighborhoods and the reverse triangle inequality.
The integrated scaled remainder is $O_H(\delta\log(1/\delta))$,
and the complement contributes $O_H(\delta)$. Each leading term
integrates to $m(m-1)$ up to $O_H(\sqrt\delta)$ because the Poisson
kernel has unit mass and even a zero at $H$ has at least $\sqrt\delta$
of space on its right. Discreteness excludes further ordinates for all
sufficiently large $T$ and $\zeta(1/2)\ne0$.
Consequently $P(H,T)$ differs from the unit comparison by $o_H(1)$.

For any fixed $0<c<2$, global simplicity under RH is equivalent to
$P(H,T)<c$ for arbitrarily large $H$ and, for each such $H$,
arbitrarily large $T$. The strict margin below 2 matters when passing
to limits. This last upper bound remains open. The abstract transfer
is formalized in `arithmetic_iff`, while the prime approximation and Laurent
analysis above are paper arguments.
