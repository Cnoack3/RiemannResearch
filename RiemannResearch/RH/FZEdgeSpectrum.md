# The sharp spectral edge and the remaining high intervals

Write $L=\log T$, $D=TL/(2\pi)$, $S_T(u)=\sum_{0<\gamma\le T}e^{iu\gamma}$
and $F_T(x)=2|S_T(xL)|^2/D$. Each zero contributes once per occurrence.
The assumption throughout is RH. Simplicity, PCC and GUE are absent.

## The endpoint

[The sharp cutoff theorem](../Analysis/FZEdgeSharp.lean) proves that for
each fixed $B\ge0$ and $\varepsilon>0$ there is $0<c<1$ such that eventually

$$
\int_c^{1+B/L} F_T(x)\,dx\le\varepsilon.
$$

Taking $B=0$ gives **EdgeUpper**. The [subunit bound](../Analysis/FZCappedSubunit.lean)
then gives **LowZeroPowerUpper** including the endpoint $1$. Positivity
also gives $\int_1^{1+B/L}F_T(x)\,dx\to0$ for every fixed $B$.

### Why averaging helps

Fix $0<d\le1$, put $H=dT$ and average over height using
$g_X(t)=2(X+H-t)_+/H^2$ on $[X,2X]$ at $X=T,H$.
Both weights have mass one. In the difference of the averages the
bottom of the [contour identity](../Analysis/AveragedLandauRectangle.lean)
cancels exactly. With $V$ the resulting sum and $W$ the corresponding
difference of right-edge kernels, [the exact identity](../Analysis/FZEdgeContour.lean)
is
$$
V=E_u(W)-(A_T-A_H),
$$
where $E_u$ denotes the signed Euler term and $A_X$ the averaged left and
top integrals. The [height calculation](../Analysis/FZEdgeHeight.lean)
gives $|W(v)|\le (32/d)T/(1+T|v|)^2$. The [horizontal estimate](../Analysis/AveragedLandauTop.lean)
now starts at $u\ge(\log X)/2$ and gives $|A_X|\ll_d e^{u/2}$.

On $\frac12 L\le u\le L+B$ one has $e^u\le KT$ with fixed $K=e^B$.
Choose $c=1-\eta$, $l=1-2\eta$, $r=1+\eta$, $0<\eta\le1/4$.
For $cL\le u\le L+B$ all integers with $|u-\log n|\le1$ eventually
belong to $(T^l,T^r]$. They are at most $3KT$. The
[overlap estimate](../Analysis/FZEdgeProfile.lean) bounds
$\sum_{|u-\log n|\le1}(1+T^2(u-\log n)^2)^{-1}$ by $4\pi(3K)^2$.
[Cauchy and the far tail](../Analysis/FZEdgeEuler.lean) give
$$
|V(u)|^2\le C_{d,K}\left(T^2\sum_{T^l<n\le T^r}
\frac{\Lambda(n)^2}{n}\frac1{1+T^2(u-\log n)^2}+T\right).
$$
Integration in $x=u/L$ costs at most $\pi/(TL)$ per peak. The
[prime log CDF limit](../Analysis/FZCappedPacket.lean) now bounds the
limiting upper mean square divided by $TL$ by $C_{d,K}\pi r(r-l)$.
This tends to zero with $\eta$ for fixed $d,K$. See
[the integrated estimate](../Analysis/FZEdgeSmooth.lean).

### Returning to the actual cutoff

The difference $S_T-V$ has signed coefficients of absolute value at
most one supported on a set $D_T$ of at most
$N(2H)+N(T+H)-N(T)$ labels through $2T$. A
[weighted Fourier identity](../Analysis/FZEdgeDeletion.lean) bounds its
integrated square over any subinterval of $[0,2]$ by $512$ times
the number of supported labels plus $512$ times twice the number of
near pairs touching the support. The latter count uses distinct
labels, allowing equal heights. Applying the [rank bound](../Analysis/MicroscopicPairDeletion.lean)
makes the normalized loss at most
$$
512\big((1+4J)4d+4C/J\big)
$$
eventually for each fixed positive integer $J$. Thus one can
[choose $J$ large and then $d$ small](../Analysis/FZEdgeCutoff.lean)
before choosing $\eta$. No uniformity in a vanishing smoothing width
or growing $K$ is required.

## High frequencies

For $v_{ij}=L(\gamma_i-\gamma_j)$ put
$$
Q_T(R,c)=D^{-1}\sum_{i,j}\cos(cv_{ij})
\operatorname{sinc}^2(Rv_{ij}/2),\qquad
\operatorname{sinc}(z)=\sin(z)/z,\quad\operatorname{sinc}(0)=1 .
$$
The [shifted triangle identity](../Analysis/FZEdgeHigh.lean) is
$$
\frac1R\int_{-R}^{R}(1-|u|/R)F_T(c+u)\,du=2Q_T(R,c).
$$
The sign of the cosine is retained. Replacing it by one yields the
eventual uniform upper bound $Q_T(R,c)\le 1/R+R/3+\varepsilon$ for
each fixed $0<R\le1$. Adjacent triangle halves add to one, so
[the interval estimate](../Analysis/FZEdgeTiles.lean) gives eventually,
for all $a\in\mathbb R$ and $n\in\mathbb N$,
$$
\int_a^{a+nR}F_T(x)\,dx\le(n+1)\big(2(1+R^2/3)+\varepsilon\big).
$$
At $R=1$ this gives $(n+1)(8/3+\varepsilon)$ for any interval
of integer length $n$. The target coefficient is $2$ on every fixed
interval, including short ones.

### Conditional research reductions

* **Open** — `ShiftedPairUpper`. For every fixed $0<R<1$ and $c\ge1$
  one needs $Q_T(R,c)\le1+\varepsilon$ eventually. The theorem
  `high_of_shifted` takes $R=(b-a)/n$ for a large fixed $n$ and uses
  just $n+1$ centers to deduce `HighZeroPowerUpper`.
* **Open** — `HighZeroPowerUpper`. For each fixed $1\le a<b$ the desired
  eventual bound is $2(b-a)+\varepsilon$. At $u=xL$ for fixed $x>1$,
  the ratio $e^u/T=T^{x-1}$ grows. The bounded overlap argument above
  loses uniformity, and the translated bound does not recover the
  required cancellation. [The reduction](../Analysis/FZEdgeSharp.lean)
  `capped_of_high` uses this single additional spectral hypothesis
  under the [phase-budget conditions](FZCappedSpectrum.md).

Full capped counts and positive-gap PCC remain open here under RH alone.
