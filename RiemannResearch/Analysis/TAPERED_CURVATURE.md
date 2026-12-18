# Local multiplicity from the tapered rectangle

Assume RH throughout the contour applications. Use the normalization in
[TaperedRectangleCount](https://github.com/Cnoack3/RiemannResearch/blob/0a5842a272e2c214487bbe96e4e143f8bcbaa05c/RiemannResearch/Analysis/TaperedRectangleCount.lean).
Let $D_h f=(f(T+h)-2f(T)+f(T-h))/h$, with $h>0$, $T-h\ge1$.
Write $q=e^{-3u/2}$, $u\ge0$, $F(t,u)=\mathrm{taperedRectangle}(t,u)$,
$E(t)=\mathrm{taperedTail}(t,0)$ and $Q_u=D_h F(\cdot,u)$.

## Signed identities

On the common finite cutoff through $T+h$, extend each ramp by zero below its knot.
Its second difference is $K_h(y-T)=(1-|y-T|/h)_+$, including value one at the knot and zero at both endpoints. Consequently
$$
M=\sum_{0<\gamma\le T+h}m_\gamma K_h(\gamma-T)
=D_h A=Q_u+qD_h E=\frac{Q_u-qQ_0}{1-q}
$$
where only the last expression requires $u>0$. Two successive applications of
the increment theorem give $|Q_u-M|\le q/(2\pi)$.

## Euler refinement (analytic proof)

At zero frequency the taper weight is one. The marked tail kernel starts at 1, so
$$
E(t)=-\frac1{2\pi}\sum_{n\ge5}a_n
\int_1^t\int_1^v\cos(s\log n)\,ds\,dv,\qquad a_n=\Lambda(n)/n^2 .
$$
The sum of coefficients is
$C=-\zeta'(2)/\zeta(2)-5\log(2)/16-\log(3)/9$.
Absolute uniform convergence of the cosine series justifies both integrations on compact intervals.
The affine terms from the lower endpoint cancel. For $\operatorname{sinc}(x)=\sin(x)/x$ extended by one,
$$
Q_u-M=\frac{qh}{2\pi}\sum_{n\ge5}a_n\cos(T\log n)
\operatorname{sinc}^2(h\log n/2).
$$
Indeed the remaining term of $E$ is $+a_n\cos(t\log n)/(2\pi\log^2 n)$.
Thus a valid error radius is
$$
B=\frac q{2\pi}\min\left(1,h\sum_{n\ge5}a_n\operatorname{sinc}^2(h\log n/2)\right)
\le\frac q{2\pi}\min(1,hC,4C/(h\log^2 5)).
$$
Subtracting the signed terms through $N\ge5$ leaves a radius at most
$q h(\log N+1)/(2\pi N)$ by the decreasing integral test for $\log x/x^2$.
The uniform small-width expansion has leading term $qh\sum a_n\cos(T\log n)/(2\pi)$
and remainder at most $qh^3\sum a_n\log^2 n/(24\pi)$.
This follows by integrating $1-\cos(xs)\le x^2s^2/2$ against $1-|s|$ on $[-1,1]$.

## Certificates and recovery

For observed curvature $\widehat Q_u$ put $L_u=(\eta_-+2\eta_0+\eta_+)/h$.
Use $U=\widehat Q_u+B+L_u$, or use the observed two-frequency quotient plus
$(L_u+qL_0)/(1-q)$. In both cases the corresponding symmetric error bound holds.
For $0\le\delta<h$,
$$
(1-\delta/h)\sum_{|\gamma-T|\le\delta}m_\gamma\le M\le U .
$$
Thus $U<2(1-\delta/h)$ certifies at most one occurrence.
For a known zero at $T$, finiteness through $T+1$ and RH give a positive distance to all *other* ordinates in that cutoff (use 1 if none). For smaller admissible widths $M=m_T$. Then rounding works whenever the total error radius is below $1/2$, automatically for exact readings at any $u\ge0$. Fixed nonzero observation errors need not permit indefinite refinement.

## The independent contour estimate

For every compact $[a,b]\subset(1,\infty)$ with $a<b$, seek some integer $k\ge1$ with
$h=2(b-a)/k\le a-1$ such that at all $T_j=a+jh/2$, $0\le j\le k$,
$$
F(T_j+h,0)-2F(T_j,0)+F(T_j-h,0)<4h/3 .
$$
This uses only the committed finite contour. Each height is within $h/4$ of a center.
The upper certificate is strictly below $4/3+1/6=3/2$, excluding a double zero.
It suffices to use $[1+1/n,n]$ for integers $n\ge2$. The repository proves every positive zero has height greater than one. Conjugation transfers the conclusion to negative heights. The real open critical strip has no real zeta zero since the alternating eta series is positive there.

Conversely, under simplicity, finitely many zeros through $b+1$ have positive minimum separation when there are two or more. Take $h<1$ with $2h$ smaller than that separation. Then $M\le1$ and $Q_0\le1+1/(2\pi)<4/3$. This proves necessity, without furnishing an independent proof of the estimate. Likewise the open interval cover is necessary by taking $\delta=h/4$ around every height and sufficient by the local bound.
Compactness gives finite subcovers on every compact strip. No uniform lower bound on gaps is required.

An equivalent pointwise target is $\forall T>1,\ \limsup_{h\downarrow0}Q_0(T,h)<2$,
since the Euler estimate gives convergence to the ordinate multiplicity (zero at nonzeros).
An average bound or a density-one conclusion cannot exclude one exceptional ordinate.
