# Recovering a single Poisson test from width-one readings

[UnitProbeReconstruction.lean](UnitProbeReconstruction.lean) proves `atomRecovery : AtomRecovery` using [WeightedPoissonRecovery.lean](WeightedPoissonRecovery.lean). The implication to the sine Palm limits still takes RH, sine-process existence and `UnitLimit` as inputs.

## Lean implementation

The proof below uses the anchor $q_0=1/2$. Lean uses $q_0=0$ instead. The cloud hypothesis supplies summability at zero. The rational centers in $(0,1)$ accumulate there, so the identity theorem recovers the value at zero without adding a sampled coordinate.

Lean represents the spatial compactification by the circle $v^2=d(1-d)$ with $(d,v)=(1,y)/(1+y^2)$. Its origin represents spatial infinity. The closed state space is the weak closure of measures satisfying a local mass inequality. If an open set has positive mass and $d\ge c$ on it, its closure has mass at least $c$. The open and closed set bounds for weak convergence give the same lower bound at each support point by shrinking neighborhoods. Hence the support is countable, with only finitely many points on each bounded real interval.

The complex denominator is $1+z^2d-2zv$. Lean differentiates its reciprocal under the integral on compact neighborhoods in the strip. After recovering the masses on the line, taking complements and using total mass determines the mass at the origin. The separate point for diverging total mass has zero readings. The positive-coefficient target also vanishes there, while coefficient zero gives the constant one.

The starting point is the user's *Prime powers, zeta ordinates and the twin-prime surplus* (27 December 2026), pp. 12–13, on the identification of a counting measure by a single width. Continuity on the entire cube requires accounting for mass that can escape to infinity.

## The exact target

Write $Q=\mathbb Q\cap(0,1)$, $q_0=1/2$, $K_a(t)=a/(a^2+t^2)$ and $w(y)=K_1(q_0-y)$. Let $\eta$ be a locally finite sum of atoms with masses at least one and $\eta(w)<\infty$. The Lean type allows real masses. Coincident labels contribute their sum.

For fixed $a>0$, $x\in\mathbb R$ and $c\ge0$, seek a continuous $H$ on $[0,1]^Q$ such that
$$
H\left(\left(e^{-\eta(K_1(q-\cdot))/\pi}\right)_{q\in Q}\right)
=\exp\bigl(-c\,\eta(K_a(x-\cdot))\bigr).
$$
This deterministic formula suffices for `Recovers`. Indeed, the anchor sum is finite almost surely by the cloud hypothesis. Its finiteness implies local finiteness because each label contributes at least the minimum of $w$ on a compact interval. The ratio of any fixed Poisson kernel to $w$ is bounded, so all the sums in the formula converge at every such sample.

## Compactness with an extra atom

Let $X=\mathbb R\cup\{\infty\}$ be the one-point compactification. Consider the space $\mathcal C$ of finite measures
$$
\nu=w\eta+b\delta_\infty,\qquad b\ge0,
$$
with weak convergence on $X$. The sets $\nu(X)\le M$ in $\mathcal C$ are compact. To see closedness inside the compact ball of positive measures on $X$, take a weak limit $\nu$. Write $\lambda=\nu/w$ on the real line. On any bounded interval whose endpoints have zero limit mass, the integrals of its indicator divided by $w$ converge. Each approximating integral belongs to the closed set $\{0\}\cup[1,\infty)$, so the limit does too.

Shrink such intervals to any given point. Every positive atom of $\lambda$ has mass at least one. Every nonatom lies in an open interval of mass less than one with null endpoints, hence in a null neighborhood. Second countability makes the union of these neighborhoods null. The remaining atoms are locally finite. Thus the limit belongs to $\mathcal C$.

Since total mass is continuous, these compact sublevels imply local compactness. Adjoin a point $\star$ for unbounded total mass. This point and the spatial atom at $\infty$ play different roles.

## Injectivity including the extra atom

On the strip $|\Im z|<1$ define
$$
r_z(y)=\frac{1+(q_0-y)^2}{1+(z-y)^2},\qquad
r_z(\infty)=1,\qquad F_\nu(z)=\int_X r_z\,d\nu.
$$
On any compact subset of the strip the integrands are uniformly bounded in $y$, by the real part of the denominator and the limit at infinity. Integration preserves holomorphy by Morera's theorem and Fubini. Equality of the exponential readings $\exp(-F_\nu(q)/\pi)$ gives equality of the real values $F_\nu(q)$ and hence equality throughout the strip.

For $u\in\mathbb R$ and $0\le t<1$ put $d=1-t^2$. Then
$$
|d\,r_{u+it}(y)|\le
\frac{d(1+2(q_0-u)^2+2(u-y)^2)}{d+(u-y)^2}
\le 3+2(q_0-u)^2
$$
for finite $y$. The bound holds also at infinity. The scaled integrand tends to zero off $u$, and at $u$ it equals $1+(q_0-u)^2$. Dominated convergence gives
$$
\lim_{t\uparrow1}(1-t^2)F_\nu(u+it)
=\nu(\{u\})/w(u)=\eta(\{u\}).
$$
This recovers the entire atomic part on the line. The anchor gives $F_\nu(q_0)=\nu(X)$, which also determines $b$.

## Continuous extension

The map $\nu\mapsto(\exp(-F_\nu(q)/\pi))_{q\in Q}$ extends continuously to $\star$ with value the zero vector. Each real $r_q$ has strictly positive minimum on $X$. No finite measure has the zero vector of readings. The resulting continuous injection from a compact space into the Hausdorff cube is a homeomorphism onto a closed image.

For $c>0$ the continuous function $K_a(x-y)/w(y)$ extends to $X$ with value $a$ at infinity and has a strictly positive minimum. Consequently
$$
\nu\mapsto \exp\left(-c\int_X K_a(x-y)/w(y)\,d\nu(y)\right)
$$
extends continuously by zero at $\star$. For $c=0$ use the constant one. Compose with the inverse on the closed image, then apply the Tietze extension theorem on the compact metrizable cube. Restricting back to $b=0$ proves the target formula. The same extension works for every cloud and every sampling law.
