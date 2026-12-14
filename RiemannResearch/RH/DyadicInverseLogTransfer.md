# A logarithmic transfer for the long inverse

This is a conditional reduction for the one-log slope-two count. The analytic transfer below uses the full detector's coefficient gap. The joint large-values estimate (1) remains open. The [Lean module](../Analysis/DyadicInverseLogTransfer.lean) verifies the finite inequalities and the conditional count implication. The half-plane comparison is a paper proof.

## A smaller set of tests

Keep the notation and fixed smooth flat taper of [the previous reduction](DyadicInverseDetectorEndpoint.md). Fix $1/2<b<1$, take dyadic $S$, and put
$$
 J=[2S/3,3S],\quad K=S^{b-1/2},\quad Z=K\sqrt{1+\log S}.
$$
Let $U=\lfloor S^{0.53}\rfloor$, $H=\lfloor S^{0.84}\rfloor$, $R=S-H$, $\nu=0.001$. Use the original inverse $Q=Q_S$ at every cutoff. On the critical line define
$$
 X=|\zeta M|,\quad Y=|Q_R-Q_U|,\quad
 g=\zeta M(Q_R-Q_U),\quad F=\zeta M Q-1,\quad f_0=F-g.
$$
For the paper argument the only physical inputs apart from the test below are
$\int_J |f_0|^2\ll S$ and $\int_J(X^4+Y^2)\ll S$. These are exactly the prefix, terminal and separate estimates of the [dyadic inverse note](DyadicInverseDetectorEndpoint.md) and [dyadic construction](../INGHAM_DYADIC_ONE_LOG_20261125.md). The stated prefix uses Pascadi's twist range. The published shorter prefix is available by taking $\kappa+\nu<17/33$ in the paper argument. The Lean specialization fixes $0.53$ and $0.84$.

**Sufficient condition.** At every $z=2^j\le Z$, $j\ge0$, require only
$$
 \left|\{t\in J:XY>z,\ X^4+Y^2<z^2\}\right|\ll S/z^2 . \tag{1}
$$
The constant must be uniform in $S,j$. Then
$$
 N_+(\sigma;S,2S)\ll_b S^{2(1-\sigma)}\log S
 \qquad(1/2\le\sigma\le b).
$$
The same cumulative bound follows by dyadic summation. The far strip remains separate. At $b=4/5$ the largest test drops from the previous $S^{0.535}$ to $S^{0.30}\sqrt{1+\log S}$. Using [BGSTB (6.5)](https://arxiv.org/html/2306.04799v1#S6.E5) at a fixed $b=25/32+\epsilon<1$ gives $S^{9/32+\epsilon}\sqrt{1+\log S}$. The [Lewko branch](https://palomar-registry.org/entry?id=PALOMAR-2026-10-11-000010&version=1), together with the Huxley and zero-free inputs in the previous note, allows fixed $b=3/4+\epsilon$ with $0<\epsilon\le1/8$. This gives $S^{1/4+\epsilon}\sqrt{1+\log S}$. No endpoint uniformity in $\epsilon$ is used.

The set in (1) lies in $1<X<\sqrt z<Y<z$. Its complement among the exceedances has measure at most $z^{-2}\int_J(X^4+Y^2)$. Thus no sum over factor sizes is needed. The test is equivalent, up to the separate budgets, to the ordinary weak-square estimate through $Z$. Interpolation between consecutive dyadic levels costs a factor of four, including the final incomplete interval.

For the **strong** moment let $D=\{X^2Y^2>X^4+Y^2\}$. The exact split is
$$
 \int_J X^2Y^2=\int_J\min(X^2Y^2,X^4+Y^2)
 +\int_{J\cap D}(X^2Y^2-X^4-Y^2).
$$
Only the positive excess is open. In particular $D\subset\{1<X<Y\}$. The count argument avoids summing a separate constant over all levels.

## Integrate the logarithm on the critical line

Write $\Phi(x)=\log(1+x^4)$ for $x\ge0$ and
$L_g(V)=\int_J\Phi(|g|/V)\,dt$. We need $L_g(V)\ll S/V^2$ simultaneously for $1\le V\le K$. If $|\{|g|>z\}|\le AS/z^2$ for $1\le z\le Z$, restricting the measure to $|g|\le Z$ gives a full weak-square bound with coefficient $(A+3)S$, since $|J|=7S/3$. Layer cake on that restricted measure gives
$$
 \int_{J\cap\{|g|\le Z\}}\Phi(|g|/V)\le
 (A+3)S V^{-2}\int_0^\infty \frac{4r}{1+r^4}\,dr
 =\pi(A+3)S/V^2 .
$$
For every $x\ge0$, concavity of $\log$ at $S^4$ gives
$$
 \Phi(x/V)\le 4\log S+x^4/S^4 .
$$
The contribution above $Z$ is therefore at most
$4AS\log S/Z^2+BS^{-0.99}$ using the [checked tapered growth bound](../Analysis/TaperedMiddleLargeValues.lean) $\int_J|g|^4\le B S^{3.01}$. Since $V^2\le S$ and $V^2\log S\le Z^2$, this costs at most $(4A+B)S/V^2$. No first moment of the extreme tail occurs.

There is an alternative with **no tests above K**. Require (1) through $K$ and just the logarithmic tail
$$
 \int_{J\cap\{|g|>K\}}\Phi(|g|/K)\,dt\ll S/K^2 . \tag{2}
$$
This pair of tests is equivalent to the uniform logarithmic bound under the separate estimates. Indeed, for $V\le K$ one has $\Phi(x/V)\le\Phi(x/K)+4\log(K/V)$. On the tail the extra term costs $O(S\log(K/V)/K^2)=O(S/V^2)$. The retained estimate applies with $Z=K$. Conversely the bound at $V=z$ controls the exceedance by division by $\log 2$, and $V=K$ gives (2).

## The half-plane comparison

For $s=1/2+x+it$, $x\ge0$, form
$$
 B(s)=\frac{s-1}{s},\qquad A(s)=B(s)S^{s-1/2}F(s).
$$
Here $F(s)=\zeta(s)M(s)Q_S(s)-1$ uses the **full** product. The pole at 1 is removable in $A$, and $|B|=1$ on the critical line. For $\Re s\ge 2$ write $F(s)=\sum_{n>S}c_n n^{-s}$ using the coefficient gap. Then
$$
 |A(s)|\le S^{3/2}\sum_{n>S}|c_n|n^{-2}\ll S^{C}.
$$
Indeed $(S/n)^{\Re s-2}\le1$ and the absolutely summed coefficient series is bounded by $\zeta(2)$ times the absolute sums for $M,Q$ at 2 plus one. The fixed divisor majorant suffices. On $1/2\le\Re s\le2$ the usual polynomial strip bound for $\zeta$ away from 1, removability at 1, and finite lengths give $|A(s)|\ll S^C(2+|t|)^C$ with a fixed $C$. Thus for fixed $V\ge1$ the function
$$
 U_V(x,t)=\Phi(|A(1/2+x+it)|/V)
$$
is continuous, nonnegative, subharmonic and $O(\log S+\log(2+|t|))$ throughout the closed half-plane. Subharmonicity follows directly by differentiating $\log(1+|h|^2)$ for $h=A^2/V^2$, whose Laplacian is $4|h'|^2/(1+|h|^2)^2$.

For $u>0$, $P_u(y)=u/(\pi(u^2+y^2))$, one has
$$
 U_V(u,t)\le\int_{\mathbb R}P_u(t-r)\Phi(|F(1/2+ir)|/V)\,dr. \tag{3}
$$
For detail, the integral is harmonic in the open half-plane, finite by the logarithmic bound, and continuous up to each finite boundary point with the prescribed trace by the approximate identity property. On the right half-disk of radius $R$ in the coordinate $w=x+it$, subtract this harmonic integral and $\delta\Re\sqrt w$ from $U_V$. The difference is nonpositive on the straight edge. On the arc $\Re\sqrt w\ge\sqrt{R/2}$, so it is nonpositive there for large $R$ at fixed $S,\delta>0$. Apply the maximum principle, send $R$ to infinity, then $\delta$ to zero. This proves (3) without a growth assumption on an infinite horizontal cap.

Now take $0<u\le b-1/2$, $v=1/2+u$ and $V=S^u$. At $t\in I=[S-1,2S+1]$ we have $|B(v+it)|\ge1/2$ for large $S$. By $\log(1+ca)\le c\log(1+a)$ for $c\ge1,a\ge0$,
$$
 \log^+|1-F(v+it)^4|\le\Phi(|F(v+it)|)\le16 U_V(u,t).
$$
Integrate (3) over $I$. On $r\in J$ the kernel integrates to at most one. For $r\notin J$ and $t\in I$ one has $|r-t|\gg S+|r|$ uniformly for large $S$. The outside contribution is bounded by
$$
 \ll |I|u\int_{\mathbb R}
 \frac{\log S+\log(2+|r|)}{(S+|r|)^2}\,dr
 \ll u\log S .
$$
Finally $\Phi(|a+c|)\le16(\Phi(|a|)+\Phi(|c|))$ by the larger of the two moduli, and $\Phi(y)\le2y^2$ by $1+y^4\le(1+y^2)^2$. Apply this split **on the critical line only** to $F=g+f_0$. We get the uniform estimate
$$
 \int_I \log^+|1-F(v+it)^4|\,dt
 \ll S/V^2+L_g(V)+\log S . \tag{4}
$$
Transferring $g$ by itself would lose the coefficient gap.

## Counting and scope

Use the [quartic rectangle](../Analysis/QuarticInverseDetectorRectangle.lean) for $1-F^4$. The factor $1+F=\zeta M Q$ preserves each target zero with multiplicity. At $\Re s=4$ the divisor bound gives $F=O(S^{-2})$, so the integrated right log costs $O(S^{-7})$. Take regular horizontal edges in $(S-1,S)$ and $(2S,2S+1)$. The real-part symmetrization about $4$ at either height is bounded below there by $1/2$ and has polynomial growth on the radius-five disk. Jensen bounds the number of real-part crossings on the horizontal segment by $O(\log S)$ and hence the continued argument from the right edge by $O(\log S)$. Both caps fit (4). Littlewood's lemma gives the weighted right excess bounded by the right side of (4), the precise input called `MiddleLogContourComparison` in Lean.

For $(\sigma-1/2)\log S>2$, choose a regular $v$ between $\sigma-1/\log S$ and $\sigma-1/(2\log S)$. Each counted zero contributes at least $1/(2\log S)$ and $S/V^2\le e^2 S^{2(1-\sigma)}$. The term $\log S$ is absorbed since $b<1$ is fixed. The remaining microscopic interval follows from the total zero count. This proves the stated conditional implication.

## How much can a single mesh save?

The factor $\sqrt{\log S}$ is sharp for controlling the full logarithmic cost from the marginal bounds and polynomial growth alone. Write $k=b-1/2$ and choose $k<p<3k/2$. For a proposed cutoff $Z'=S^k h(S)$, $1\le h=o(\sqrt{\log S})$, take a tent function $\psi\in[0,1]$ supported on a subinterval of $J$ of length $S/(Z')^2$ and equal to one on its middle half. Set $X=S^{p/3}\psi$ and $Y=S^{2p/3}\psi$. Their marginal integral is $O(S)$ since $4p/3<2k$. The product passes every weak-square test through $Z'$ by support size, and its fourth moment is $O(S^{1+4p-2k})=O(S^3)$ since $k<1/2$. Yet at $V=K$ its logarithmic cost is at least a constant times $(S/K^2)\log S/h(S)^2$. This example concerns the abstract cost estimate. It does not assert that such spikes occur in the arithmetic inverse.

**Open.** Prove (1) for the original middle, or the shorter version with (2). The full mixed second moment and the moving-endpoint $o(T/e)$ assertion are separate. The half-plane proof, the two-test variant and the sharpness example are paper arguments. The formal count theorem keeps the contour comparison and the far-strip estimate explicit.
