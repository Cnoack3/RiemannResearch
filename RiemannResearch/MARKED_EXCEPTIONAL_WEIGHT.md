# The exponential weight of exceptional marked occurrences

**13 December 2026.** Supplement to [§12 of the marked Airy transfer](MARKED_AIRY_PREFACTOR_BOUNDS.md). The proofs apply to the actual positive-height zeros with analytic multiplicity. They use neither an occurrence CDF limit nor a randomized phase model.

## 1. The quadratic window

Write $N=N(0,T)$, $L=\log T$, $X=\log L$, $y=\log N$. On the repository's cubic array let $n=\lfloor X^{1/5}\rfloor$, $H$ be the logarithm of the last included prime and $J$ that of the first omitted prime. Thus $0<H\le J$ once $n>0$. Write $\Delta_i=|\Re\rho_i-1/2|$ and use the following decreasing-order passage displacement.

$$
d_i=J^{-1}\log\max\{1,\operatorname{reflectedOrigin}_i/\sqrt 2\}.
$$

Put $A(t)=\#\{i:\Delta_i>t\}$ and use the unnormalized sums

$$
 Z_b=\sum_i e^{bd_i},\qquad W_u(b)=\sum_{\Delta_i>u}e^{bd_i},
 \qquad I_u(b)=Z_b-W_u(b).
$$

**Theorem 1 (unconditional).** For all sufficiently large $T$, simultaneously for every real $u$ and every $0\le b\le(4+3/H)y$,

$$
 0\le W_u(b)\le Z_b\le N^2\exp\!\left(-\frac{y}{4(H+1)}\right).
$$

In particular the quadratic exceptional-weight test holds eventually for **every** $\epsilon\ge1/4$ at $b=y/\epsilon$ and $u=3X/L$. The saving tends to zero as a factor of $N^2$. The upper slope tends to four from above. No fixed slope above four follows by taking the limit.

**Stronger finite-rank formula.** Define

$$
 r(u)=\frac{2u}{3/2-u},\quad s(u)=\frac{3}{(3/2-u)^2},\quad
 B(u)=\frac{\log\cosh(uH)}{J}.
$$

For all sufficiently large $T$, every $0\le u\le1/2$ and every $b\ge0$,

$$
 I_u(b)\le L^4\exp\!\left((1-r(u))y+
       \max\{s(u)yu,\ bB(u)\}\right). \tag{1}
$$

Thus $Z_b\le L^4\exp(\max\{3y/2,bB(1/2)\})$. One can use the full endpoint condition $bB(1/2)\le 2y-8X$ to obtain $Z_b\le N^2/L^4$ once $y\ge16X$. This form retains the actual adjacent prime logs. A simpler moving range with a larger saving is given by Theorem 1.

## 2. A proof uniform in the point of contact

The [normalized Ingham estimate](Analysis/ActualZeroDensityFraction.lean) gives one $C$ and one threshold such that

$$
 A(t)\le C L^2 N \exp(-r(t)(L+X)),\qquad 0\le t\le1/2.
$$

See [Chourasiya and Simonič, Corollary 1, (3)](https://arxiv.org/html/2507.15184v2) for the underlying exponents. We use the repository's checked provider. The count normalization gives $L\le y\le L+X\le2L$ eventually. In particular one can replace $L+X$ by $y$ in this upper bound. The exact supporting-line remainder is

$$
 r(t)-r(u)-s(u)(t-u)
 =\frac{3(t-u)^2}{(3/2-t)(3/2-u)^2}.
$$

Put $q=s(u)y$ and $E=\exp((1+s(u)u-r(u))y)$. We have $A(t)\le CL^2 E e^{-qt}$. At $t=0$ the identity gives $0\le s(u)u-r(u)=2u^2/(3/2-u)^2\le1/2$, so $E\ge N$. The strict-tail identity and its finite estimate read

$$
\begin{aligned}
 \sum_i e^{q\Delta_i}
 &= N-A(0)+A(0)+\int_0^{1/2} A(t)\,q e^{qt}\,dt\\
 &\le N-A(0)+CL^2 E(1+q/2)\le L^4 E .
\end{aligned}
$$

Indeed $q\le3y\le6L$ and $1+CL^2(1+3L)\le L^4$ when $L\ge4C+1$. Critical copies contribute exactly $N-A(0)$. No count of distinct heights can be substituted.

The unit-duration passage estimate and the critical origin bound give $\max(1,\operatorname{reflectedOrigin}_i/\sqrt2)\le\cosh(\Delta_i H)$. One way to see the first step is to bound every reward difference from its critical value by $\sqrt2(\cosh(\Delta_iH)-1)$. Integration along any admissible path has total duration one, and taking the supremum preserves this bound after the passage normalization.

Convexity of $f(x)=\log\cosh x$ and $f(0)=0$ imply $u d_i\le B(u)\Delta_i$ for $\Delta_i\le u$. In the [Lean proof](Analysis/RunEdgeCoshContraction.lean) the supporting line $f(z)-f(x)\ge\tanh(x)(z-x)$ follows by applying $1+w\le e^w$ to $w=\pm(z-x)+f(x)-f(z)$, multiplying by $e^{\pm x}$, and adding. For $u>0$,

$$
 b d_i-q\Delta_i\le \frac{\Delta_i}{u}(bB(u)-qu)
 \le \max\{0,bB(u)-qu\}.
$$

At $u=0$ all included readings vanish. Exponentiating and using the preceding moment estimate proves (1).

For the simpler range, $x=uH\ge0$ satisfies $2x\le H$. Consequently

$$
 \log\cosh x-x
 =\log\frac{1+e^{-2x}}2
 \le -\frac{x}{1+2x}\le-\frac{x}{1+H},
 \qquad B(u)\le\frac{uH}{H+1}.
$$

Here we used $e^{-2x}\le(1+2x)^{-1}$ and $\log z\le z-1$. Consider the condition

$$
 bHu\le\left((1+r(u))(H+1)-\frac12\right)y. \tag{2}
$$

Both arguments of the maximum in (1) are at most $(1+r(u))y-y/(2(H+1))$, the first by $s(u)u-r(u)\le1/2$. The repository's dimension bound gives $H\le3n^4\le n^5\le X$ eventually. Since $X^2/L\to0$, we have $16X(H+1)\le y$ eventually. This proves

$$
 I_u(b)\le N^2 e^{-y/(4(H+1))} \tag{3}
$$

uniformly under (2). For $u=1/2$ we have $W_u=0$ and (2) is exactly the tilt range of Theorem 1. $\square$

## 3. The remaining outer weight and the secant

Parameterize $k\ge4$ by the unique $u\in(0,1/2]$ satisfying

$$
 k=k(u)=\frac{1+r(u)}{u}=\frac1u+\frac{2}{3/2-u}.
$$

The function decreases strictly from infinity to four since $2u^2<(3/2-u)^2$ on this interval. Explicitly $u=6/(3k-2+\sqrt{(3k-2)^2-24k})$. This is the limiting cutoff supplied by (2) for fixed slope. At $b=k(u)y$ that condition holds even at equality $ku=1+r(u)$, and hence

$$
 W_u(b)\le Z_b\le W_u(b)+N^2 e^{-y/(4(H+1))}.
$$

For any fixed $u>0$ and all large $T$, $3X/L\le u$. Thus the same additive error controls the difference $W_{3X/L}(b)-W_u(b)$. This removes the entire band $3X/L<\Delta_i\le u$ from an $o(N^2)$ test. To deduce a literal $\le N^2$ from an outer bound at the same height and slope, reserve the displayed error or use a stricter allowance such as $W_u(b)\le N^2/2$.

Let $D$ be the supremum of positive-height displacements with zero adjoined. The [existing identity](Analysis/RunPrimeEdge.lean) identifies $D$ with the prime tail exponent. If $D>2/k$ for $k>0$, choose a **fixed** copy with $\Delta_i>2/k$. This copy persists for every large height and its readout tends to $\Delta_i$. Eventually $e^{ky d_i}>N^2$, and the copy belongs to every strict tail with cutoff at most $2/k$. Thus the failure is eventual and uniform in these cutoffs. There is no exchange of pointwise detection and a supremum over new zeros.

**Theorem 2 (exact criterion).** RH holds if and only if for every $\eta>0$ there is a fixed $u\in(0,1/2]$ with $u<\eta$ such that at arbitrarily large $T$,

$$
 W_u(k(u)y)\le N^2.
$$

Indeed $1\le k(u)u\le2$, so $u\le2/k(u)\le2u$. The preceding obstruction forces $D\le2u$ for each successful $u$, hence $D=0$. Under RH every such outer sum vanishes. The interior estimate explains the choice of $k(u)$ and quantifies the discarded term. The logical equivalence itself uses only pointwise visibility.

For the [marked secant](Analysis/RunEdgeSecant.lean) at any level below or at the cap, with the repository floor convention,

$$
 b\,S_{0,b}=\log Z_b-y\le y-\frac{y}{4(H+1)},\qquad 0<b\le(4+3/H)y .
$$

With a common survivor this applies to the raw log ratio by exact cancellation. At zero survivors only the floored statement is asserted. At $b=4y$ this yields an upper bound tending to $1/4$ for the secant. The prior vanishing-secant theorem on its smaller slope range remains stronger there. To use the prime limit for arbitrary tilts one needs $y/b\to0$ in the upper-tilt comparison. No bounded multiple of $y$ supplies this. If Theorem 2's outer tests succeed, then $Z_b\le(1+e^{-y/(4(H+1))})N^2$ on their heights. The resulting bound $S_{0,b}\le 1/k(u)+\log(2)/(k(u)y)$ tends to zero on an increasing diagonal with $u\downarrow0$.

## 4. What alternative density estimates buy

For $0\le u\le1/2$ the exact geometric sum is

$$
 \sum_{\Delta_i\le u}e^{b\Delta_i}
 =N-e^{bu}A(u)+b\int_0^u A(t)e^{bt}\,dt. \tag{4}
$$

Subtract the strict-tail formulas at zero and $u$, retaining the on-line terms. This proves (4) even for boundary atoms. For $b\ge0$ the left side dominates $I_u(b)$. In particular if $A(t)e^{bt}\le K$ for $0\le t\le u$, then $I_u(b)\le N-e^{bu}A(u)+buK$.

**Guth–Maynard refinement (published input, conditional in Lean).** Put $g(\sigma)=15(1-\sigma)/(3+5\sigma)$. [Guth and Maynard, Theorem 1.2](https://doi.org/10.4007/annals.2026.203.2.6) and reflection give $A(t)\le C_\varepsilon T^{g(1/2+t)+\varepsilon}$ for fixed $\varepsilon>0$. The [fixed-strip interface](Analysis/ActualGuthMaynardFixedStrip.lean) obtains uniformity in $t$ by a finite grid, using a smaller fixed power allowance on its nodes. For $0\le t\le u$,

$$
 g(1/2+t)-g(1/2+u)
 =\frac{120(u-t)}{(11/2+5t)(11/2+5u)}\le4(u-t).
$$

As $T\le N$ eventually, (4) applies for every $b\ge4y$ with

$$
 K=C_\varepsilon\exp((g(1/2+u)+\varepsilon)y+bu).
$$

Hence $I_u(ky)=o(N^2)$ whenever $k\ge4$ and $g(1/2+u)+ku<2$. Choose half the strict gap as the fixed power allowance. At $u=1/4$ we get $4\le k<52/9$ since $g(3/4)=5/9$. In particular $k=23/4$ has gap $1/144$. The Ingham limiting slope there is $28/5$. The strict gap is needed for this deduction because the fixed power loss cannot be chosen as a function of height. This refinement concerns only $I_u$, and the provider remains an explicit hypothesis in Lean.

## 5. How far the density approach can go

The following comparisons are paper consequences of the estimates above. For the standard moving cutoff $u=3X/L$, (1) easily gives a subquadratic bound on the inner sum at much larger slopes. Since $\tanh x\le x$ for $x\ge0$, integration gives $\log\cosh x\le x^2/2$ and $B(u)\le u^2 H/2$. Also $s(u)u\le3u=o(1)$. Thus every $0\le b\le y/(u^2 H)$ gives $I_u(b)\le L^4 N^{3/2}=o(N^2)$ eventually. Even this large range concerns just the inner sum.

A density upper bound must do more than make the unweighted fraction small. Fix $k>4$ and $2/k<a<1/2$. Take an abstract population with two reflected copies at displacement $a$ and all other copies critical. Take both exceptional readouts equal to $B(a)$, and the critical readings equal to zero. These satisfy the scalar cap and chord bounds. Since $H\to\infty$ and $0\le J-H\le 2\pi+1$ eventually by [the adjacent-prime comparison](Analysis/ReflectedPassageGrowth.lean), $B(a)\to a$. The weighted contribution is $2N^{kB(a)}>N^2$ eventually. Yet the geometric tail counts satisfy the entire normalized Ingham envelope, since $1-r(a)>0$, $N\asymp TL$, and $A(t)\le2$ for $t<a$ and vanishes for $t\ge a$. They even satisfy an upper bound of order $T^{1-2t}$ throughout the strip. A zero-free region whose distance from one tends to zero, such as [Bellotti's](https://arxiv.org/abs/2306.10680), permits this fixed displacement at sufficiently high ordinates. This scalar example is a limitation on the estimates alone. It does not construct zeta zeros or claim the prescribed phases occur.

**Open arithmetic input.** At each chosen $u$ it suffices to prove the outer bound of Theorem 2 cofinally. Necessarily the strip $\Delta\le2/k(u)$ contains every actual occurrence. Even if this support bound were available, the population just inside it would still need control. For instance a stronger, purely geometric sufficient condition at height $T$ is

$$
 \sup_{u\le t\le1/2} A(t)e^{bt}
 \ \le\ \frac{N^2}{1+b(1/2-u)} ,\qquad b=k(u)y .
$$

Indeed $W_u(b)\le e^{bu}A(u)+b\int_u^{1/2}A(t)e^{bt}dt$ by $d_i\le\Delta_i$. The displayed condition forces the integer count $A(t)$ to vanish whenever the right side times $e^{-bt}$ is below one. Demanding this simultaneously at arbitrarily small fixed widths is a substantive zero-exclusion problem. Neither the Airy transfer nor an improved count for the thin near-line band supplies it.

## Lean implementation

* [Weighted density](Analysis/RunEdgeWeightedDensity.lean) proves the simultaneous supporting-line moment.
* [Reflected contraction](Analysis/RunEdgeCoshContraction.lean) proves the exact chord and its scalar relaxation.
* [Quadratic window](Analysis/RunEdgeQuadraticWindow.lean) proves (1), (2) implying (3), and Theorem 1.
* [Outer criterion](Analysis/RunEdgeOuterCriterion.lean) proves Theorem 2, the eventual strict violation and the secant bound.
* [Inner density](Analysis/RunEdgeInnerDensity.lean) proves (4), the inner and outer weighted-count transfers and the conditional Guth–Maynard refinement. The published density provider is open in Lean. The examples, asymptotic comparisons in §5 and the numerical specialization in §4 are paper deductions.
