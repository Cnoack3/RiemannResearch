# Fisher zeros for the marked prime passage

**Analytic result.** A fixed positive displacement forces zeros of a finite partition function toward a specific interval of the real tilt axis. The proof below gives an explicit estimate. Establishing that these zeros stay away is open. The complex-variable argument is a paper proof.

## Which partition function?

Put $L=\log T$, $N=N(T)$, and give each positive-height nontrivial zeta zero through $T$ its full analytic multiplicity. For each occurrence use either of the following nonnegative readings.

* The **actual horizontal displacement** is $X_\rho=|\Re\rho-1/2|$.
* The **marked reflected passage** uses $X_\rho=\mathtt{passageDisplacement}(o,n(T),\rho)$ for either row order, with $n(T)\to\infty$. For positive row counts the reading lies in $[0,|\Re\rho-1/2|]$ and converges to the upper endpoint for each fixed occurrence.

For either choice set

$$
 Z_T(z)=\frac{1}{N}\sum_\rho e^{zL X_\rho},\qquad
 D_T=\max_\rho X_\rho,\qquad
 D=\sup_{\Im\rho>0}|\Re\rho-1/2|.
$$
We take $T$ large enough that $N>0$. Both maxima tend to $D$ by the fixed-occurrence property. For the passage, $N Z_T(a)$ is exactly the real partition at tilt $aL$.

**Ordinary Airy and Tracy–Widom statistics** concern the unmarked edge. They supply no hypothesis here. These Fisher zeros are complex zeros of $Z_T$. They are distinct objects from both the zeta zeros indexing the sum and the zeros of any Airy function.

## Localization

Fix $0<d\le 1/2$. For every sufficiently large $T$ with $D_T\ge d$, there is a zero $z_T$ of $Z_T$ satisfying

$$
 \operatorname{dist}\bigl(z_T,[4/3,1/d]\bigr)
 \le \frac{64(1+1/d)}{\log\log\log T}.
$$
Every zero also satisfies $|\Im z|\ge \pi/(LD_T)$ when $D_T>0$. Indeed, for smaller imaginary parts a common rotation places all summands in the open right half-plane. If $D_T=0$ the partition is identically one.

Thus if $D>0$, the distance from the zero set to $[4/3,1/D]$ tends to zero. First fix any $d<D$, then take $d\uparrow D$. This passage gives no uniform rate at $D$ itself. Under RH both partitions equal one. Equivalently, RH holds exactly when for every $b>4/3$, some fixed neighborhood of $[4/3,b]$ is free of partition zeros along a cofinal sequence of heights.

## Proof

The actual Ingham profile, after reflection and division by $N\asymp TL$, gives

$$
 \Pr_T(X>x)\ll L^2 e^{-L q(x)},\qquad
 q(x)=\frac{4x}{3-2x}\ge\frac43x \quad (0\le x\le1/2).
$$
Here $\Pr_T$ is uniform sampling of occurrences. This bound applies to the marked readings by pointwise domination. Integrating the tail shows that

$$
 Z_T(4/3)=1+\tfrac43L\int_0^{1/2}e^{4Lx/3}\Pr_T(X>x)\,dx
 \le 1+C L^3.
$$
The full profile also gives $L^{-1}\log Z_T(a)\le \max_{0\le x\le1/2}(ax-q(x))+O_a(\log L/L)$ for fixed $a\ge0$. The maximum is zero through $4/3$, then $(\sqrt{3a/2}-\sqrt2)^2$ through $3$, and $a/2-1$ afterwards.

Set $A=1+1/d$, $r=32A/\log\log L$, $a=4/3-r$, and $b=1/d+r$. Take $T$ so large that $0<r<1/4$. If the open $r$-neighborhood of $[a,b]$ has no zeros, it is convex and supports a branch $f=L^{-1}\log Z_T$ real on the interval. On this neighborhood $\Re f\le A$ since $0\le X\le1/2$. On the disk of radius $r$ about $a$, the stronger bound $\Re f\le\eta=\log(1+C L^3)/L$ follows from $|Z_T(z)|\le Z_T(\Re z)$.

For any real center $x$ in the interval, suppose $\Re f\le M$ on its radius-$r$ disk. Since $0\le f(x)\le M$, Schwarz's lemma applied to

$$
 \frac{f(z)-f(x)}{2M-(f(z)-f(x))}
$$
gives $|f|\le3M$ on the concentric half disk. Use $M=\eta$ at $a$ and $M=A$ elsewhere. Join $a$ to $b$ by $k=\lceil8(b-a)/r\rceil$ equal steps. Hadamard's three-circles theorem at radii $r/8,r/4,r/2$ propagates a bound $m$ on one small disk to $\sqrt{3A m}$ on the next. Therefore

$$
 f(b)\le3A(\eta/A)^{2^{-k}}.
$$
Here $k\le 1+(\log\log L)/4$, so $2^{-k}\ge\tfrac12(\log L)^{-1/4}$ for large $L$. The upper bound is $o(r)$. But a single occurrence with $X\ge d$ gives

$$
 f(b)\ge bd-\frac{\log N}{L}=dr-O(\log L/L),
$$
a contradiction. Hence the tube contains a zero, at distance at most $2r$ from the stated interval.

## Counting nearby Fisher zeros

Let $M_T(s)$ count the zeros of $Z_T$ in the open $s$-neighborhood of $[4/3,1/d]$, with their complex analytic multiplicities. Whenever $D_T\ge d$, the following bounds hold for all sufficiently large $T$.

* For every fixed $s>0$, $M_T(s)\asymp_{d,s} L$.
* For $r=32A/\log\log L$ as above and every fixed $0<\varepsilon<1$, $M_T(2r)>L^{1-\varepsilon}$ for sufficiently large $T$ depending on $d,\varepsilon$.

These counts concern roots of the partition function. Repetition of a zeta zero in the input sum and repetition of a Fisher zero in this count are separate multiplicities.

**Removing the roots.** Allow $r$ to have the displayed value or any fixed value in $(0,1/4)$. Keep $a=4/3-r$, $b=1/d+r$. Let $U$ be the open $r$-neighborhood of $[a,b]$, and list the roots in $U$ as $\alpha_1,\ldots,\alpha_m$ with repetitions. The list is finite since $Z_T(0)=1$ and $U$ is bounded. Set

$$
 P(z)=\prod_{j=1}^m\frac{z-\alpha_j}{4A},\qquad
 G=Z_T/P,\qquad g=L^{-1}\log G.
$$
After removing the singularities, $G$ is entire and zero-free in $U$. Roots occur in conjugate pairs, and $Z_T$ has no real roots. For real $x\in[a,b]$, $0<P(x)\le1$ since $|x|,|\alpha_j|<A$. Thus the logarithm on the convex set $U$ may be taken real there, and $g(x)\ge L^{-1}\log Z_T(x)\ge0$.

**The factor cost.** Average over $w=z+(r/2)e^{it}$ with uniform $t$. [Jensen's formula](https://mathweb.ucsd.edu/~jmckerna/Teaching/14-15/Winter/220B/l_5.pdf) gives

$$
 \operatorname{avg}_t\log|w-\alpha_j|
 =\log\max\{r/2,|z-\alpha_j|\}\ge\log(r/2).
$$
The submean inequality for $\log|G|$ therefore gives, for $z\in U$,

$$
 \Re g(z)\le L^{-1}\sup_{|w-z|=r/2}\log|Z_T(w)|+h,\qquad
 h=\frac{m}{L}\log\frac{8A}{r}.
$$
This estimate works even when the circle leaves $U$, because $G$ is entire. On all such circles $\Re w\le b+3r/2<A$, giving $\Re g\le A+h$. When $|z-a|<r/2$, the circle stays in $\Re w\le4/3$, giving $\Re g\le\eta+h$.

**Propagation.** Schwarz's lemma on the radius-$r/2$ disk about $a$ gives $|g|\le3(\eta+h)$ out to radius $r/4$. At every real center on $[a,b]$ the radius-$r$ disk gives $|g|\le3(A+h)$ out to radius $r/2$. Each step of length at most $r/8$ puts the next radius-$r/8$ disk inside the current radius-$r/4$ disk. The same three-circles argument now yields

$$
 dr-O(\log L/L)\le g(b)
 \le 3(A+h)\left(\frac{\eta+h}{A+h}\right)^{2^{-k}}.
$$
For fixed $r$, $k$ is fixed. The inequality rules out $m/L\to0$ along any sequence with $D_T\ge d$, proving $m\gg_{d,r}L$. For the shrinking $r$, if $m\le L^{1-\varepsilon}$ then $\eta+h=O_{d,\varepsilon}(L^{-\varepsilon/2})$. The bound on $2^{-k}$ makes the right side $O_d(\exp(-c_\varepsilon(\log L)^{3/4}))=o(r)$, impossible.

Finally $U$ lies in the $2r$-neighborhood of the target interval. For fixed $s$ choose $2r<s$ for the lower bound. For the upper bound put $R=1+1/d+s$. Jensen's formula centered at zero with radius $2R$ gives $M_T(s)\log 2\le RL$, since all counted roots lie in $|z|<R$, $Z_T(0)=1$, and $|Z_T|\le e^{RL}$ on that circle.

## Inputs and next target

The density input is `exists_ingham_littlewood_density_all_heights` in `Analysis/ActualInghamLittlewoodDensity.lean`. The marked comparison uses `passageDisplacement_le` and `passageDisplacement_tendsto` in `Analysis/ReflectedPassageMellinDetector.lean`. The analytic estimates use [Chourasiya and Simonič, Theorem 1](https://arxiv.org/abs/2507.15184), [Siu's Borel–Carathéodory notes](https://legacy-www.math.harvard.edu/archive/213b_spring_05/borel_caratheodory.pdf), and [Boas's three-circles notes](https://haroldpboas.gitlab.io/courses/618-2004a/apr23.pdf).

A sufficient next target for each fixed $b>4/3$ is a zero-free neighborhood with width $w_T$ along cofinal heights satisfying $w_T\log\log\log T\to\infty$. The elementary phase bound only supplies width of order $1/\log T$.

The counting result also permits exceptions. RH is equivalent to the following assertion. For every fixed $b>4/3$, some fixed positive-width neighborhood of $[4/3,b]$ contains $o(\log T)$ Fisher zeros with multiplicity along some sequence $T\to\infty$. Indeed, if $D>0$, take $d<D$ and $b=1/d$ to contradict the fixed-width lower bound.
