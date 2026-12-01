# A Gaussian coordinate and an Airy sheet from the prime phases of one actual zero

The [three-track extension](../THEOREM_CATALOG_PRIME_PHASE_PASSAGE_20261201.md) compares reflected Pareto and signed Ingham–Selberg steps to the Compact Orbit field and composes disjoint prime blocks as consecutive time intervals.

Sample one nontrivial zeta zero occurrence uniformly among those with $0<\gamma\le T$, including analytic multiplicity. Write $L=\log T$. For the original schedule and sufficiently large $T$, set
\[
 n=\lfloor(\log L)^{1/5}\rfloor,\qquad m=n^3,\qquad D=3nm.
\]
Take the first $D$ primes and assign them in increasing order to an $n$ by $3m$ array $(p_{j,r})$ in row-major order. The single sampled ordinate supplies all the entries
\[
 X_{j,r}=\sqrt2\cos(\gamma\log p_{j,r}),\qquad
 Y_T=D^{-1/2}\sum_{j=1}^n\sum_{r=1}^{3m}X_{j,r}.
\]
On $[-1,2]$ let $W_j(-1)=0$. Give $W_j$ the increment $X_{j,r}/\sqrt m$ from $-1+(r-1)/m$ to $-1+r/m$, and interpolate linearly. For continuous row functions $w_j$ and $-1\le a\le b\le2$ define the passage value, starting on row $n$ and ending on row $1$, by
\[
 P_n(w;a,b)=\max_{a=t_0\le\cdots\le t_n=b}
       \sum_{j=1}^n \big[w_{n+1-j}(t_j)-w_{n+1-j}(t_{j-1})\big].
\]
For each nonempty fixed compact $K\subset\mathbb R^2$, the following defines a random field on $K$ at sufficiently large $T$:
\[
 \begin{split}
 a_n(x)&=2x n^{-1/3},\qquad b_n(y)=1+2y n^{-1/3},\\
 \mathcal S_T(x,y)
   &=n^{1/6}\big[P_n(W;a_n(x),b_n(y))-2\sqrt n-2(y-x)n^{1/6}\big].
 \end{split}                                                    \tag{1}
\]
In fact $-1\le a_n(x)< b_n(y)\le 2$ uniformly on $K$ eventually. The maximum is over a compact simplex. Parameterizing it by $t_j=a+(b-a)v_j$ with $0=v_0\le\cdots\le v_n=1$ proves continuity in the endpoints, including coincident intermediate times.

**Theorem.** In $\mathbb R\times C(K)$ with the uniform norm on $C(K)$,
\[
 (Y_T,\mathcal S_T|_K)\ \Longrightarrow\ (G,\mathcal S|_K).
\]
Here $G$ is standard normal, $\mathcal S$ is the unit-time Airy sheet in the parabolic normalization of Dauvergne, Ortmann and Virág, and $G$ is independent of the entire restricted sheet. The theorem uses one explicit simultaneous limit in $T$.

At $(0,0)$ the distribution function of $\mathcal S(0,0)$ is
\[
 F_2(s)=\det\nolimits_{L^2(s,\infty)}(I-K_{\rm Ai}),\qquad
 K_{\rm Ai}(v,w)=\int_0^\infty {\rm Ai}(v+r){\rm Ai}(w+r)\,dr .
\]
The slice $\mathcal S(0,y)+y^2$ has the law of the stationary Airy$_2$ process. The sample in (1) is a genuine zeta occurrence. The observable orders primes into rows and maximizes over directed passages. Its Airy sheet describes this construction. The native zeta gap process requires a separate comparison. [Dauvergne–Ortmann–Virág, Definition 1.2, Theorem 1.3 and Remark 1.1(6)](https://arxiv.org/pdf/1812.00309#page=3) · [Tracy–Widom, Airy kernel](https://arxiv.org/pdf/hep-th/9211141)

## Comparing the actual prime phases with product Haar measure

Use angular coordinates modulo $2\pi$. Denote their joint law for the zero sample by $\mu_T$ and product Haar probability by $\nu_D$. We use the uniform character estimate proved in [PrimeOrbitGUEExplicitHeight.md](PrimeOrbitGUEExplicitHeight.md). Specifically, for the first $D$ primes, integer $J\ge1$ and $A=J\sum_{i\le D}\log p_i\le \sqrt L$,
\[
 \max_{0<\|k\|_\infty\le J}
   \left|\int e^{ik\cdot\theta}\,d\mu_T(\theta)\right|\ll 1/L.       \tag{2}
\]
To see the uniformity near zero frequency, take $v=|\sum k_i\log p_i|$. Nonzero $k$ gives a rational $e^v=A_1/B_1>1$ with $A_1,B_1\le e^A$. Therefore $e^{-A}\le v\le A$. Ford–Zaharescu's uniform Landau formula, divided by $\sqrt{e^v}\,N(T)$, bounds the weighted character by
\[
 O\!\left((1+v)e^{-v/2}/L+e^{A/2}L/T+e^A/T\right).
\]
This uses $N(T)\asymp TL$, the integral bound $T$ on the nearest-prime-power divided difference, and the fact that the nearest prime power to $e^v$ is at most $2e^v$. Reflection at each positive ordinate changes the horizontal factor to $\cosh(v|\beta-1/2|)$. Selberg's exponential bound on the proportion with $|\beta-1/2|>z$ is $O(e^{-Lz/4})$. Integration against $v\sinh(vz)$ bounds the change in the normalized character by $O(v^2/((L/4)^2-v^2))=O(1/L)$. These two estimates prove (2), with negative frequencies obtained by conjugation. [Ford–Zaharescu, §3, Lemmas 1 and 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7)

Let $f$ on $\mathbb R\times C(K)$ satisfy $|f|\le1$ and have Lipschitz constant at most one for $|s-t|+\|g-h\|_\infty$. Compose it with the two observables in (1) and the definition of $Y_T$, viewed as functions of the angles. Changing one angle through circle distance $\delta$ changes $X_{j,r}$ by at most $\sqrt2\,\delta$. For any fixed directed passage, the coefficient of this step in its score is its fractional overlap with the time interval spent on that row, divided by $\sqrt m$. In particular the coefficient is in $[0,1/\sqrt m]$. Taking maxima preserves the bound for all endpoint pairs. Our composite test thus has coordinate Lipschitz constants at most
\[
 H=\sqrt2\,(D^{-1/2}+n^{1/6}m^{-1/2}).                         \tag{3}
\]
Convolve it with the product Fejér kernel of degree at most $J$ in each variable. The one-dimensional normalized kernel is bounded by $C\min(J+1,[(J+1)t^2]^{-1})$ for $0<|t|\le\pi$. Its first absolute moment is $O(\log(2+J)/J)$. By (3), the approximation error in supremum norm is $O(DH\log(2+J)/J)$. Every Fourier coefficient of the smoothed function has modulus at most one, since its supremum norm is at most one. There are at most $(2J+1)^D$ modes. Subtracting the integral against Haar removes the constant mode exactly. Consequently the bounded-Lipschitz distance between the two joint laws is at most
\[
 C\,DH\log(2+J)/J + C(2J+1)^D/L.                              \tag{4}
\]
Take $J=n^4$. Bertrand's bound $p_D\le 2^D$ gives $A\ll JD^2=O(n^{12})\le\sqrt L$ eventually. As $D=3n^4$ and $\log L\ge n^5$, the second term in (4) tends to zero. The first is $O(n^{-4/3}\log n)$. Thus the arithmetic limit can be obtained from the product Haar model, uniformly over all such tests.

## Coupling the Haar steps to Brownian rows

Under $\nu_D$ the $X_{j,r}$ are iid, centered with variance one and bounded by $\sqrt2$. Independently for each row, the KMT theorem couples its steps to iid standard normal increments so that the maximum partial-sum error through $3m$ steps is bounded in expectation by $C\log(2+m)$. This follows by integrating the exponential tail in that theorem. Divide by $\sqrt m$, interpolate both sums, and fill the Gaussian mesh values with independent Brownian bridges. The result is a standard Brownian motion $B_j$ started from zero at $-1$. The expected maximum bridge fluctuation on the $3m$ intervals is $O(\sqrt{\log(2+m)/m})$, by the Gaussian tail of a unit bridge supremum and the union bound. Hence
\[
 \mathbb E\|W_j-B_j\|_{\infty,[-1,2]}
       \ll\log(2+m)/\sqrt m .                                   \tag{5}
\]
[Komlós–Major–Tusnády, Theorem 1, inequality (1.1)](https://www.renyi.hu/~major/articles/KMT2.pdf#page=1)

For all endpoint pairs,
\[
 |P_n(w;a,b)-P_n(\widetilde w;a,b)|
       \le2\sum_{j=1}^n\|w_j-\widetilde w_j\|_\infty.            \tag{6}
\]
Use the same partition in both scores and then take maxima in both directions. Also $Y_T=(3n)^{-1/2}\sum_j[W_j(2)-W_j(-1)]$ as a path functional. By (5)–(6), substituting Brownian rows into the two Haar observables incurs expected absolute error $O(\sqrt n\log(2+m)/\sqrt m)$ for the scalar and expected uniform error $O(n^{7/6}\log(2+m)/\sqrt m)$ for the field on $K$. Both tend to zero for $m=n^3$.

## The Brownian limit and independence

A Brownian motion started at $-1$ has the same increments on $[-1,2]$ as a two-sided standard Brownian motion there. Additive constants in each row cancel in every passage. The Brownian version of (1) therefore has precisely the law of the rescaled Brownian last-passage field in Theorem 1.3 of Dauvergne, Ortmann and Virág, with levels $n$ to $1$, starting location $2xn^{-1/3}$, and ending location $1+2yn^{-1/3}$. Their compact-uniform convergence gives the law $\mathcal S|_K$. At the origin the direct finite-GUE identification also follows from Baryshnikov: $P_n(B;0,1)$ is distributed as the largest eigenvalue of an $n\times n$ GUE matrix with density proportional to $\exp(-\operatorname{tr}H^2/2)$. Its centered variable is $n^{1/6}[P_n(B;0,1)-2\sqrt n]$. [Dauvergne–Ortmann–Virág, Theorem 1.3](https://arxiv.org/pdf/1812.00309#page=3) · [Baryshnikov, Theorem 0.7](https://doi.org/10.1007/PL00008760) · [Johnstone–Ma, Theorem 1, after multiplying their GUE matrix by $\sqrt2$](https://doi.org/10.1214/11-AAP819)

Write $B_0=n^{-1/2}\sum_j B_j$, another standard Brownian motion started at $-1$. The Brownian scalar is $Z_B=[B_0(2)-B_0(-1)]/\sqrt3$, exactly standard normal. The residual processes $\widetilde B_j=B_j-B_0/\sqrt n$ are jointly independent of $B_0$: all their cross covariances with $B_0$ vanish and the processes are jointly Gaussian. Adding the common path $B_0/\sqrt n$ gives the exact telescoping identity
\[
 P_n(B;a,b)=P_n(\widetilde B;a,b)+[B_0(b)-B_0(a)]/\sqrt n .
\]
Thus in (1) the field built from residual rows differs from the full Brownian field by at most $2n^{-1/3}\|B_0\|_{\infty,[-1,2]}$ uniformly on $K$. This goes to zero in $L^1$, so the residual field also converges in law to $\mathcal S|_K$. At every $n$ its joint law with $Z_B$ is a product. Taking weak limits preserves this product with the fixed standard normal law. Equations (4)–(6) then transfer the joint limit and independence back to the actual zero-sampled observables. Since $K$ is compact metrizable, $\mathbb R\times C(K)$ is a separable metric space and bounded-Lipschitz tests determine its weak convergence.

This is an analytic proof from the published inputs. No RH, pair-correlation, or simplicity assumption enters.

## Row and mesh growth

Put $X=\log L$. For $0<\alpha$, take

$$
 n=\lfloor X^\alpha\rfloor,\qquad m=n^2\lceil n^{\beta-2}\rceil,\qquad
 D=3nm,\qquad J=n^4 .
$$

For $n\ge1$, the rounding gives $n^\beta\le m\le n^\beta+n^2$. Hence
$m/n^\beta\to1$ whenever $\beta>2$. The concrete quarter schedule uses
$\alpha=1/4,\ \beta=5/2$ and has $m=n^2\lceil\sqrt n\rceil$.

| Quantity | Bound for $\beta\ge2,\ n\ge2$ | Quarter schedule |
| --- | --- | --- |
| $A=J\sum_{i=1}^D\log p_i$ | $36n^{6+2\beta}$ | $36n^{11}$ |
| Logarithm of the Fourier box cardinality, $D\log(2J+1)$ | $36n^{1+\beta}\log n$ | $36n^{7/2}\log n$ |
| Fejér budget $D(D^{-1/2}+n^{1/6}m^{-1/2})\log(2+J)/J$ | $72n^{\beta/2-17/6}\log n$ | $72n^{-19/12}\log n$ |
| Edge coupling budget $n^{7/6}\log(2+m)/\sqrt m$ | $(2+\beta)n^{7/6-\beta/2}\log n$ | $(9/2)n^{-1/12}\log n$ |

The constants in the table bound the displayed numerical expressions. The
bounded-Lipschitz and KMT estimates multiply these expressions by their own
constants. Bertrand's bound gives $A\le JD^2$. The stronger estimate

$$
 \frac{(1+A)\log L}{\sqrt L}\longrightarrow 0
$$

pays for the horizontal correction in the repository's normalized
rational-character theorem. It gives $O(1/L)$ for every Haar-centered
character in the growing box. Summing with coefficients of modulus at most
one bounds the Fourier contribution by a constant times
$\exp(D\log(2J+1)-X)$. If $\alpha(1+\beta)<1$, then
$D\log(2J+1)=o(X)$. The scalar row-coupling budget is bounded by the
edge coupling budget. Common-path removal has rate $n^{-1/3}$.

For every $0<\alpha<3/10$, set

$$
 \varepsilon=\min\left\{\tfrac16,\tfrac12(\alpha^{-1}-\tfrac{10}{3})\right\},
 \qquad \beta=\tfrac73+\varepsilon .
$$

Then $\varepsilon>0$, $\alpha(10/3+\varepsilon)<1$, and the Fejér and
Brownian powers are $-5/3+\varepsilon/2$ and $-\varepsilon/2$.
Both budgets tend to zero. At $\alpha=3/10$ the strict Fourier condition
already fails for every $\beta>7/3$.

### Lean statements and analytic inputs

`quarter_mesh_rates`, `quarter_schedule` and `sub_three_tenths_schedule`
prove the numerical bounds and limits. `eventually_fourier_box_character_bound`
and `eventually_fourier_box_polynomial_bound` apply directly to the normalized
actual zero-occurrence functional and product Haar measure. [Schedule and Fourier theorems](../Analysis/PrimePhasePassageSchedules.lean)

`edgeField n m`, `restrictedField K n m` and `jointLaw K n m T` use independent
dimensions. The default `.increasing` traversal reproduces the original Lean
finite field. Passing `.decreasing` traverses the row-major array exactly as
in formula (1). The comparison theorem accepts either order. `quarter_jointLaw_tendsto_product`
specializes it to the exact quarter mesh and the paper's traversal. A fixed row
permutation preserves the Fourier box and the coordinate bounds. The product-Haar and iid Brownian row laws are invariant under it.
Thus the same limiting comparison applies to either finite observable.

`jointLaw_tendsto_product_of_schedule` gives the product of the standard
normal law and the law on $C(K)$ under three bounded-Lipschitz comparisons
and convergence of the full Brownian field marginal. Testing the third
comparison on the field coordinate proves convergence of the residual field.
The deterministic common-path identity and Gaussian mean-path independence
from the entire residual process are Lean theorems. The remaining inputs
are the product Fejér approximation for the composite field test, the KMT
and Brownian-bridge coupling for the concrete Haar rows, the identification
and expected common-path bound for the Brownian product comparison, and
Dauvergne–Ortmann–Virág's compact-uniform Brownian Airy-sheet convergence.
Identification of the origin with Tracy–Widom $F_2$ uses the sheet evaluation
law. The finite sample consists of one zeta ordinate. Native gap statistics
instead compare different occurrence labels. [Field, empirical law and joint comparison](../Analysis/PrimePhaseDirectedPassage.lean)

For the cubic endpoint field alone, [ActualPrimeFieldAiryTransfer](../Analysis/ActualPrimeFieldAiryTransfer.lean) proves the actual-to-Haar field comparison, using the tensor kernel, its first chord moment and the row-ordered torus observation. The interpolated row coupling and the compact Brownian limit then give the orbit marginal, shared diagonal and minimum. The scalar–field product assertion additionally concerns the Gaussian average row and its residual process. [Mean-square marked transfer](ActualPrimePassageTransfer.md) · [Compact Orbit field proof](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/orbit-limit)
