# Mean-square transfer for actual prime passage

Keep $d=\beta-\frac12$ attached to the actual occurrence that supplies the prime phases. At the cubic mesh, Ingham’s all-height count upgrades agreement of the three calibrated fields to convergence in mean square on every fixed compact endpoint set.

## Three observations of the same cells

Put $L=\log T$, $X=\log L$, $n=\lfloor X^{1/5}\rfloor$, $m=n^3$ and $D=3nm$. Assign the first $D$ primes to cells in row-major order, and set $H=\max_{p\le p_D}\log p$. For the same occurrence and the same spatial endpoints, the Compact Orbit, reflected Pareto and signed Ingham–Selberg steps are respectively

$$
\sqrt2\,\Re p^{i\gamma},\qquad
\sqrt2\,\cosh(d\log p)\Re p^{i\gamma},\qquad
\sqrt2\,e^{d\log p}\Re p^{i\gamma}.
$$

Reflection gives the arithmetic mean of $e^{d\log p}$ and $e^{-d\log p}$ at each cell. Take this mean before optimizing a path. Two separately optimized paths need not use the same cells. [GUE/Pareto reflected rows](https://gue-pareto-ordinates.dreamymeter1.chatgpt.site/bulk-critical-line.html#transport) · [Ingham–Selberg horizontal transfer](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/#horizontal-transfer)

## A cutoff with an inverse-square exceptional fraction

Let $N_+(\sigma,T)$ count occurrences with $\beta\ge\sigma$. The all-height Ingham estimate gives a two-sided strict-tail bound by reflection, with an absolute constant $A$,

$$
\#\{c: |d_c|>t\}\le A T L^3 e^{-4Lt/3}.
$$

Here $0<t<1/2$ and $T$ is sufficiently large. Inserting $t=3X/L$ makes the exponential $L^{-4}$. Dividing by $N(T)\asymp TL$ leaves an exceptional fraction $O(L^{-2})$. The cutoff shrinks with height and applies to the same labels used in all three fields. [All-height count](https://github.com/Cnoack3/RiemannResearch/blob/c508bfc54f2e6becc7a6c58ccc7a65155900f4cd/RiemannResearch/Analysis/ActualInghamLittlewoodDensity.lean#L26)

## Agreement on the whole compact

For a fixed compact $K\subset\mathbb R^2$, let $D_T(\rho)$ be the maximum of the sup-norm errors of the Pareto and Ingham–Selberg fields against the orbit field on $K$. Eventually every clock interval used by $K$ lies in $[-1,2]$. Each path spends total time $b-a\le3$ across its rows. Its calibrated change is at most

$$
3\sqrt2\, n^{1/6}\sqrt m\,\big(e^{|d|H}-1\big).
$$

For large $T$, Bertrand’s bound gives $H\le D\le X$, and $n^{1/6}\sqrt m=n^{5/3}\le X$. On the good set $|d|\le3X/L$, use $e^u-1\le eu$ for $0\le u\le1$. This yields $D_T\le9\sqrt2\,e\,X^3/L$. On all occurrences, $|d|\le1/2$ gives $D_T^2\le18X^2 L$. The uniform occurrence average therefore satisfies

$$
\mathbb E_T D_T^2\ \le\ 162e^2\,\frac{X^6}{L^2}
      + C\,\frac{X^2}{L}\ \longrightarrow\ 0 .
$$

Both bounds hold uniformly over the continuum of endpoints in $K$. This same-occurrence coupling also bounds the squared Wasserstein distance from the triple law to the diagonal orbit law by $\mathbb E_TD_T^2$, using the product max metric. The displayed finite-coupling estimate is the underlying assertion. [Compact-field estimate in the repository](../Analysis/SharedPrimeArrayBounds.lean)

## The reflected field gains a second power

A sharper analytic estimate uses the one-log density theorem. For each fixed $0<a<8/7$, it gives $\Pr_T(Y>u)\le C_a e^{-au}$ for $Y=L|d|$ and $u\ge0$. Fix $k\ge1$. For sufficiently large $T$, $kH/L\le a/2$. Integrating the exponential tail then bounds $\mathbb E_T[Y^j e^{kHY/L}]$ uniformly for each fixed $j>0$. The inequalities $|e^v-1|\le |v|e^{|v|}$ and $\cosh v-1\le v^2e^{|v|}/2$ yield

$$
\begin{aligned}
\big\|\|S_T^I-S_T^O\|_{C(K)}\big\|_{L^k(\mu_T)}
 &\ll_{a,k,K} n^{1/6}\sqrt m\,H/L,\\
\big\|\|S_T^P-S_T^O\|_{C(K)}\big\|_{L^k(\mu_T)}
 &\ll_{a,k,K} n^{1/6}\sqrt m\,(H/L)^2.
\end{aligned}
$$

The absent linear term in the reflected amplitude accounts for the extra power. This is an analytic deduction from Baluyot’s Theorem 1.2.1. The checked mean-square result above uses the repository’s all-height Ingham theorem. [Baluyot, Theorem 1.2.1 and §3.6](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320) · [Uniform slopes on the Ingham–Selberg site](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/#horizontal-transfer)

## The threshold-count problem

The native moving-threshold observable counts $F(T)=N_+(\frac12+\frac1{2L},T)$. Its strong endpoint is $F(T)=o(T/e)$. With $t$ uniform on $[-h,T]$, each such occurrence contributes to the window $(t,t+h]$ for a set of starting heights of length $h$. Thus $\mathbb E_t K_T(t)=hF(T)/(T+h)$. For $h=o(T)$ the strong endpoint requires $\mathbb E_t K_T(t)=o(h)$. An upper bound of constant order on $\Pr_T(L|d|>1/2)$ leaves this sharper count open. Building a sheet from those window counts also requires an endpoint-indexed reward and a joint functional limit for its rows. [Exact dyadic endpoint and detector](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/#dyadic-endpoint)


## Direct identification of the orbit field

For a compact endpoint set $K$, use $a=2xn^{-1/3}$, $b=1+2yn^{-1/3}$, and descend from row $n$ to row 1. The orbit field is
$$
S_T^O(x,y)=n^{1/6}\big(P_n(W;a,b)-2\sqrt n-2(y-x)n^{1/6}\big).
$$
On every fixed compact, the paths lie inside the three-unit mesh interval for all sufficiently large $T$. One cell affects a bounded 1-Lipschitz test of this field by at most its angular displacement times $\sqrt{2}\,n^{1/6}/\sqrt m$. The first $D=3nm$ primes have a uniform $O(1/\log T)$ nonconstant character bound on the cube with $J=n^4$. Thus tensor Fejér smoothing and the finite Fourier expansion compare the actual and Haar field expectations with error
$$
O\!\left(\frac{D n^{1/6}\log(2+J)}{\sqrt m\,J}
       +\frac{(2J+1)^D}{\log T}\right)=o(1).
$$
For the squared kernel of half the bandwidth the first geodesic moment is $O(1/J)$, so the smoothing contribution improves from $O(n^{-4/3}\log n)$ to $O(n^{-4/3})$. This is a statement about tests of the growing prime field; generic fixed-scale transport has its own quantifiers. [Exact empirical-to-Haar bound](../Analysis/ActualPrimeFieldAiryTransfer.lean)

Under product Haar the steps are independent, bounded, centered and have variance one. Couple each row of $3m$ partial sums to Gaussian partial sums using Komlós–Major–Tusnády, integrate the exponential error tail, and fill the continuous time mesh with independent Brownian bridges. The expected uniform error in each normalized row is $O(\log(2+m)/\sqrt m)$. Each row is entered and exited once per path. The resulting error in the rescaled compact field is $O(n^{7/6}\log(2+m)/\sqrt m)=o(1)$. Theorem 1.3 of Dauvergne–Ortmann–Virág identifies the remaining Brownian field limit with the parabolic Airy sheet in the displayed calibration. The triangle inequality for bounded Lipschitz expectations proves the orbit marginal limit. In Lean, `orbit_and_minimum_of_strong_rows` discharges the arithmetic comparison and takes the row coupling and Brownian limit as inputs. [KMT, Theorem 1](https://www.renyi.hu/~major/articles/KMT2.pdf) · [DOV, Theorem 1.3](https://arxiv.org/pdf/1812.00309#page=3)

## Convergence and recovery

The [field-only comparison proof](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/orbit-limit) identifies the Compact Orbit field on every compact with the Brownian Airy-sheet law in the limit. At a common zero and a common prime allocation the mean-square estimate above yields the diagonal triple and the pointwise minimum. The [signed legal-projection rectangle](ParetoMacroscopicResidual.lean) supplies a separate RH test. Each of its two quarter-height slab sums tends to one quarter of the first-site defect. Their inner product tends to one sixteenth of its squared norm. Thus an arbitrarily small cofinal one-sided upper bound on that signed rectangle is equivalent to RH. The occurrence-averaged field estimate does not provide this arithmetic upper bound. [Actual sampling and legal recovery](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/recovery)
