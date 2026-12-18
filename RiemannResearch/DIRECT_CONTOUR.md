# One fixed contour frequency recovers the count under RH

**18 December 2026.** With RH as the standing hypothesis, every fixed nonnegative frequency works at all heights for the local counting formula. The older cubic test at a growing frequency remains an equivalence. The exact right-edge cancellation and a second test with three fixed frequencies hold without RH.

## The reading

Let $P(v,-u)$ denote the inclusive rectangular prefix `finiteMarkedPrimePrefix 4 1 v (-u)`. Only the upward Euler edge is truncated at 4. In particular, this is **not** a sum over the primes up to 4. The left edge and both horizontal edges are still present. Let $E(v,-u)$ be the signed discarded series `markedPrimeTail 4 1 v (-u)`. For $v\ge1$ and $u\ge0$ the exact equation is

$$
P(v,-u)+E(v,-u)=\sum_{0<\gamma\le v} e^{u(1/2-\beta)} e^{-iu\gamma}.
$$

Write $N(T)$ for the number of positive ordinates through $T$ with multiplicity. Put

$$
W_{T,u}(v)=[1+iu(v-T)]e^{iuv},\quad
F(T,u)=\Re\int_1^T W_{T,u}(v)P(v,-u)\,dv,
\quad E_T(u)=\Re\int_1^T W_{T,u}(v)E(v,-u)\,dv .
$$

The antiderivative $(v-T)e^{iuv}$ vanishes at the upper endpoint. For each jump at $\gamma$, the lower endpoint produces $(T-\gamma)e^{iu\gamma}$. The two phases cancel. This proves the full complex integral is real and gives

$$
F(T,u)+E_T(u)=\sum_{0<\gamma\le T}(T-\gamma)e^{u(1/2-\beta)}.
$$

No tie is divided out. Each occurrence exactly at $T$ has zero weight. This is `tapered_full_integral` and `tapered_rectangle_identity` in [TaperedPrimeRectangle](Analysis/TaperedPrimeRectangle.lean). The uniform bound is $|E_T(u)|\le T R_2(1+uT)$ with $R_2$ the explicit `markedPrefixRadius 2`.

## Why the criterion works

Take $u=(\log T)^2$. Under RH, the positive sum is at most $TN(T)$. Since $N(T)=O(T\log T)$, the sum plus the absolute error is at most $T^3$ eventually. If RH fails, reflection supplies one fixed $\beta=1/2-d$, $d>0$, at a positive ordinate $\gamma$. Its contribution $(T-\gamma)e^{d\log^2T}$ alone eventually exceeds $T^3+|E_T(u)|$. Consequently

$$
\mathrm{RH}\iff F(T,(\log T)^2)\le T^3\quad\text{for arbitrarily large } T .
$$

The declaration is `cofinal_tapered_rectangle_iff_RH`. Its forward implication already holds eventually under RH by `eventually_tapered_rectangle_le_of_RH`.

## Every frequency under RH

Write $A(T)=\sum_{0<\gamma\le T}(T-\gamma)=\int_1^T N(v)\,dv$ and $q=e^{-3u/2}$. Count each occurrence. Throughout this section $T\ge1$ and $u\ge0$.

**Exact tail law without RH.** [TaperedRectangleTail](Analysis/TaperedRectangleTail.lean) proves

$$
E_T(u)=q E_T(0),\qquad
|E_S(u)-E_T(u)|\le \frac{q}{4\pi}(S-T)\quad(S\ge T).
$$

To see the cancellation, put $B_u(v)=E(v,-u)$. The omitted Euler coefficients are absolutely summable. Differentiating the kernels gives $e^{iuv} B_u'(v)=q B_0'(v)$. The derivative of $(v-T)(e^{iuv}B_u(v)-qB_0(v))$ is therefore $W_{T,u}(v) B_u(v)-qB_0(v)$. Both endpoint values vanish since $B_u(1)=0$. At zero frequency the cutoff-four prefix correction has norm at most $1/(4\pi)$, giving the increment estimate.

**Consequences of RH.** [TaperedRectangleCount](Analysis/TaperedRectangleCount.lean) uses RH explicitly to set every $\beta=1/2$. Simultaneously at all these heights and frequencies,

$$
F(T,u)=A(T)-q E_T(0),\qquad |F(T,u)-A(T)|\le\frac{q(T-1)}{4\pi}.
$$

Thus $|F(T,u)|\le (T-1)(N(T)+q/(4\pi))=O(T^2\log T)$ uniformly in $u$. One height threshold works for the two-sided cubic bound over the whole half-line of frequencies. At $u=(\log T)^2$ the absolute error decreases faster than every inverse power. Two raw observations at one height give $A(T)=(F(T,u)-qF(T,0))/(1-q)$ for every $u>0$.

**Count from a single fixed frequency.** For each $T\ge1$ there is a $b>T$ such that for every $T<S<b$ and every $u\ge0$,

$$
\left|\frac{F(S,u)-F(T,u)}{S-T}-N(T)\right|\le\frac{q}{4\pi}<\frac12.
$$

Indeed choose $b$ so the inclusive cutoff is unchanged on $[T,b)$. The area increment is $(S-T)N(T)$ and the tail estimate is proportional to $S-T$. Round to the nearest integer. All occurrences at $T$ count in this right slope although their weight at $T$ is zero. Hold the frequency fixed across the two heights. The theorem supplies no universal step size. With numerical errors bounded by $\eta_T,\eta_S$, the extra slope error is at most $(\eta_T+\eta_S)/(S-T)$, which must fit the rounding margin. No simplicity or spacing hypothesis enters.

## A fixed three-frequency test without the tail

[TaperedRectangleContrast](Analysis/TaperedRectangleContrast.lean) keeps $u>0$ fixed. Put $x_\rho=u(1/2-\beta)$, $w_\rho=T-\gamma$, and $M=F(T,u)+E_T(u)$. Reflection with multiplicities gives

$$
2(M-A(T))=\sum w_\rho(e^{x_\rho/2}-e^{-x_\rho/2})^2.
$$

Since $q(2u)=q(u)^2$, three finite readings cancel the signed Euler error exactly. The resulting identity is unconditional.

$$
\begin{aligned}
C(T,u)&=F(T,2u)-(1+q)F(T,u)+qF(T,0)\\
 &=\sum w_\rho(e^{x_\rho}-1)^2 + (1-q)(M-A(T))\ \ge 0 .
\end{aligned}
$$

Under RH this vanishes identically. Conversely, any fixed displaced zero contributes a lower bound $(T-\gamma)(e^{x_\rho}-1)^2$ for all $T\ge\gamma$. Thus RH is equivalent to $\liminf_{T\to\infty} C(T,u)/T=0$ for any one fixed positive step $u$. The formal statement uses arbitrarily large heights for each positive tolerance. The test retains the other three contour edges. Proving the smallness condition independently would still require an arithmetic estimate.

## Comparison with the reflected prime passage

Let $D(T)$ be the maximum of $|\beta-1/2|$ through height $T$, adjoining 0, and $D=\sup_T D(T)$. The passage and contour definitions agree by `maximalDisplacement_eq_iSup`. For all sufficiently large $T$, [TaperedRectangleGrowth](Analysis/TaperedRectangleGrowth.lean) proves

$$
D(T-1)\le \frac{\log(1+T^3+F(T,(\log T)^2))}{(\log T)^2}
\le D(T)+\frac{4}{\log T}.
$$

The offset absorbs the signed error. The lower test loses exactly one unit of height. The ratio tends to $D$, even without a maximizing zero. For either order and every diverging row schedule, its difference from the normalized logarithm of the reflected origin maximum tends to zero by `taperedRectangleRate_sub_passage`. An ordinary weak limit of the unmarked edge is not used.

## Two alternative measurements

[First exit](THEOREM_CATALOG_NEGATIVE_RECTANGLE_20261212.md) allows arbitrary prescribed frequencies tending to infinity, at the price of testing every height interval. It uses the raw finite rectangle at regular endpoints for the obstruction.

[ShortPowerRectangle](Analysis/ShortPowerRectangle.lean) instead tests a single upper endpoint and a short list of frequencies. Set $L=\lfloor T e^{-\sqrt{\log T}}\rfloor$ and $P_m=\Re P(T,-m\log^2T)$. Either of the following cofinal bounds is equivalent to RH.

* $P_m\le T^2$ for every $1\le m\le L$.
* $\sum_{1\le m\le L}\max(P_m,0)\le T^2$.

For a left witness at distance at least $2\delta$, scale all atoms by the largest modulus. At most $L/8$ copies have left displacement above $\delta$ by the actual Ingham tail. Some real power sum on those copies exceeds $1/4$ by `DiskPowerDetection.one_sided_peak`. Each omitted copy costs at most $e^{-\delta\log^2T}$ after normalization. The proof retains the complement in `scaledResidue_power_sum` and estimates it in `peak_with_complement`. The decisive inequality in `short_landau_peak` rules out both upper bounds. On RH the whole positive-part sum costs at most $L(N(T)+R_2)=o(T^2)$.

### Allowing exceptional powers

The [count criterion](SHORT_POWER_EXCEPTIONS.md) allows $e^{\sqrt{\log T}}$ readings of unrestricted size. Every remaining reading can use the larger threshold $T^2\exp(m(\log T)^{3/2})$. Establishing this count bound cofinally would prove the original quadratic bound. The capped part costs $o(T^2)$ unconditionally, with the full signed overflow retained. The required count bound is open.

## What would require independent estimates

Preserve the signed horizontal and left edges together until after the weighted integration. The unconditional bound for the upward-edge error already fits the cubic allowance. Replacing the other three edges by the positive zero sum and then bounding that sum by the count would assume the conclusion. The independent [finite Gaussian prime test](HeatPrimeTest.md) removes those edges analytically, but still needs a uniform prime lower bound.

## Exponential weighting

For the same diverging row schedules and every multiplier tending to infinity, the exponentially tilted mean at that multiplier times log N(T) differs from the contour rate by a quantity tending to zero. This is `taperedRectangleRate_sub_edgeTiltMean`. It uses the finite entropy bound for [the reflected passage](THEOREM_CATALOG_CONTOUR_PASSAGE_20261212.md). Thus the three quantities measure the same displacement. A proof of any one vanishing would suffice.
