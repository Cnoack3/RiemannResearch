# Integrated counting error and indexed zeta spacings

The signed contour with its right-edge prime series truncated gives a sufficient approximation for indexed spacing tests. Its remaining edges are exact. The approximation estimate and transfer are proved in Lean. The joint sine-Palm Fourier values and pointwise coverage of horizontal marks remain open.

## What the finite count controls

Take the $M$ chronological positions $x_0\le\cdots\le x_{M-1}$ in $[a,b]$ and their inclusive count $C(s)=\#\{j<M:x_j\le s\}$. For an integrable real reading $A$ let

$$
\ell_j(z)=\min(1,\max(z-j,0)),\qquad
Y_j(A)=b-\int_a^b\ell_j(A(s))\,ds.
$$

The indices are zero-based. The count uses every occurrence of a multiple zero. Its level $\ell_j(C(s))$ is the indicator of $x_j\le s$, even when several ranks jump together. Thus $Y_j(C)=x_j$ including at $a$ and $b$. The $Y_j(A)$ are nondecreasing and lie in $[a,b]$. The input $A$ can be signed and nonmonotone. Before estimation the signed difference is

$$
Y_j(A)-Y_j(C)=\int_a^b [\ell_j(C(s))-\ell_j(A(s))]\,ds.
$$

At each $s$ the level differences all have the same sign. Their absolute values sum to the absolute difference between the two counts clipped to $[0,M]$. Integrating gives

$$
\sum_{j<M}|Y_j(A)-x_j|\le E,\qquad E=\int_a^b|A(s)-C(s)|\,ds.
$$

Extending the reading by zero below $a$ and by $M$ above $b$ gives the same error integral over the entire real line by `complete_error_eq`.

The [inverse and contraction](Analysis/ClippedCountReconstruction.lean) follow Christian Noack's clipped-level argument. The two-reading contraction also applies to arbitrary integrable $A,C$. For the [Fourier comparison](Analysis/AriasRodgersPrimeRanks.lean) use $n=N+1$ root labels and $k=d+1$ forward coordinates. The root at $N$ uses the last successor $N+d+1$. Hence $M\ge n+k$ suffices when reconstructing the entire sample. There is no discarded endpoint block. For each frequency,

$$
|\widehat\mu_Y(\xi)-\widehat\mu_x(\xi)|\le 2\|\xi\|_1 E/n.
$$

The proof sums the root errors and the errors at each forward offset separately. Each shifted index set is a subset of the available prefix. The factor 2 accounts for the two sets. With a fixed exact prefix of $r$ labels and $M$ reconstructed labels the requirement is $r+M\ge n+k$. The prefix contributes zero rank error, even when a block straddles the cut. The theorem `conditionIV_iff_integrated_count` needs only $E=o(n)$ for each fixed dimension. It allows the readings and the integration intervals to depend on the dimension and the sample size.

## A signed contour that meets the budget

Fix a lower contour height $B>0$ below the first zero. Write $P_X(t)$ for the right limit of the real part of `truncatedPrimeRectangle X B t 0`, extended by zero below $B$. For $t\ge B$ the exact identity is

$$
P_X(t)-N(0,t)=
\Re\left[\frac{1}{2\pi}\sum_{m>X}\frac{\Lambda(m)}{m^2}
                   K(B,t,-\log m)\right].
$$

Here $K(B,t,\omega)=\int_B^t e^{i\omega v}\,dv$. For $X\ge 1$ the omitted terms have $m\ge2$. The kernel bound $2/\log m$ cancels the logarithm in $\Lambda(m)\le\log m$. The summable majorant $2/m^2$ gives continuity of the tail and

$$
|P_X(t)-N(0,t)|\le 1/(\pi X)
$$

for every real $t$. This uses the [complete right-limit convention](Analysis/LandauPrimeCountingWindow.lean) and the [signed truncation identity](Analysis/PrimeRectangleTruncation.lean). The [new frequency-zero bound](Analysis/TruncatedPrimeCountingWindow.lean) preserves the left vertical integral and both horizontal integrals. The analytic contour information in those terms explains why even $X=2$ suffices for rounding the prefix. A numerical implementation would need enclosures for them. No prime polynomial by itself has been shown to satisfy this estimate.

Let $U(t)=\vartheta(t)/\pi$. The [gamma Stirling estimate](Analysis/RiemannSiegelUnfolding.lean) provides a fixed $H\ge1$ with $B\le H$ such that $U$ is strictly increasing on $[H,\infty)$. With $r=N(0,H)$, obtain the first $r$ labels and the last required height by the half-integer crossings of $P_2$. Set $T=\max(H,\gamma_{N+d+1})$ with zero-based labels. Retain the entire jump at $T$, so $M=N(0,T)-r$ labels are available beyond the base. At $s=U(t)$, $H\le t\le T$, the exact unfolded tail count is $N(0,t)-N(0,H)$.

For a prime $p$, set $L_p=2\pi/\log p$. The physical windows $(H+(m-1)L_p,H+mL_p]$ partition the entire real height line, indexed by $m\in\mathbb Z$. The [modular map](RH/PrimePhaseWindows.lean) identifies one representative of each first-coordinate residue in every window. Summing the signed increments of the same $P_X$ over all complete windows and the final partial window gives exactly $P_X(t)-P_X(H)$. This cancellation depends on reusing the same readings at the shared endpoints. Independent window errors require their own bound.

The [unrounded reading on the theta chart](Analysis/AriasRodgersTruncatedRanks.lean) has integrated error

$$
E\le 2[U(T)-U(H)]/(\pi X).
$$

The two terms come from the query and the base. With $X=\lceil U(T)-U(H)\rceil+2$ one gets $E\le2/\pi$ and the explicit finite Fourier discrepancy $4\|\xi\|_1/(\pi n)$. These are exact-theta bounds, independent of the prime period and of the number of windows. The inversion and the endpoint selections are mathematical definitions using integrals, one-sided limits and infima.

## How Selberg can be applied over the whole line

A global density bound controls the following specific modification of the signed reading. For each selected exterior copy after $H$, postpone its occurrence to the right endpoint of its physical modular window, clipped at $T$. Let $u_i$ and $v_i$ be the original and postponed unfolded positions. Occurrences in the initial segment have zero delay. The prefix difference for one copy is $\mathbf 1_{[u_i,v_i)}(s)$. The entire perturbation $D(s)$ vanishes at each modular endpoint. Its exact cost is

$$
\int_{\mathbb R}|D(s)|\,ds=\sum_{i\in\mathcal E_T}(v_i-u_i)
    \le K L_p\log(T+3)\,\#\mathcal E_T .
$$

The [whole-line estimate](Analysis/ModularWindowDensityTransfer.lean) uses the gamma derivative bound for the last inequality. It covers all physical windows with **one** count of the exterior copies through $T$. Permanently deleting a copy would change the cumulative count in subsequent windows. Postponement restores its mass at a specified boundary. The construction uses the actual horizontal marks to select the copies. It gives a stability result for that selection and does not supply a method for determining the marks from a short polynomial.

For a fixed prime $p$, the required condition is $\#\mathcal E_T=o(T)$. At the actual successor endpoint, $T(1+\log(T+3))=O_d(n)$ by `successorTop_scale`. Thus the cost divided by $n$ tends to zero. The added perturbation and the original contour truncation fit in the same integrated budget.

| Global estimate | Half-width about $\Re s=1/2$ | Lean status |
| --- | --- | --- |
| Ingham with a diverging margin $g(T)$ | $\big((9/4)\log\log T+(3/4)g(T)\big)/\log T$ | `conditionIV_iff_ingham_windows` uses the proved reflected exterior bound $O(T e^{-g(T)})$. |
| Selberg at slope $a>0$ | $(\log\log T+g(T))/(a\log T)$ | `conditionIV_iff_selberg_windows` takes `UniformSelbergDensity a`. Its one-logarithm prefactor is absorbed by $\log\log T$ in the width. |
| The same Selberg width for $0<a\le4/9$ | $(\log\log T+g(T))/(a\log T)$ | `selberg_smallExterior_of_le` proves the needed count at this width via Ingham. `conditionIV_iff_classical_selberg_windows` specializes to $a=1/4$. |

In the table $g(T)\to+\infty$. For a shrinking band one can take $g(T)=\log\log T$. The threshold $4/9$ comes from $(4/3)/a\ge 3$ in the existing Ingham estimate with its cubic logarithmic prefactor. This deduction establishes a count at the moving edge. It leaves the full uniform Selberg estimate at a prescribed sharper slope as an explicit input. With Baluyot’s normalization $a=2\theta$, the external result gives $0<a<8/7$. The repository’s `ConreyBaluyot2017` is a hypothesis for that literature result.

## What the short-window results control

The [Selberg second moment](Analysis/SelbergShortWindowMeanSquare.lean) takes an unshifted physical remainder bound of order $T$ as a hypothesis and deduces a bound on increments. The [fourth moment](Analysis/SelbergShortWindowFourthMoment.lean) and its [logarithmic-loss provider](Analysis/SelbergFourthLogLoss.lean) serve a similar purpose. The following scale calculation explains the missing estimate if one uses a short polynomial for the entire prefix.

On $[T,2T]$ an aligned residual $R(t)$ contributes $\int |R(t)|U'(t)\,dt$ to the unfolded error. By the derivative bound and Cauchy–Schwarz this is at most
$$
O\!\left(\log T\,\sqrt{T\int_T^{2T}|R(t)|^2\,dt}\right).
$$
A mean-square bound $O(T)$ gives $O(T\log T)$, the order of the number of labels. A bound $o(T)$ would be sufficient, as would direct $o(T)$ physical $L^1$ control on each dyadic range with the prefix aligned. Bounds on increments alone leave an additive constant undetermined. A constant residual of one has zero increments and integrated unfolded error equal to the length. This assessment concerns what follows from the stated estimates. It gives no lower bound for the actual residual. The signed contour estimate above bypasses this issue by retaining the boundary contributions.

## Independent obligations

1. **Open.** Evaluate the reconstructed joint Fourier means at the sine-Palm values for all fixed dimensions and frequencies. `gueSpacings_iff_modular_contour` requires both the specification of the Palm law and the actual arithmetic comparison. A first test is the empirical first-gap transform at a nonzero frequency. The uniform truncation bound eliminates one source of error in that test.
2. **Open.** For a construction solely from a short prime polynomial, approximate the remaining contour terms with an aligned integrated error $o(n)$, or establish sufficient cancellation directly in the Fourier tests.
3. **Open.** For pointwise RH, cover every actual marked occurrence in a supported stationary law or prove an independent pointwise certificate. [The density-one implication](Analysis/AriasRodgersFirstGapDensity.lean) does not provide this coverage. A partition of the height line locates every ordinate, and the normalized estimates allow finitely many exceptional marks.

## Sources

- [Arias de Reyna and Rodgers, Theorem 2(iv) and §5.2](https://arxiv.org/html/2311.13441v2#S5.SS2) for the target law and exact unfolding.
- [Goldston, Theorem 8, (10.5)](https://arxiv.org/pdf/math/0412313) for the classical global prime-polynomial moment estimate.
- [Baluyot, Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320) for the one-logarithm density exponent and its historical normalization.
- [Chourasiya and Simonič, Corollary 1](https://arxiv.org/abs/2507.15184) for the published Ingham-type estimate. The Lean proof uses the repository’s [wide exterior estimate](Analysis/SignedPrimeWideBandPairs.lean).
