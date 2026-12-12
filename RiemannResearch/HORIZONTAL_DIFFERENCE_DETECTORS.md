# Horizontal differences and the price of deleting a zero

## The shortest detector

Use the positive-height prefix of the actual zeros, with one label per analytic occurrence. Write $\rho_i=\beta_i+i\gamma_i$, $N=N(T)$ and $D_T(r)=\#\{i:|\beta_i-1/2|>r\}$. Choose a symmetric nonnegative matrix $K_{ij}=K(\gamma_i,\gamma_j)$ with each row summing to one. An explicit choice gives each of the $H_\gamma$ labels at the same ordinate mass $1/H_\gamma$, and other labels mass zero. Empty cutoffs are harmless.

Define the pair statistic without a reference to the critical line by

$$
P_K(T,d)=\sum_{i,j} K_{ij}\mathbf 1_{\{|\beta_i-\beta_j|>2d\}}.
$$

**The finite comparison is uniform over all these matrices.**

$$
\frac12D_T(2d)\ \le\ P_K(T,d)\ \le\ 2D_T(d).
$$

For the upper bound, either endpoint of a separated pair must lie outside the strip of half-width $d$. Sum the two indicators using the row and column sums. For the lower bound, reflection in the second label preserves the ordinate and multiplicity. If $|\beta_i-1/2|>2d$, then at least one of $|\beta_i-\beta_j|$ and $|\beta_i+\beta_j-1|$ exceeds $2d$. Average the two indicators. The factor $1/2$ is attained by equal weights on one reflected pair at one height with $0\le 2d<|\beta_i-1/2|$.

A single fixed off-line zero of order $m$ forces $P_K(T,d)\ge m$ for every $T$ above its height once $2d<|\beta-1/2|$. Consequently for any $T_j\to\infty$, $d_j\ge0$ tending to zero, and any admissible $K_j$,

$$
\mathrm{RH}\quad\Longleftrightarrow\quad
P_{K_j}(T_j,d_j)<1\quad\text{for infinitely many }j.
$$

The absolute inequality is open. The proof uses positivity and reflection and allows repeated critical zeros. At $d=0$ the same-height choice gives the exact diagonal subtraction

$$
P_K(T,0)=N-\sum_{\rho}\frac{m_\rho^2}{H_{\Im\rho}},
$$

where the sum is over distinct complex roots. This weights each height by its own mass and avoids a moment bound on crowded ordinates.

## The unconditional range

Write $L=\log T$ and $d_g=((3/2)\log L+(3/4)g)/L$. The repository's Ingham count gives $P_K(T,d_g)/N\ll e^{-g}$ uniformly for $g\ge0$. This is the narrower density edge. Under a one-log Selberg count of slope $a$, the corresponding bound is $O(e^{-aLd})$.

For $g(T)\to\infty$ only the mass

$$
\frac{1}{N}\sum_{i,j}K_{ij}\mathbf 1_{\{0<|\beta_i-\beta_j|\le2d_g\}}
$$

remains for critical-line density one. Its convergence to zero is equivalent to that density, by subtraction at $d=0$. Simplicity would require a separate argument. For RH the absolute test must reach one, before division by $N$. Taking $g$ large enough to offset $N$ in the unconditional estimate would prevent $d_g$ from tending to zero.

## What a last-passage observable can predict

If $f(1-\overline\rho)=-f(\rho)$, reflection gives

$$
\sum_{i,j}K_{ij}(f_i-f_j)^2=2\sum_i f_i^2.
$$

For a predictor $G_{ij}=G(\gamma_i,\gamma_j)$, simultaneous reflection changes only the sign of $\beta_i-\beta_j$. Thus

$$
\sum K_{ij}(\beta_i-\beta_j-G_{ij})^2
=2\sum_i(\beta_i-1/2)^2+\sum K_{ij}G_{ij}^2.
$$

Any predictor using only the two ordinates, even an adaptively chosen transformation of their prime-phase passage arrays, is covered. The zero predictor attains the minimum. An edge law for such arrays alone supplies no decrease in this residual. A mark-sensitive quantity, such as the difference between the full complex Mellin row and its reflected row, can distinguish the two members of a reflected pair.

## The unweighted statistic

For comparisons requiring the original ordered pair count, let $D$ be arbitrary marked occurrences, $\delta=|D|/N$, and $F$ a 0–1 mask of tied distinct labels touching $D$. Use a translated window of width $h=2\pi/L$, with total count $W$ and marked count $V$. Every tied pair has overlap length exactly $h$ at sufficiently high cutoffs. The number of eligible pairs is at most

$$
W(W-1)-(W-V)(W-V-1)=2VW-V^2-V.
$$

Subtract $2JV$ with $J$ a nonnegative integer. For $W\le J$ the remainder is nonpositive. For $W>J$ put $m=W-J$. The remainder is at most $m(m-1)$ because the difference equals $(m-V)(m-V-1)\ge0$ for integral $m-V$. The bound is attained when $V=m$ and every eligible pair occurs. Consequently

$$
h\sum F_{ij}\le 2Jh|D|+\sum_{k\ge1}2k\,\mathrm{meas}\{t:W(t)>J+k\}.
$$

Assume $\mathrm{meas}\{W>k\}/T\le Bq^k$ for all integer $k\ge0$, uniformly beyond one height cutoff, with $q=e^{-c}$ in $(0,1)$. The geometric sum gives the finite estimate

$$
\frac{\sum F_{ij}}N\le 2J\delta+\frac T{hN}\frac{2B}{(1-q)^2}q^{J+1}.
$$

This **preserves the entire count-tail exponent**. A fourth-moment Cauchy–Schwarz step would replace $c$ by $c/2$. Also $T/(hN)\to1$. For a uniform bound use $T/(hN)\le2$ eventually and write $A=2B/(1-q)^2$. The cost $C_J=2J\delta+2Aq^{J+1}$ has forward difference $2(\delta-A(1-q)q^{J+1})$. Thus for $A,\delta>0$ an optimal integer cutoff is

$$
J_*=\max\left(0,\left\lceil c^{-1}\log\big(A(1-q)/\delta\big)-1\right\rceil\right).
$$

For $\delta=0$ the mask vanishes, and for $A=0$ take $J=0$. If $\delta\le B_0 e^{-x}$ with $x\ge0$, taking $J=\lfloor x/c\rfloor$ already gives $2(B_0x/c+A)e^{-x}$. This retains the full density exponent at cost of one linear factor. The estimates apply to the distinct-root correction and to separate copies at a multiple root.

## Input and continuation

The external analytic input for the unweighted estimate is the dyadic argument increment tail in the exact discrepancy convention. Simonič, Trudgian and Turnage-Butterbaugh, [§5, equation (50) p. 20 and Lemma 8 pp. 21–22](https://arxiv.org/pdf/2010.10675#page=20), use the usual $S$ argument convention. Their prefactor is $e^4$ and their exponent is $\kappa=2/(3e\omega_0)>6.459\cdot10^{-7}$ with $\omega_0=e^{12.8471}$ from Corollary 2 p. 9. At $\eta=2$, $2h(U,\eta)=2\pi/\log(U/(2\pi))$. Obtain the normalized count tail by bounded gamma drift, monotonicity of widths for $U\le T$, clipping the upper endpoint and summing dyadic intervals down to a fixed head. If the drift bound is $D$ on blocks $U\ge H$ and the count up to $2H+1$ is $M$, the proof allows $B=\max\{2e^{\kappa M},e^{4+\kappa D}\}$ with $c=\kappa$. The head vanishes above its local count. The exact discrepancy differs from the standard path argument by a constant at good heights, by the repository theorem `MovingOrdinateArc.eventually_contourArgument_normalization`. The bad endpoints and their translates form null sets. This leaves the analytic tail estimate itself as an input.

The pre-existing Selberg remainder or Tsang moment hypotheses give a second route. If the $2k$-th moment of the increment on $[U,2U]$ is at most $U[A(k+D)]^{2k}$ for $k\ge1$ and $A>0$, choose $k=\lfloor r/(eA)-D\rfloor$ when this is positive. Markov gives $Ue^{-2k}\le Ue^{2(D+1)}e^{-2r/(eA)}$. For all smaller levels the same expression bounds $U$. The repository's dyadic argument upper bound allows $D=\log(2+4\pi)$ at this width eventually. The weighted difference detector above uses none of these assumptions.

The density estimate used upstream is Chourasiya and Simonič, [An explicit form of Ingham's zero density estimate](https://arxiv.org/abs/2507.15184). A useful next problem is to control the short horizontal difference sum through a signed zero-side identity while preserving the inverse horizontal multiplicity. Any claim of RH needs absolute error below the reflected-pair floor and cannot use only a vanishing normalized loss.
