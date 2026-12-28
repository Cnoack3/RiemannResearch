# The gap and center at shift two

Source material is the user's *Prime powers, zeta ordinates and the twin-prime surplus*, pp. 16–19 and 30, equations (I)–(N), and the gamma calculation in the page 31 supplement. Here $X$ is a positive integer. An occurrence of a zero is counted once per unit of multiplicity.

## The question

Write $P_X$ for the sum of $\log p\log(p+2)$ over twin starts in $(X,2X]$, and let $\Delta_X$ count those starts. In the manuscript $\mathscr O_X$ is a sum over distinct indices, whereas $\mathscr B_X$ is the negative of the index diagonal. The sign matters. The desired inequality is
$$
\limsup_X\mathscr O_X/X>b_\theta.
$$
This is open. We prove an exact relation with an alternative sum made solely from positive ordinates. We also sharpen the lower estimate in the manuscript at finite scale.

## A gap multiplier on actual ordinates

Use $u=\log n$, $v=\log(n+2)$, $D=x-y$, $c=(x+y)/2$. For any integer $q>2$ use the complex kernel
$$
K_q(x,y)=\exp(i[D(u+v)/2-c(v-u)])(1-q^{-iD}).
$$
It vanishes even when different occurrences share the same height. For fixed $X\ge q$, set
$$
R_q(X,T)=\frac{4\pi^2}{T^2}\sum_{X<n\le2X}\sqrt{n(n+2)}
\Re\sum_{0<\gamma_i,\gamma_j\le T} K_q(\gamma_i,\gamma_j).
$$
Expanding the multiplier gives the difference of two products of single-frequency sums. The first product has frequencies $u,v$. The second has $u-\log q,v-\log q$. For fixed integers $n>q$ the rational-frequency limit of $T^{-1}\sum_{0<\gamma\le T}\exp(i\gamma\log(n/q))$ is zero unless $q\mid n$, in which case it is $-\Lambda(n/q)/(2\pi\sqrt{n/q})$. This is the repository theorem `ActualZeroOrdinate.tendsto_rational_ordinate_div_vonMangoldt`. The two shifted frequencies cannot both have nonzero limits, since this would force $q\mid 2$. Therefore
$$
\lim_{T\to\infty} R_q(X,T)=
\sum_{X<n\le2X}\Lambda(n)\Lambda(n+2).
$$
This proof is unconditional. The fixed block is essential. It does not assert uniform convergence at any prescribed height $T(X)$. The right side includes proper prime powers. Their contribution divided by $X$ tends to zero by `TwinPowerTransfer.leakage_zero`. The weight replacement for primes uses the upper sieve in `TwinDivisorProgressions.weights_vanish`.

Put $r_q(X)=\lim_{T\to\infty}R_q(X,T)/X$ for $X\ge q$. The definitions in Lean use a real limsup, and a separate theorem supplies convergence of the height limit. Then
$$
\limsup_X r_q(X)=\limsup_X\frac{\log^2 X}{X}\Delta_X=:L\ge 0 .
$$
No Hardy–Littlewood asymptotic or lower bound for prime pairs is used.

## Returning to the smooth statistic

Extend the manuscript rows by zero to omitted perfect-power rows. Denote the distinct-index and negated index-diagonal rows by $O(X,n)$ and $D(X,n)$. The formal transfer uses the two explicit inputs
$$
|O(X,n)-D(X,n)-\mathbf 1_{n,n+2\ \mathrm{prime}}\Lambda(n)\Lambda(n+2)|\le\epsilon_X,\quad
\epsilon_X\to0,\qquad \frac1X\sum_n D(X,n)\to b_\theta.
$$
The paper obtains the first using (I) and the product error, and the second by (L) and Riemann summation. The Lean transfer keeps them as hypotheses. The average row error is at most $\epsilon_X$. After the sieve weight replacement,
$$
\limsup_X\frac{\mathscr O_X}X=b_\theta+L.
$$
With Dirichlet GRH the repository's proper-divisor identity gives, for every fixed $C\ge0$,
$$
\limsup_X\frac{\mathscr O_X}X+
\liminf_X\frac{R_D-F_D(C)}X=b_\theta+2\log 2-1.
$$
Here $D=\lfloor\sqrt X/\log^6 X\rfloor$ and $F_D(C)$ is the lower comparison in the paper. The inequality $\liminf(R_D-F_D(C))/X\le 2\log 2-1$ gives precisely $L\ge0$. Equality would force $\mathscr O_X/X\to b_\theta$ and is compatible with these bounds.

## Finer asymptotic for the original diagonal (paper proof under RH)

Use the notation of (I)–(L), in particular $A=4X$, $a_j=1/2+2j$, $d_n=\log(1+2/n)$, $r_n=\sqrt{n(n+2)}$, $g=\mathcal F^{-1}(-u^2\theta(u)/2)$ and $w_A(t)=(t^2+1/4)g(t/A)/A^3$. Define
$$
\beta(t)=\frac{\pi^2t}2\int_0^\infty y^4e^{-8y/t}g(-iy)^2\,dy,
\quad b_\theta=\int_1^2\beta(t)\,dt,
\quad d_\theta=\int_1^2\beta(t)t^{-1/2}\,dt>0.
$$
Equation (L) gives $B_n=4\pi^2r_n\sum_{j\ge1} e^{-a_jd_n}w_A(-ia_j)^2$. Set $t=n/X$, $y=a_j/A$. Then
$$
w_A(-ia_j)^2=A^{-2}(y^2-1/(4A^2))^2 g(-iy)^2,\quad
Ad_n=8/t+O(X^{-1}),\quad r_n/A=t/4+O(X^{-1}).
$$
The scaled summand and its first $y$ derivative are dominated by $C(1+y)^6 e^{-y}$ since $Ad_n\ge3$ and $|g(-iy)|+|g'(-iy)|\ll e^y$. The mesh $2/A$ thus gives an error $O(1/A)$ in the Riemann sum by integrating the absolute derivative on each cell. The same majorant controls changing $Ad_n$ to $8/t$ by the mean value theorem. The omitted initial segment has length $O(1/A)$. Hence $B_n=\beta(n/X)+O(X^{-1})$ uniformly. The function $\beta$ has bounded derivative on $[1,2]$ by differentiation under the integral.

Over all rows the sum is $b_\theta X+O(1)$. The two deleted square families $n=m^2$ and $n=m^2-2$ are disjoint for large $X$. Each removes
$$
\sqrt X\int_1^{\sqrt2}\beta(v^2)\,dv+O(1)
$$
by the same mesh estimate. The shift by two changes endpoints by at most a bounded number of terms and each common summand by $O(1/X)$. All other deleted perfect-power rows together number $O(X^{1/3}+X^{1/4}\log X)=O(X^{1/3})$. Equation (K) now yields
$$
\mathscr O_X=b_\theta X-d_\theta\sqrt X+P_X+O_\theta(X^{1/3}).
$$
In particular $\mathscr O_X/X\ge b_\theta-d_\theta/\sqrt X-O_\theta(X^{-2/3})$. A crossing of $b_\theta$ on a sufficiently large block forces $\Delta_X\ge(d_\theta-o(1))\sqrt X/\log^2 X$ there. This differs from a crossing of the exact finite diagonal. A fixed margin over $b_\theta$ would require $P_X\gg X$ along an unbounded sequence.

## Erasing a neighborhood of every return (paper proof under RH)

Use the finite signed list $|\gamma|\le H=X^{1+\delta}$ for fixed $\delta>0$, and $k=\lfloor(\log X)/2\rfloor$. Insert $(1-4^{-iD})^k$ **inside** the real part of the pair phase of (J). Denote the resulting signed sum on $J_X$ by $U_X$. This changes the test. We claim
$$
 U_X=P_X+O_{\theta,\delta}(X^{-3/2}3^k\log X)=P_X+o(1).
$$
The binomial expansion replaces $\log n$ and $\log(n+2)$ by $\log(n/4^j)$ and $\log((n+2)/4^j)$ simultaneously for $0\le j\le k$. For each endpoint $m$ in the test,
$$
 -2\pi\sqrt m\sum_{|\gamma|\le H}w_A(\gamma)e^{i\gamma\log(m/4^j)}
 =2^j\mathbf1_{4^j\mid m}\Lambda(m/4^j)+O_{\theta,\delta}(X^{-5/2}),
$$
where the main term is zero without divisibility. To verify uniformity, $4^j\le X^{\log 2}$, so the frequencies are at least $(1-\log 2)\log X$. The pole terms vanish. A candidate integer $l$ in the Fourier support must satisfy $|4^jl-m|\le m(e^{1/A}-1)<1$, forcing equality. The factor $2^j$ comes from $\sqrt{m/l}$. The fourth-derivative estimate and the zero tail of (I) are uniform in these translations. For $j\ge1$ the product of the main terms vanishes since $4^j$ cannot divide both endpoints. The two linear errors and the quadratic error on each row cost $O(2^j\log X\,X^{-5/2})$. Sum against the binomial coefficients and use $\sum_j\binom{k}j2^j=3^k$. The $j=0$ main term gives $P_X$.

Now discard every pair with $|1-4^{-iD}|\le1/100$. The local zero count and the Schwartz bound $|w_A(t)|\ll_M A^{-1}(1+|t|/A)^{-M}$ give $\sum_{|\gamma|\le H}|w_A(\gamma)|\ll\log X$. The discarded contribution in absolute value is
$$
 \ll X^2\log^2 X\,100^{-k}\ll X^{2-\log 10}\log^2 X=o(1).
$$
This bound also controls the sum of the absolute row errors. Thus the weighted sum after deletion is still $P_X+o(1)$, and dividing the rows by $\log n\log(n+2)$ and rounding still recovers $\Delta_X$ eventually. The retained sum uses no gaps smaller than $1/(100\log 4)$, by $|1-e^{-iv}|\le |v|$. This does not exclude the role of small gaps in other tests. It shows that for this reconstruction even a fixed neighborhood of zero can be omitted, at the cost of signed weights and all remaining center phases. None of these algebraic cancellations implies a positive lower bound of order $X$.

## Formal scope and remaining estimate

The declarations are in `RiemannResearch.Analysis.GapCenter`.

| Statement | Dependency in Lean |
| --- | --- |
| [kernel and recovery](GapCenter.lean), through `signal_limit` | Actual zero labels and fixed rational modes. No RH or GRH input. |
| [normalized limit](GapCenterMargin.lean), `error_zero`, `recovered_limsup`, `many_iff` | Higher-power leakage and prime-pair upper sieve. No RH or GRH input. |
| `product_error`, `smooth_transfer`, `smooth_limsup`, `smooth_floor`, `smooth_many_iff` | Product algebra and transfer from row control, an error tending to zero and the diagonal limit. |
| `grh_balance`, `strict_twins`, `floor_iff_convergence` | Same smooth inputs and Dirichlet GRH. The infinitude implication assumes strictness. |

The manuscript's Guinand–Weil weight, diagonal evaluation, square correction and growing-degree deletion above are paper arguments. They are not supplied by the fixed-frequency limit. Neither approach proves $L>0$. In particular the absolute error in the height limit does not provide a lower bound for the signed correlation left after the common shift.
