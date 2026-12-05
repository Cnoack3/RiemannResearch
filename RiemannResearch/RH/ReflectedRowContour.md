# A signed contour test for the prime rows

**The arithmetic target.** Fix a positive height $H$ and let $n$ increase. A common upper bound for the signed prime-row contours at arbitrarily large $n$ is equivalent to every nontrivial zero with $0<\operatorname{Im}\rho\le H$ being critical. The bound and the subsequence can depend on $H$. The [Lean local criterion and exact growth exponent](../Analysis/ReflectedFixedRowContour.lean) use a complete signed rectangle with the top edge approached from the right. This is the inclusive convention at an ordinate. There is also a [formulation using ordinary rectangles at regular rational heights](../Analysis/RegularReflectedRowContour.lean). Obtaining the signed bounds for an unbounded set of heights would prove RH and remains open.

**Scope of the formalization.** [Simultaneous phase recurrence](../Analysis/SimultaneousPrimeRows.lean) and the indexed prime number theorem yield a [positive proportion of rows](../Analysis/PositiveFractionPrimeRows.lean) for each fixed finite prefix. Lean proves the exponent of the [mean of positive row traces](../Analysis/MeanPositiveRowTrace.lean) and the [global dyadic statistic](../Analysis/DyadicPositiveContour.lean). The [dyadic table](../Analysis/ReflectedRowContourDiagonal.lean) compares each signed row with its zero-frequency contour. One [quantified truncation](FiniteReflectedPrimeRowContour.md) applies to the right edge at $Q^2$, retaining the three remaining edges. Another [finite approximation](FiniteLandauRectangle.md) evaluates all four edges using nested Taylor and Dirichlet sums on a mesh, with a [Lean table equivalence](../Analysis/ArithmeticSignedRowTable.lean). These use the Landau rectangle. The [two-edge $\xi$ identity, Euler-corrected approximation at $Q$, and signed arithmetic criterion](SignedEulerRowCriterion.md) in this note have Lean proofs. The [explicit error budget for a single finite table](FiniteRowArithmeticCertificate.md) is a written analytic argument. A separate [finite Toeplitz criterion](PrimeRowToeplitz.md) uses harmonics of one prime row. The stationarity statements below are written arguments.

## Sum one row before maximizing

Use the [original prime rows](ReflectedPassageOriginRigidity.md), $m=n^3$ and $Q=p_{3nm}$. Let $C_j$ be the $m$ central primes of row $j$, occupying physical time $[0,1]$. With rows numbered $1,\ldots,n$, their one-based prime indices range from $3(j-1)m+m+1$ to $3(j-1)m+2m$. Define the entire function
$$
K_{n,j}(s)=\frac1m\sum_{p\in C_j}\cosh((s-\tfrac12)\log p).
$$
At a zero $\rho=\beta+i\gamma$, its real part is the reward of the path staying in row $j$, divided by $\sqrt{2m}$. For $H>0$ put
$$
B_j(H,n)=\sum_{0<\gamma\le H}m_\rho\,\Re K_{n,j}(\rho), \qquad D_H(n)=\max(1,\max_j B_j(H,n)).
$$
The sum runs over distinct nontrivial zeros with analytic multiplicity $m_\rho$. The maximum is now over rows *after* summation. There is no optimization over switching times inside the trace. On RH, $|B_j(H,n)|\le N(H)$. In fact, if $d_H=\max(\{0\}\cup\{|\beta-\tfrac12|\mid 0<\gamma\le H\})$, then
$$
\lim_{n\to\infty}\frac{\log D_H(n)}{\log Q}=d_H.
$$

## One row can align an entire finite prefix

For an empty prefix the claim is immediate. Otherwise consider the vectors $v(t)=(e^{i\gamma t})_{0<\gamma\le H}$ for $t\ge0$. Compactness of the ambient finite torus gives a finite set of times $t_1,\ldots,t_b\ge0$ such that every $v(t)$ has circular angular distance less than $\pi/6$ in each coordinate from some $v(t_i)$. One can take a finite net with centers in the orbit by total boundedness. This uses no independence of zero ordinates.

Apply the net at $t=\log Q$. For the selected $i$, put $X=Qe^{-t_i}$ and $a=e^{-\pi/(6H)}$. Every prime in $(aX,X]$ has $\gamma\log p$ within $\pi/3$ of a multiple of $2\pi$ for every ordinate in the prefix. Thus all its cosines are at least $1/2$. Each possible band has $\gg_H Q/\log Q\asymp nm$ consecutive primes by the [prime number theorem](https://dlmf.nist.gov/27.12). There are finitely many bands, so the bound works eventually for all of them. The selected band contains entire rows, in fact a positive fraction of the rows depending on $H$. Each of its primes is $\gg_H Q$.

All terms in the selected row trace are positive. A zero attaining $d_H$ contributes $\gg_H Q^{d_H}$ since $\cosh(d_H\log p)\ge p^{d_H}/2$. Every row has $|B_j(H,n)|\le N(H)Q^{d_H}$. These bounds prove the logarithmic identity. They also prove it with $D_H(n)$ replaced by $1+n^{-1}\sum_j (B_j(H,n))_+$, since a positive fraction of rows give the lower bound. The constants may deteriorate with $H$. The order of limits is essential.

## Computing the trace from two edges

Call $H$ regular if no zero has ordinate $H$. Write $F(s)=\xi'(s)/\xi(s)$ with [the entire completed function](https://dlmf.nist.gov/25.4.E4). For any function $G$ defined on the two integration segments let
$$
\mathcal C_{H,n,j}(G)=\frac1\pi\left[\int_0^H\Re(K_{n,j}(2+it)G(2+it))\,dt
-\int_{1/2}^2\Im(K_{n,j}(\sigma+iH)G(\sigma+iH))\,d\sigma\right].
$$
Then $B_j(H,n)=\mathcal C_{H,n,j}(F)$. To check the factor and the sign, integrate $K_{n,j} F$ counterclockwise around $[-1,2]+i[-H,H]$. Its residues at conjugate pairs sum to $2m_\rho\Re K_{n,j}(\rho)$ for each positive-height zero, and there are no real zeros of $\xi$. By the [functional equation](https://dlmf.nist.gov/25.4.E3), $K_{n,j}F$ is odd under $s\mapsto1-s$ and respects conjugation. The left integral equals the right integral, which is $2i$ times the first integral in brackets. The bottom equals the top, which is $-2i$ times the second integral in brackets. Dividing the contour integral by $4\pi i$ gives the displayed trace.

## Truncation at the last prime

Use the finite Dirichlet sum with its integral tail and the gamma factor
$$
Z_Q(s)=\sum_{k=1}^Q k^{-s}+\frac{Q^{1-s}}{s-1},\qquad
G_Q(s)=\frac1s+\frac1{s-1}-\tfrac12\log\pi+\tfrac12\psi(s/2)+\frac{Z_Q'(s)}{Z_Q(s)},
$$
where $\psi=\Gamma'/\Gamma$. For fixed regular $H$ both segments are compact and avoid the zeros and pole of $\zeta$. On them $Z_Q$ is eventually nonzero. For $\sigma=\Re s\ge1/2$ on these segments, [Euler summation](https://dlmf.nist.gov/25.2.E8) gives
$$
\zeta(s)-Z_Q(s)=-s\int_Q^\infty (x-\lfloor x\rfloor)x^{-s-1}\,dx=O_H(Q^{-\sigma}).
$$
Differentiation under the integral adds a factor $O_H(\log(2Q))$ to the bound. Both denominators are bounded away from zero for large $Q$, so $F(s)-G_Q(s)=O_H(Q^{-\sigma}\log(2Q))$. The pointwise estimate $|K_{n,j}(s)|\le Q^{\sigma-1/2}$ cancels the variable power of $Q$. Consequently
$$
\max_j|B_j(H,n)-\mathcal C_{H,n,j}(G_Q)|\ll_H Q^{-1/2}\log(2Q).
$$
The regularity of a fixed $H$ is equivalently $\liminf_{n\to\infty}\min_{1/2\le\sigma\le2}|Z_{Q_n}(\sigma+iH)|>0$, by uniform convergence and reflection. Local finiteness of the zeros ensures there are unbounded regular rational heights.

**An equivalent arithmetic condition** is that for an unbounded set of regular rational $H$, some finite $C_H$ satisfies $\max_j\mathcal C_{H,n,j}(G_Q)\le C_H$ for arbitrarily large $n$. Under RH take $C_H=N(H)+1$. If RH fails then at every fixed regular height past a defect the maximum diverges, by the prefix identity and the uniform truncation error. A cofinal bound on the average positive part of the traces also suffices. All expressions on the arithmetic side involve the given primes, finite sums of integer powers, gamma factors, and integration on two fixed segments. The remaining challenge is cancellation between the signed edge integrals. The truncation estimate only bounds the error of replacing their integrands.

## A concrete stationarity condition

For an unbounded set of fixed regular heights $H$, suppose there exists a real centered stationary process $X_H(t)$ of finite variance $v_H$. Suppose its covariance $r_H(u)=\mathbb E[X_H(0)X_H(u)]$ satisfies, for some finite $E_H$ and arbitrarily large $n$,
$$
\mathcal C_{H,n,j}(G_Q)\ \le\ E_H+\frac1m\sum_{p\in C_j} r_H(\log p)
\qquad\text{for every row }j.
$$
Then RH follows. Stationarity and Cauchy–Schwarz give $|r_H(u)|\le v_H$, so the required upper bound is $E_H+v_H$. The process may depend on $H$ and the condition concerns actual arithmetic integrals at each fixed prefix. Stationarity of the weak Airy limit gives no such inequality.

Under RH a stationary Gaussian process gives exact equality for the *untruncated* trace with $E_H=0$. For each distinct zero of positive height through $H$, take independent standard Gaussian pairs $(A_\rho,B_\rho)$ and set
$$
X_H(t)=\sum_{0<\gamma\le H}\sqrt{m_\rho}\,[A_\rho\cos(\gamma t)+B_\rho\sin(\gamma t)] .
$$
Translations rotate the independent pairs, preserving their joint law. The covariance is $\sum m_\rho\cos(\gamma u)$. Under RH its prime-row average equals $B_j(H,n)$ because the horizontal cosh factors are one. The truncation bound permits $E_H=1$ eventually. The Gaussian process exists with the same formula for arbitrary ordinates. What needs independent proof is its comparison with the **marked** contour. A construction from primes giving even one-sided domination with bounded error would suffice. For an exact covariance representation at prime lags, the positivity of the two-point covariance matrices already provides the bound. This argument concerns the finite prefix and retains isolated defects even when their limiting frequency is zero.
