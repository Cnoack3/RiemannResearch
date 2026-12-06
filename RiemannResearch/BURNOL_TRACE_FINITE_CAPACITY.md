# A finite arithmetic upper bound for the Burnol trace

The verified numerical conclusion is
$$
   0\leq T=\operatorname{tr}D < 441/50000=0.00882.
$$
There is also an upper bound consisting of one finite arithmetic sum and two explicit errors that vanish. Decay of the finite sum remains open. No result below assumes RH, GUE, simplicity of the zeros, or a zero verification up to a given height.

## Which trace and which capacity?

Write $C_K=(K+1)\operatorname{legalTailMeanCapacity}(K)$ and $C_*=\sup_K C_K$. The index $K$ gives the finite head constraint. The legal space is completed, so $C_K$ itself need not be computed by one finite Gram matrix. For each distinct right zero $\rho$ of multiplicity $m_\rho$, set
$$
 q_\rho=|(1-\rho)/\rho|^{2m_\rho},\qquad p_\rho=1-q_\rho.
$$
Both signs of the ordinate occur. In [the diagonal DPP](RH/BurnolDiagonalDPP.lean), $D=\mathrm{diag}(p_\rho)$ and $T=\sum_\rho p_\rho$. The [Hardy range theorem](RH/BurnolNymanHardyRange.lean) gives $C_*=\prod_\rho q_\rho>0$.

[BurnolTraceCapacity.lean](RH/BurnolTraceCapacity.lean) proves the identity
$$
  -\log C_K = T + \sum_\rho (-\log q_\rho-p_\rho)
                  +\log(C_*/C_K).
$$
Both terms after $T$ are nonnegative. The final one tends to zero because $C_K\to C_*$. Thus the limit of the upper bound is $-\log C_*$. Proving that the bound vanishes is equivalent to proving $T=0$, and hence to RH. Convergence of the capacities by itself supplies no value for that limit.

The [241-conductor arithmetic trial](RH/ParetoConductor241Covariance.lean) proves, for every $K$,
$$
 C_K\ge 1-q,\qquad q=2093945167971946997/238620217000000000000 .
$$
Consequently $T\le-\log(1-q)<0.00882$. It also gives the convenient uniform comparison
$$
 T\le \tfrac{100}{99}(1-C_K).
$$

## An explicit trial without zero data

[BurnolTraceMobiusWindow.lean](RH/BurnolTraceMobiusWindow.lean) uses the integer Möbius function. For $N\ge1$ let
$$
 g(y)=\sum_{d\le y}\frac{\mu(d)}d,\quad
 h_y(j)=\sum_{d\le y}\mu(d)\lfloor j/d\rfloor
       -(y+1)g(y)\lfloor j/(y+1)\rfloor .
$$
Average the finite legal rows over $N\le y\le N^2$ with $\lambda_y=(1/y)/\sum_{t=N}^{N^2}(1/t)$ and put $v_N=\sum_y\lambda_y h_y$. The average is a finite legal trial and $v_N(j)=1$ for $1\le j\le N$. Its remaining error is measured with weights $w_j=1/[j(j+1)]$.

Let $R_N=(N+1)^6$, and let $A_N=\sum_{N<j<R_N}w_j(1-v_N(j))^2$. Every finite-stage deficit satisfies
$$
  1-C_K\le A_N+\frac{4}{(N+1)^2} .
$$
Indeed $|1-v_N(j)|\le2(N+1)^2$ and the mass of all $j\ge R_N$ is exactly $1/R_N$. The first term in this bound retains all arithmetic signs before squaring. More explicitly, with $M(t)=\sum_{d\le t}\mu(d)$ and $b_y=\lfloor j/(y+1)\rfloor$, the signed row residual is
$$
 1-h_y(j)=\sum_{k=1}^{b_y} M(\lfloor j/k\rfloor)
              + b_y\big((y+1)g(y)-M(y)\big).
$$

## Removing a growing band

For $N=m^2$ let
$$
 B_m=\sum_{m^2+m<j<(m^2+1)^6}\frac{|1-v_{m^2}(j)|^2}{j(j+1)} .
$$
The omitted band $m^2<j\le m^2+m$ contributes at most $36/m$. At any site $j>N$, only rows $y<j$ can contribute a defect. The harmonic normalizer is at least $1/2$, and each active weighted row contributes at most six in absolute value. Hence $|1-v_N(j)|\le 6(j-N)$, which gives the stated band bound. Combining the two estimates gives
$$
 \boxed{\quad T\le\frac{100}{99}\left(B_m+\frac{36}{m}
              +\frac{4}{(m^2+1)^2}\right),\qquad m\ge1.\quad}
$$
A subsequence $m_i\to\infty$ with $B_{m_i}\to0$ would suffice. No such subsequence is established here. Nor is the converse asserted for this particular family of trials. Indeed, every individual right zero forces $B_m\ge p_\rho-36/m-4/(m^2+1)^2$. Thus even one such zero would prevent the needed subsequence.

## Small computations

The following enclosures were computed separately with exact integer arithmetic. They do not enter the Lean proofs. All displayed endpoints are rounded outwards.

| $N$ | Lower bound for $A_N$ | Upper bound for $A_N$ |
|---:|---:|---:|
| 2 | 0.062142604 | 0.062142605 |
| 4 | 0.022808192 | 0.022808209 |
| 7 | 0.017085646 | 0.017085910 |

The same computation on the smaller interior window gives $0.0157932395 < B_3 < 0.0157932397$. To reproduce the enclosures, expand $v_N(j)$ into the finite sum of rational coefficients times $j\bmod d$ using the row formula above. Take a common denominator $L$ of those coefficients and write $u_j=L(1-v_N(j))$, an integer. For each site divide $10^s u_j^2$ by $L^2j(j+1)$ with remainder. Sum the integer quotients for the lower endpoint. For the upper endpoint add one for every nonzero remainder, then divide both endpoints by $10^s$. The table uses $s=12$ and the $B_3$ example uses $s=16$. These computations concern only fixed finite sums. The outstanding problem is an upper estimate using cancellation throughout the remaining interior window.
