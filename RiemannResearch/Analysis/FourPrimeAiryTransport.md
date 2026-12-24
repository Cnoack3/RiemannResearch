# Compact transport for Brownian, Haar and prime passage

The compact DOV moment controls **every finite order** of the transport cost. For the particular shared cubic array, the angular plan, the KMT **tail** and the Brownian bridge bound also give every fixed finite order. With RH the three views and the four prime replacements can be included. These are conditional conclusions about specified laws. No assumption about the zeros alone supplies the KMT or DOV construction.

## The cost and the two marginal questions

Fix compact $K\subset\mathbb R^2$ and use the supremum metric on $E=C(K,\mathbb R)$. At row count $n$ use any DOV coupling $q_n$ of the Brownian passage field $B_n$ and the fixed sheet law $S$. Write

$$
d=\|B_n-S\|_K,\quad X=\kappa d^{3/2},\quad
M=\mathbb E_{q_n} e^X=1+\varepsilon,\quad r=2p/3,\qquad \kappa=\log a>0 .
$$

All estimates are at an index with the prescribed marginals and finite $M$. Both conditions hold eventually in `CompactDOVMoment.exponential`. The coupling may change with $n$. No common realization across row counts is needed. The normalization is precisely [Dauvergne, Ortmann and Virág, Theorem 1.3](https://arxiv.org/pdf/1812.00309#page=3). We use the same symbol for a random field and its law when the meaning is clear. For $1\le p<\infty$ put

$$
W_p(\nu,\eta)=\inf_{q\in\Pi(\nu,\eta)}
\left(\int d_E(x,y)^p\,dq(x,y)\right)^{1/p}.
$$

This is an extended cost on arbitrary laws. Infinite-cost plans can be omitted if the infimum of the empty set is $+\infty$. For any finite-cost plan and $o\in E$,

$$
\big|\,\|d_E(x,o)\|_{L^p(q)}-\|d_E(y,o)\|_{L^p(q)}\,\big|
\le\|d_E(x,y)\|_{L^p(q)}
$$

whenever at least one marginal has finite $p$-moment. Indeed each norm is at most the other plus the discrepancy by Minkowski. Thus, for ordinary $\mathcal P_p$ convergence, it suffices and is necessary that the sheet has finite $p$-moment, equivalently that **one** Brownian marginal at a valid, integrable index does. Finitely many earlier laws must be checked separately if membership is required for the whole sequence. For extended cost convergence no marginal hypothesis is needed. A common Cauchy random constant in both fields gives zero discrepancy and infinite first marginal moment.

For genuine Brownian passage this marginal check is automatic. At one sufficiently large fixed $n$ the ordered endpoints lie in $[-1,2]$ throughout $K$. Write $U_i=\sup_{-1\le t\le2}|W_i(t)-W_i(-1)|$. For $R_K=\sup_K|y-x|$ (zero for empty $K$) the score of every path gives
$$
\|B_n\|_K\le n^{1/6}\left(2\sum_{i=1}^n U_i+2\sqrt n+2R_K n^{1/6}\right).
$$
The reflection principle gives $\Pr(U_i>u)\le4\exp(-u^2/6)$ for $u>0$. This suffices for every finite moment. It even gives a finite stretched exponential of order $3/2$ at any fixed rate for this one $n$. The inequality $(x+y)^{3/2}\le\sqrt2(x^{3/2}+y^{3/2})$ and Cauchy–Schwarz then give $\mathbb E\exp(c\|S\|_K^{3/2})<\infty$ for $0<c\le\kappa/(2\sqrt2)$. This argument uses the Brownian law, an input beyond the abstract discrepancy.

## Exact bounds from the one exponential moment

The exact identities are
$$
\mathbb E d^p=\kappa^{-r}\mathbb E X^r,\qquad
\varepsilon=\mathbb E X+\mathbb E(e^X-1-X).
$$
The second term on the right is nonnegative. Hence $\mathbb E d^{3/2}\le\varepsilon/\kappa$. In fact Jensen applied to the exponential and then to the concave power gives, for $0<p\le3/2$,
$$
\|d\|_p\le \left(\frac{\log(1+\varepsilon)}{\kappa}\right)^{2/3}
\le(\varepsilon/\kappa)^{2/3}.
$$
The first inequality is attained at deterministic $d$. Here $\|d\|_p$ denotes the moment root even when $p<1$.

For $p\ge3/2$ and integer $k\ge r$, retain the constant term and the $k$-th term of the exponential series. On $d\le1$ one has $d^p\le d^{3/2}$, and on $d\ge1$ one has $d^p\le d^{3k/2}$. Thus
$$
\mathbb E d^p\le C_{\kappa,p}\varepsilon,\qquad
C_{\kappa,p}:=\sup_{d>0}\frac{d^p}{e^{\kappa d^{3/2}}-1}
\le\max\left\{\kappa^{-1},k!\kappa^{-k}\right\}.
$$
In particular take $k=\lceil r\rceil$. The supremum is the least possible linear multiplier, by testing constant discrepancies.

**Optimal at a given excess.** For $r=1$ the supremum is $1/\kappa$. For $r>1$ let $t=t_r$ be the unique strictly positive solution of $t=r(1-e^{-t})$, and put $s=e^t-1$. Then
$$
C_{\kappa,p}=\kappa^{-r}\frac{t^r}{e^t-1},\qquad
\sup_{\mathbb E(e^X-1)=\varepsilon}\mathbb E d^p
=\kappa^{-r}
\begin{cases}
(t^r/s)\,\varepsilon & 0\le\varepsilon\le s,\\
\log^r(1+\varepsilon)& \varepsilon\ge s.
\end{cases}
$$
Indeed $g(x)=r(1-e^{-x})-x$ is strictly concave, starts at zero with positive slope and tends to $-\infty$. It has the sign of the derivative of $x^r/(e^x-1)$ for $x>0$. Also $g(r-1)>0$ since $e^{r-1}>r$. Set $u=e^X-1$ and $f(u)=\log^r(1+u)$. The preceding maximization gives a majorizing line through the origin tangent at $s$. For $u>0$,
$$
f''(u)=r\,\frac{\log^{r-2}(1+u)}{(1+u)^2}\,[r-1-\log(1+u)].
$$
Hence the line up to $s$ followed by $f$ is concave. Jensen proves the formula. Attainment uses $X=t$ with probability $\varepsilon/s$ and $X=0$ otherwise in the linear range, and constant $X$ in the other range. The examples can be realized against a point mass in $\mathbb R$, so even a universal Wasserstein upper bound cannot improve these constants. Optimality is over all laws with that moment, without a claim that DOV couplings attain it.

Write $b_{p,n}$ for the $p$-th root of the sharp upper bound at row count $n$. Since $\varepsilon_n\to0$, $W_p(B_n,S)\le b_{p,n}\to0$ for each fixed finite $p\ge1$. This gives neither a uniform vanishing bound in $p$ nor convergence in $W_\infty$. An error of size one with probability $1/n$ illustrates the latter issue.

## Joint evaluations

For any tuple $z=(z_i)$ the map $F\mapsto(F(z_i))_i$ has Lipschitz constant at most one in the maximum metric. Its pushforward on both components of the given plan gives the required evaluation marginals. The same bound holds simultaneously for every deterministic tuple, including repetitions, empty tuples and varying lengths. A statement about convergence to one fixed law presupposes a fixed observation. For moving tuples we compare the two moving laws at each index. For a finite unnormalized Euclidean observation the corresponding bound may acquire a factor $\sqrt{|I|}$ for the tuple index set $I$. Finite-dimensional $\mathcal P_p$ only needs the evaluated target vector to have finite $p$-moment, equivalently each of its finitely many coordinates. The compact condition implies this uniformly by domination.

For fields indexed by a finite set $J$, put $\Delta=\max_{j\in J}d_j$ on a **joint** coupling with the specified two joint laws. Any list of pairs $(j_i,z_i)$ is a contraction. If per-mark inputs hold on this plan, take $\kappa=\min_j\kappa_j>0$. Then
$$
\mathbb E(e^{\kappa\Delta^{3/2}}-1)
=\mathbb E\max_j(e^{\kappa d_j^{3/2}}-1)\le\sum_j\varepsilon_j,\qquad
\|\Delta\|_p\le\Big(\sum_j\|d_j\|_p^p\Big)^{1/p}.
$$
Use the better bound, or the common envelope if one is available. The number of queries never enters. Independent choices of marginal couplings need not preserve correlations. For instance $(U,U)$ and $(U,-U)$ for a symmetric random sign have identical one-coordinate laws and joint maximum distance two in every coupling. A diagonal map $F\mapsto(F,F,F)$ is an isometry, with no factor of three.

## The actual-to-Haar estimate on the cubic mesh

Use $n=\lfloor(\log\log T)^{1/5}\rfloor$, $m=n^3$, $D=3nm=3n^4$. Sample the actual zero once, uniformly over the analytic copies in $0<\gamma\le T$. The plan of [cubic_coupling](PrimePassageCubicCoupling.lean) has that first marginal and Haar second marginal, with
$$
Z=(2\pi)^2\sum_{j=1}^{D}\mathrm{dist}_{\mathbb R/\mathbb Z}(\theta_j,\theta'_j)^2,\qquad
\mathbb EZ\le AD e^{-4n/3}.
$$
Here $Z$ is total squared displacement in radians, with no averaging over $D$. The ratio to Haar rewards uses exactly one bijection from cells to the first $D$ primes, even under row reversal. The actual torus observation is the ordinate field by [torusField_primeOrbit](PrimePassageTorusField.lean).

For endpoints $a=2xn^{-1/3}$, $b=1+2yn^{-1/3}$, eventually $-1\le a\le b\le2$ uniformly on $K$. Let $h_j(t)=[m(t+1)-j]_0^1$ denote clipping to $[0,1]$, for $0\le j<3m$. For a fixed cut sequence $a=t_0\le\cdots\le t_n=b$ put
$$
w_{ij}=h_j(t_{i+1})-h_j(t_i),\quad
D_j=\sum_i w_{ij}=h_j(b)-h_j(a),\quad
\sum_j D_j=m(b-a).
$$
For increments $\xi_{ij}=\sqrt{2/m}\cos(2\pi\theta_{ij})$ and $\xi'_{ij}$, the exact signed score difference is $\sum_{ij}w_{ij}(\xi_{ij}-\xi'_{ij})$. Cauchy–Schwarz, $0\le w_{ij}\le D_j\le1$, and the geodesic cosine inequality give
$$
|L-L'|^2\le m(b-a)\sum_{ij}D_j|\xi_{ij}-\xi'_{ij}|^2
\le 2(b-a)Z\le 6Z .
$$
The same bound holds after maximization, since it controls every path in either direction. This is [mesh_passage_energy](PrimeMeshPassage.lean) with the ramp interpolation. The field normalization subtracts the same $2\sqrt n+2(y-x)n^{1/6}$ from each passage and multiplies the difference by $n^{1/6}$. Write $d_{AH}$ for the compact field distance and $L_n=\sup_K(b-a)\le 1+2R_K n^{-1/3}$, with $L_n=0$ if $K$ is empty. We have both
$$
\begin{aligned}
d_{AH}^2&\le2L_n n^{1/3}Z, &
\mathbb E d_{AH}^2&\le V_n:=6A L_n n^{13/3}e^{-4n/3}
\le18A n^{13/3}e^{-4n/3},\\
d_{AH}&\le H_n:=2\sqrt2 L_n n^{5/3}. &&
\end{aligned}
$$
For the deterministic cap, bound each increment difference by $2\sqrt{2/m}$ and use the exact path weight $m(b-a)$. The improved $2L_n$ replaces six and tends to two for nonempty $K$. The dependence on duration follows from the exact clipped-ramp sum.

Consequently
$$
a_{p,n}:=
\begin{cases}
V_n^{1/2},&1\le p\le2,\\
(H_n^{p-2}V_n)^{1/p},&p>2
\end{cases}
\quad\text{satisfies}\quad
W_p(A_T,H_n^{\rm law})\le\|d_{AH}\|_p\le a_{p,n}.
$$
Here $A_T$ and $H_n^{\rm law}$ denote the original orbit and Haar laws. For $p>2$ the rate is $O_{p,K}(n^{5/3+1/p}e^{-4n/(3p)})$. This uses the cap in addition to the second moment. Also $\Pr(d_{AH}>u)\le\min(1,V_n/u^2)$ for $u>0$.

All random costs are measurable. The actual index is discrete, each torus field map is continuous, and the supremum norm is the continuous metric on $C(K)$. Polygonal rows and finite maxima over a compact cut simplex are continuous in data and endpoints. Brownian paths can be taken on the continuous path space. After restriction to the common compact time interval, passage is Lipschitz in the sum of row suprema. Products and finite evaluations are Borel. The bound on the circle diameter independently guarantees integrability of $Z$ so a formal real integral cannot mask a divergent cost.

A fixed collection of deterministic sign changes, permutations and coordinate projections, applied to the **same** coupled angle vectors, obeys the same bound when each coordinate is used at most once per field. If the same cell weights have absolute value bounded by $L$ and each coordinate is used at most $b_0$ times per field, the angular bound for the squared joint maximum acquires at most $L^2 b_0$ and the cap acquires $L$. This requires coverage by the same angular plan and the same normalization. A new prime set or a different sampling window needs its own joint estimate.

## Haar to Brownian and the three arithmetic views

Use the scalar [KMT tail input](PassageGridLawComparison.lean) with the correct i.i.d. reward law and i.i.d. standard normal marginal, or [KMTAtMesh](FourPrimeWeakAiry.lean). Suppose the raw row prefix discrepancy $R_i$ satisfies
$$
\Pr\{R_i>C\log(3m)+t\}\le D_0e^{-\lambda t},\qquad t>0
$$
uniformly over rows and sufficiently large $n$, with $\lambda>0$. The layer-cake identity applied to the positive part gives
$$
\|R_i\|_p\le C\log(3m)+(D_0\Gamma(p+1))^{1/p}/\lambda .
$$
Divide the prefix errors by $\sqrt m$ for the physical clock. Linear interpolation preserves the maximum grid error. Take a product of independent scalar row couplings and fill the normal paths between grid points by independent standard Brownian bridges, scaled by $1/\sqrt m$. This gives the Brownian row law on $[-1,2]$ relative to its left endpoint. Row-dependent additive constants cancel from every score. Alternatively, in the prescribed Brownian marginal compare its own interpolant with its path.

In this comparison let $U_i$ denote the maximum of the $3m$ standardized bridge suprema in one row. The [repository bridge inequality](BrownianPassageBridgeTail.lean) and a union bound imply
$$
\Pr(U_i>u)\le\min(1,12m\exp(1/2-u/2)).
$$
Thus $\|U_i\|_p\le 1+2\log(12m)+2\Gamma(p+1)^{1/p}$, by integrating the excess beyond $1+2\log(12m)$. An optional improvement follows from reflection on unit Brownian motion, since $\sup|W(t)-tW(1)|\le2\sup|W(t)|$. Take $u_0=\sqrt{8\log(12m)}$ and use $\Pr(U_i>u_0+t)\le e^{-t^2/8}$ to replace the last display's moment bound by $u_0+\sqrt8\,\Gamma(1+p/2)^{1/p}$.

Each path uses two endpoints per row, so [the row comparison](PassageRowCoupling.lean) and Minkowski yield
$$
W_p(H_n^{\rm law},B_n)\le
k_{p,n}:=2n^{-1/3}
\left[C\log(3m)+\frac{(D_0\Gamma(p+1))^{1/p}}{\lambda}
+1+2\log(12m)+2\Gamma(p+1)^{1/p}\right].
$$
The factor is $2n^{1/6}n/\sqrt m$ exactly. No independence between row **errors** is required for the norm bound. The law of the Brownian field must match the first law in the DOV comparison. With only mean grid and bridge bounds the direct conclusion of this step is $W_1$.

Now impose RH and sample one actual zero with multiplicity as above. At $\beta=1/2$ the factors $1,\cosh((\beta-1/2)\log p),p^{\beta-1/2}$ all equal one. This identity applies to every original and every replaced cell. The three views coincide within each array. The four changes all occupy a single mesh column, so the sum of their path fractions is at most one. Accordingly, with $F_T$ the modified triple and $\mathrm{diag}$ the diagonal,
$$
d(F_T,\mathrm{diag}(A_T))\le 2\sqrt2\,n^{-4/3}\le4n^{-4/3}
$$
when coupled on the same occurrence. Here the notation inside a distance denotes the random field. The second bound is the specialization of [the formal column estimate](SparsePrimeCellPerturbation.lean). No estimate of the four new angles is required.

Combining laws by the triangle inequality on the Polish field spaces gives the conditional conclusion
$$
\boxed{\displaystyle W_p(\mathcal L(F_T),\mathrm{diag}_\#\mathcal L(S))
 \le 2\sqrt2\,n^{-4/3}+a_{p,n}+k_{p,n}+b_{p,n}\ \longrightarrow 0 .}
$$
For the unmodified orbit omit the first term and the diagonal. Every contraction of these joint fields inherits the same estimate. The consecutive couplings need not be constructed on the same original space. They may be glued by conditioning on the matching intermediate laws. **RH is used here for the three horizontal marks. GRH contributes no additional estimate in this construction.** The remaining probabilistic hypotheses are the stated KMT tail, matching Brownian rows and DOV realization. No rate in $n$ for $b_{p,n}$ follows solely from $M_n\to1$.

## What still requires uniform integrability

Suppose only the weak joint limit of the actual passage fields $G_T$ is available, with the candidate limit in $\mathcal P_p$. For compact $K$ write $Y_T(\rho)=\max_j\|G_{T,j}(\rho)\|_K$ in **centered, Airy-scaled** units. With $m_\rho$ the analytic multiplicity and $N(T)=\sum m_\rho$ for the given window, the precise missing condition is
$$
\lim_{R\to\infty}\limsup_{T\to\infty}
\frac1{N(T)}
\sum_{\rho}m_\rho\,Y_T(\rho)^p\,\mathbf 1_{\{Y_T(\rho)>R\}}=0 .
$$
This asymptotic condition, or equivalently convergence of the $p$-th moments of the norm, is necessary and sufficient given weak convergence on this Polish space. See [Villani, *Optimal Transport*, Definition 6.8 and Theorem 6.9](https://elenaher.dinauz.org/B07D.StFlour.pdf#page=114). One proof couples any converging subsequence almost surely by Skorokhod representation and uses uniform integrability to send the $p$-th discrepancy to zero. Conversely near-minimal $W_p$ plans give convergence of moment roots by Minkowski. Applying weak convergence to bounded truncations of the $p$-th power then gives the tail condition.

* It suffices to bound the same averages with $Y_T^{p+\delta}$ and no indicator, uniformly for some $\delta>0$. The tail cost is at most $R^{-\delta}$ times that bound. The explicit three-view comparison above does this for **every** fixed finite order by applying the argument at $p+\delta$ and using the sheet marginal. No independent arithmetic tail conjecture is needed for this specific array once the stated couplings and RH hold.
* If an error $D_T$ is only known to vanish in probability, one needs uniform integrability of $D_T^p$ to upgrade that error to $L^p$. For an exceptional event $E_T$ one must control $\mathbb E[D_T^p;E_T]$. A cap $B_T$ suffices there when $B_T^p\Pr(E_T)\to0$. A bounded $p$-th moment alone fails, as shown by $D_n=n^{1/p}$ with probability $1/n$ and zero otherwise.
* For other prime families, signed marks or dyadic windows, verify the actual prefactors, centering, variance clocks, shared primes, maximum norm, and occurrence weights. A uniform tail bound for each of finitely many marked suprema suffices for their maximum. Coordinate moments alone do not control the compact supremum. Separate marginal weak limits do not establish the joint weak limit. In particular RH and GRH alone do not supply those joint couplings or a general bound on the displayed averages.
* Without RH the [four-cell envelope](SparsePrimeColumnWeakComparison.lean) would require, as one sufficient condition, $n^{-4p/3}\mathbb E_T\exp(p(4\,\mathrm{spikeScale}(T)+\mathrm{spikeRoundoff}(T))|\beta-1/2|)\to0$. Tightness of the scaled horizontal mark does not establish it. The positive excess at the origin is especially sensitive, as [the first-moment equivalence](SparsePrimeCellMoment.lean) shows for cumulative sampling.

## Formal scope

| File | Lean conclusions |
| --- | --- |
| [PassageTransportCost.lean](PassageTransportCost.lean) | Factorial comparison, least linear multiplier as a supremum, log Jensen bound, integrability, vanishing costs, extended Wasserstein bound and convergence, one-marginal transfer, contractions and the cap inequality. |
| [CubicMeshTransport.lean](CubicMeshTransport.lean) | Squared angular comparison with factor six before Airy scaling, integrable cost and the cubic plan with its original marginals. The duration cap and all positive real orders use one common plan. |
| [FourPrimeAiryTransport.lean](FourPrimeAiryTransport.lean) | Conditional compact and moving tuple convergence, joint evaluation for a supplied multivariate coupling, equality of the three original fields on the critical line, and the deterministic modified-to-Haar comparison under RH with coefficient four. |

The optimizer equation and full concave envelope, sharper duration coefficient, Brownian marginal argument, bridge and KMT moment integrations, gluing into the final arithmetic limit and the general uniform integrability criterion are mathematical proofs in this note. The formal results do not construct the native DOV sheet, a KMT coupling or a general two-mark arithmetic limit. The symbol $W_p$ in the note denotes the usual infimum, implemented locally in Lean using extended nonnegative values.
