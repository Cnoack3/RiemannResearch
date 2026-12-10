# Counting fluctuations of occupied Pareto Mellin modes

Let $\mu(dt)=dt/(2\pi)$. The conductor-ordered Mellin modes $\phi_j\in L^2(\mu)$ are orthonormal, with conductor $j+2$. For occupations $0\leq\theta_j\leq1$ put $A=\sum_j\theta_j|\phi_j\rangle\langle\phi_j|$, acting by zero on the orthogonal complement of their closed span. For a measurable window $B$, write $M_B=1_B$, $m_j(B)=\|M_B\phi_j\|^2$, and $\mu_B=\sum_j\theta_jm_j(B)$. All sums of nonnegative terms below have their usual extended meaning until finiteness is established.

## 1. Local trace and two-window identity

**Theorem 1.** The positive compression $C_B=M_BAM_B$ is trace class if and only if $\mu_B<\infty$. Then its trace is $\mu_B$. For every measurable $D$, the cross-window map $M_DAM_B$ is Hilbert–Schmidt and
$$
\mu_B-\|M_DAM_B\|_{\rm HS}^2
   = I_B+\|M_{D^c}AM_B\|_{\rm HS}^2,\qquad
I_B=\sum_j\theta_j(1-\theta_j)m_j(B).
\tag{1}
$$
In particular,
$$
\operatorname{Tr}(C_B-C_B^2)
=I_B+\|M_{B^c}AM_B\|_{\rm HS}^2.
\tag{2}
$$

*Proof.* Use any orthonormal basis $(e_i)$ of $L^2(B,\mu)$, extended by zero. Bessel's inequality defines the positive contraction $A$ on the whole space. Tonelli and Parseval on the window give
$$
\sum_i\langle e_i,Ae_i\rangle
 =\sum_j\theta_j\sum_i|\langle e_i,M_B\phi_j\rangle|^2
 =\sum_j\theta_jm_j(B).
$$
This proves the equivalence by the positive-operator trace criterion. Applying the same calculation to $A^2$ gives $\sum_i\|Ae_i\|^2=\sum_j\theta_j^2m_j(B)\leq\mu_B$. Splitting each $\|Ae_i\|^2$ over $D$ and $D^c$ proves (1). For $D=B$, self-adjointness gives $\|C_B\|_{\rm HS}^2=\operatorname{Tr}(C_B^2)$. Each term in (2) is finite and nonnegative. In particular the intrinsic compression has positive trace-class expansion $\sum_j\theta_j(1-\theta_j)|M_B\phi_j\rangle\langle M_B\phi_j|$ converging in trace norm. This also justifies taking traces in the original compression identity. $\square$

The repository represents $B$ using restriction $R_B:L^2(\mu)\to L^2(\mu|_B)$, whose adjoint extends by zero for Borel $B$. Its operator $R_DAR_B^*$ has exactly the squared Hilbert–Schmidt norm in (1). The basis calculation works for every measurable pair separately, so the operators, occupations, bases and windows may vary with the sequence index. [Actual restrictions](RH/MellinOccupationCompression.lean) · [Basis traces](Analysis/PositiveOccupationTrace.lean) · [Two-window identity](RH/MellinWindowTraceDefect.lean)

## 2. Counting laws and finite rank

Suppose a Hermitian DPP with this locally trace-class correlation operator is given. Its intensity and second factorial measure give, for bounded Borel windows $B,D$,
$$
\mathbb E N_B=\mu_B,\qquad
\operatorname{Cov}(N_B,N_D)=\mu_{B\cap D}
                -\|M_DAM_B\|_{\rm HS}^2 .
\tag{3}
$$
Indeed, the diagonal of $N_BN_D$ contributes $N_{B\cap D}$. The distinct pairs have density $K(x,x)K(y,y)-|K(x,y)|^2$. Integrating it and subtracting the product of the means gives (3). The squared-kernel integral is the Hilbert–Schmidt norm of the cross restriction. Local diagonals here are the positive trace representatives. For $B=D$, the spectral count law gives the same formula by representing $N_B$ as a sum of independent Bernoulli variables with parameters the eigenvalues of $C_B$. For $B\subset D$, (1) identifies the covariance as $I_B$ plus the squared leakage from $B$ past $D$.

**Finite rank.** For $n$ occupied modes introduce two copies of the line with counting measure on the layer index and $\mu$ on frequency. Use the $n$ orthonormal modes
$$
\psi_j(0,t)=\sqrt{\theta_j}\phi_j(t),\qquad
\psi_j(1,t)=\sqrt{1-\theta_j}\phi_j(t).
$$
Their cross Gram integral vanishes off the diagonal and is $\theta_j+1-\theta_j=1$ on it. Sample the finite projection DPP on both layers and keep the points in layer $0$. Its correlation determinants there use $K_\theta(t,u)=\sum_{j<n}\theta_j\phi_j(t)\overline{\phi_j(u)}$. This constructs one finite process across all windows, including weights $0$ and $1$ and rank zero. With $G_B=(\int_B\overline{\phi_i}\phi_j\,d\mu)_{i,j<n}$, $\Theta=\operatorname{diag}(\theta_j)$ and $Q=\sqrt{\Theta}G_B\sqrt{\Theta}$, its exact window PGF is $\det(I+(z-1)Q)$ and its variance is $\operatorname{tr}(Q-Q^2)$. The count parameters are the eigenvalues of $Q$. [Finite occupied Mellin law](RH/MellinFiniteOccupationLaw.lean)

**Countably many modes.** On $\mathbb R$ with the Radon measure $\mu$, positivity, contractivity and local trace class on every bounded interval give existence and uniqueness of the continuum DPP in classical probability. Soshnikov's Theorem 3 gives this existence. Hough–Krishnapur–Peres–Virág's Theorem 7 applied after restriction gives the Bernoulli count law. One locally trace-class window already supports its own count law. A common law on multiple windows uses a locally trace-class operator on their union or on an exhaustion. In Lean the infinite-volume variance theorem takes the first two factorial moments of a supplied law. Constructing this general continuum provider is a separate formal obligation. [Soshnikov, Theorem 3](https://arxiv.org/abs/math/0002099) · [Hough, Krishnapur, Peres and Virág, Theorem 7](https://doi.org/10.1214/154957806000000078) · [Provider ledger](DPP_LAW_PROVIDER_OBLIGATIONS.md)

## 3. Harmonic occupations and moving windows

For $\theta_j=1/(j+1)$ the global occupation sum diverges. The proved Pareto Mellin estimate $\mu_B\leq(4\log 2+260)\mu(B)$ makes (1)–(3) applicable to every bounded window. Since $0\leq m_j(B)\leq1$ and $\sum_{j\geq0}(j+1)^{-2}=\pi^2/6$,
$$
0\leq\mathbb E N_B-\operatorname{Var}(N_B)
 =\|C_B\|_{\rm HS}^2
 \leq\sum_j\theta_j^2m_j(B)\leq\pi^2/6 .
\tag{4}
$$
Thus the variance-to-mean ratio tends to one along any harmonic windows whose means diverge. A single unit eigenvalue at $j=0$ is fully included in this estimate. For the prefix-harmonic schedule with $j<N$ occupied at one, the intrinsic series starts at $j=N$. A growing full prefix can carry near-unit mass. Equations (1) and (2) still account for its spatial leakage. [Harmonic local mass](RH/MellinHarmonicOccupations.lean) · [Prefix-harmonic mass](RH/MellinPrefixHarmonicOccupations.lean)

An affine unfolding $t=a_n+b_n x$ with $b_n>0$ gives the unitary change of measure $f\mapsto\sqrt{b_n/(2\pi)}\,f(a_n+b_nx)$ into $L^2(dx)$. A fixed unfolded interval $I$ therefore uses $B_n=a_n+b_n I$, including the Jacobian. In the Montgomery chart $b_n=2\pi/\log T_n$, the fixed harmonic schedule has $\mathbb E N_{B_n}\leq(4\log2+260)|I|/\log T_n$, uniformly in the center. Both $\mathbb P(N_{B_n}>0)$ and $\operatorname{Var}(N_{B_n})$ are at most this mean. [Actual affine normalization](RH/MellinOccupationUnfolding.lean)

**Finite approximation on a moving window.** Write $C_{B,m}$ for truncation to $j<m$. Its positive trace-norm error is exactly $\Delta_{B,m}=\sum_{j\geq m}\theta_j m_j(B)$. Each local mean changes by $\Delta_{B,m}$ and
$$
\left|\operatorname{Tr}(C_B-C_B^2)-\operatorname{Tr}(C_{B,m}-C_{B,m}^2)\right|
 \leq\Delta_{B,m}.
$$
Cyclicity writes the difference as $\operatorname{Tr}((C_B-C_{B,m})(I-C_B-C_{B,m}))$. The second factor is self-adjoint of norm at most one. In the harmonic case the omitted mass is at most $\mu(B)[4\log(m+2)+260]/(m+1)$. This exhibits a sufficient joint cutoff condition when $B$ varies. [Exact positive tails](RH/MellinOccupationCompression.lean) · [Harmonic tail constant](RH/MellinHarmonicTail.lean)

## 4. Observable obstruction with an explicit finite witness

If $\theta_j\leq c<1$ for all contributing modes, then $I_B\geq(1-c)\mu_B$. Equations (2) and (3) give
$$
\operatorname{Var}(N_B)\geq(1-c)\,\mathbb E N_B .
\tag{5}
$$
For the unit-intensity sine process put $S(u)=\sin(\pi u)/(\pi u)$ with $S(0)=1$. Its projection kernel satisfies $\int_{\mathbb R}S(u)^2\,du=1$. The overlap length $|[0,R]\cap([0,R]+u)|=(R-|u|)_+$ in (3) gives
$$
V_{\sin}(R)=2\int_0^R uS(u)^2\,du+2R\int_R^\infty S(u)^2\,du .
\tag{6}
$$
For $R\geq1$, bounding $|S(u)|$ by $1$ up to $u=1$ and by $1/(\pi u)$ afterwards gives
$$
V_{\sin}(R)\leq1+\frac{2}{\pi^2}(1+\log R).
\tag{7}
$$
For $0\leq c<1$ take $a=2/(1-c)$ and $R_c=a^2$. Now $\log a\leq a-1$, $a\geq2$ and $2/\pi^2<1/2$, so the right side of (7) is strictly less than $2a=(1-c)R_c$. Convergence of the mean and variance on this single fixed unfolded interval contradicts (5). For the harmonic schedule, $R=4$ already separates (4) from (7). A sine process of intensity $\lambda>0$ uses length $R_c/\lambda$, or $4/\lambda$ for the harmonic test.

For the leading logarithmic constant, insert $2\sin^2(\pi u)=1-\cos(2\pi u)$ on $[1,R]$. Integration by parts gives $\left|\int_1^R\cos(2\pi u)\,du/u\right|\leq1/(2\pi)$. Indeed the upper endpoint contributes at most $1/(2\pi R)$ and the remaining integral at most $(1-1/R)/(2\pi)$. The two discarded positive terms in (6) are bounded by $1$ and $2/\pi^2$. Consequently
$$
\frac{\log R-1/(2\pi)}{\pi^2}\le V_{\sin}(R)
\le 1+\frac{\log R+2+1/(2\pi)}{\pi^2}.
$$
The separating test uses (7). All its inputs are count statistics. Multiplying a kernel by $e^{i(h(x)-h(y))}$ simply conjugates by a multiplication unitary commuting with all window projections, preserving each trace and squared norm. [Finite sine witness](Analysis/SineWindowVariance.lean) · [Soshnikov's sine count asymptotic](https://www.math.ucdavis.edu/~soshniko/stati/AP2002.pdf)

## 5. When convergence in law transfers the moments

For arbitrary integer counts, convergence in distribution and uniform integrability of the squared counts give convergence of the first two moments. A uniform $(2+\delta)$ moment for any $\delta>0$ suffices. For joint nested counts on one chart, $0\leq N_I N_J\leq N_J^2$ if $I\subset J$. Joint convergence and uniform integrability on $J$ give mixed moment convergence. For distinct sample spaces these are statements about the count distributions.

For locally trace-class DPPs the required bounds follow from tightness on each fixed observation window. Let $\lambda_{n,k}$ be the local eigenvalues and $m_n=\sum_k\lambda_{n,k}$. The count PGF satisfies, for $z\geq0$,
$$
\mathbb E z^{N_n}=\prod_k(1+(z-1)\lambda_{n,k})
 \leq \exp((z-1)m_n).
$$
Finite products give the inequality termwise. Infinite products follow by Bernoulli truncation and dominated or monotone convergence as appropriate. Tightness gives a finite $K$ with $\mathbb P(N_n\leq K)\geq1/2$ eventually. At $z=1/2$ this implies $2^{-K-1}\le e^{-m_n/2}$, hence $m_n\leq2(K+1)\log2$. The double tilt then gives $\mathbb E2^{N_n}\leq2^{2(K+1)}$ eventually. Thus all fixed polynomial moments transfer under count convergence in law. Equivalently, point probabilities converge and $k^r\mathbb P(N_n=k)$ is dominated by $2^{2(K+1)}k^r2^{-k}$. The same upper-tilt argument applies with any given uniform local trace bound. Vague convergence of the point processes implies joint count convergence on finitely many bounded intervals because the sine process gives deterministic endpoints mass zero. These statements concern fixed unfolded intervals and their moving pullbacks. A growing unfolded interval requires a separate uniform estimate. [Moment transfer](Probability/CountMomentTransfer.lean)

For an externally randomized moving chart $H$, suppose the process conditional on $H$ has the stated DPP law. Total variance adds $\operatorname{Var}(\mu_{B(H)})$ to the conditional decomposition averaged over $H$, so the cap and harmonic lower bounds persist. A sufficient moment-transfer condition for these mixtures is $\sup_n\mathbb E\exp(\mu_{B_n(H)})<\infty$, by the conditional PGF at $2$. Total covariance also adds $\operatorname{Cov}(\mu_{B_n(I,H)},\mu_{B_n(J,H)})$. If its limit inferior is nonnegative for each fixed nested pair, the concentration conclusion below holds in expectation.

## 6. Necessary concentration at occupation one

For $0<\varepsilon<1$ define the local intensity contribution from low occupations by
$$
Q_\varepsilon(B)=\sum_{\theta_j\leq1-\varepsilon}\theta_j m_j(B).
$$
The elementary inequality $\varepsilon Q_\varepsilon(B)\leq I_B$ distinguishes the local intensity carried by a mode from its bare occupation. On any interval of length $R$ whose count moments converge to sine, $\limsup_n Q_{\varepsilon,n}(B_n)\leq V_{\sin}(R)/\varepsilon$. This gives a vanishing *fraction* in the iterated large-window limit.

**Theorem 2.** Under full local point-process convergence to the sine process in a common deterministic unfolding, every fixed bounded unfolded interval $I$ satisfies
$$
I_{n,B_n(I)}\longrightarrow0,\qquad
Q_{\varepsilon,n}(B_n(I))\longrightarrow0 .
\tag{8}
$$
It suffices that the first and mixed second moments converge for the nested intervals below.

*Proof.* For $I=(a,b]$ and $J_d=(a-d,b+d]$, equation (1) with (3) gives $0\leq I_{n,B_n(I)}\leq\operatorname{Cov}(N_{B_n(I)},N_{B_n(J_d)})$. The sine kernel is a projection, so the limiting covariance is the integral of $S(x-y)^2$ over $I\times J_d^c$. At $x\in I$ the two one-sided tails start at $x-a+d$ and $b-x+d$, respectively. Each is at most $1/(\pi^2d)$. Therefore
$$
0\leq\limsup_n I_{n,B_n(I)}\leq\frac{2|I|}{\pi^2 d}.
$$
First take the limit in the approximating processes with $d$ fixed, then let $d\to\infty$. This proves both assertions in (8). The positive term $\|M_{B_n(I)^c}A_nM_{B_n(I)}\|_{\rm HS}^2$ consequently tends to $V_{\sin}(|I|)$ on each fixed interval. $\square$

Three consequences sharpen the interpretation of (8).

- For $|I|>0$, the probability measure $\mu_{B_n(I)}^{-1}\sum_j\theta_{n,j}m_{n,j}(B_n(I))\,\delta_{\theta_{n,j}}$ converges weakly to $\delta_1$. Modes of negligible local intensity are unrestricted.
- For every fixed threshold $0<t<1$, the high-occupation modes contribute asymptotically $|I|$. Each mode contributes at most one. Taking arbitrarily long fixed intervals forces $\#\{j:\theta_{n,j}>t\}\to\infty$. In particular a bounded number of unit modes over a uniformly subunit tail cannot yield sine.
- Let $P_n$ be the spectral projection selecting $\theta_{n,j}>1/2$. The positive local rank-one bounds give $\|M_B(A_n-P_n)M_B\|_1\leq\sum_j\min(\theta_{n,j},1-\theta_{n,j})m_{n,j}(B)\leq2 I_{n,B}$. A sine limit thus forces local trace-norm approximation by these projections. Identifying the limiting spatial correlations requires further information. For example, the projection onto indicators of the disjoint integer unit cells has exactly one point per cell and fails the sine count test.

[Trace defect and concentration](RH/MellinOccupationCountObstruction.lean) · [Sine exterior estimate](Analysis/SineWindowVariance.lean)

## Formal scope

The operator trace statements quantify over actual Pareto Mellin operators and every Hilbert basis of the restricted space. The finite two-layer law supplies probability normalization, the visible count PGF and the physical leakage decomposition of its variance. The infinite-volume Lean implication uses explicitly stated moment providers. The classical existence theorem and the geometric identification of the sine covariance are used in the paper proofs above. The concentration theorem is a necessary condition on candidate Mellin processes. An arithmetic identification with the zeta-zero process would require independent evidence.
