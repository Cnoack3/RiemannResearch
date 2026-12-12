# A linear horizon for the two-index power test

**12 December 2026 · Paper supplement.** A finite family of $N$ complex numbers and their conjugates can be tested with $128N$ determinant inequalities. The largest modulus need only be at least three when the additive error is at most one. This is a deterministic statement about finite power sums. Its application to prime readings requires a separate comparison estimate.

The Lean module [ConjugatePowerDefect.lean](Analysis/ConjugatePowerDefect.lean) uses the ordered products of distinct indices and gives a quadratic horizon under a stronger size hypothesis. The quantitative linear bound is now formalized in [LinearPowerDefect](Analysis/LinearPowerDefect.lean). The elementary alternative and the analytic prime comparison remain paper arguments. The Gaussian transfer under an explicit comparison is in [ShortHeatDeterminant](Analysis/ShortHeatDeterminant.lean). They use the triangular kernel from [DiskPowerDetection.lean](Analysis/DiskPowerDetection.lean).

## Statement

Let $z_1,\ldots,z_N\in\mathbb C$, with $N\ge1$ and $R=\max_i|z_i|\ge3$. Write

$$
 U_m=2\sum_{i=1}^N\Re(z_i^m).
$$
Let $P_m$ be real with $|P_m-U_m|\le1$ for $1\le m\le256N$. Then some integer $1\le m<128N$ satisfies

$$
 \det\begin{pmatrix}1&P_m\\ P_m&P_{2m}\end{pmatrix}
 = P_{2m}-P_m^2<0.
$$
Equivalently, one index must fail the second-moment inequality. Repeated values, coincident phases and real points are allowed. All counts refer to indices.

## The boundary pair forces a large mean square

Put $x_i=z_i/R$ and $x_{N+i}=\bar z_i/R$ for $1\le i\le N$. Set $S_m=\sum_{i=1}^{2N}x_i^m$, a real number, and $p_m=P_m/R^m$. Then

$$
 |p_m-S_m|\le R^{-m},\qquad
 P_m^2\le P_{2m}\ \Longleftrightarrow\ p_m^2\le p_{2m}.
$$
Use the positive weighted sum
$$
 E_L f=\frac{2}{L^2}\sum_{m=1}^{L-1}(L-m)f_m,
 \qquad E_L1=1-\frac1L.
$$
For $|z|\le1$, put $C_j(z)=\sum_{r=0}^{j-1}z^r$ and
$$
 K_L(z)=L+2\sum_{m=1}^{L-1}(L-m)\Re(z^m)
 =|C_L(z)|^2+(1-|z|^2)\sum_{j=0}^{L-1}|C_j(z)|^2.
$$
The last identity follows by telescoping. For example, the increment from $L$ to $L+1$ on either side is $1+2\Re(zC_L(z))$, and both expressions vanish at zero length. In particular $K_L\ge0$ and $K_L(1)=L^2$.

Choose an occurrence $a$ with $|a|=1$ and put $t_m=\Re(a^m)$. Both $a$ and $\bar a$ occur, even if they are equal as values. Positivity of all remaining kernels gives
$$
 E_L(t_m S_m)
 =\frac{\sum_i K_L(\bar a x_i)-2NL}{L^2}
 \ge 1+\frac{K_L(a^2)}{L^2}-\frac{2N}{L}.
$$
Also $2t_m^2=1+\Re(a^{2m})$, hence
$$
 2E_L(t_m^2)=1+\frac{K_L(a^2)}{L^2}-\frac2L.
$$
The error costs at most $E_L |p_m-S_m|\le2/[L(R-1)]\le1/L$. Using $p_m^2\ge4t_mp_m-4t_m^2$ and dropping a nonnegative kernel yields
$$
 \boxed{E_L(p_m^2)\ge2-\frac{8N}{L}.}\tag{1}
$$
This holds whenever the readings through $L-1$ are available. The doubled occurrence at a real boundary point is essential.

## First consequence by repeated doubling

If the readings are available for all positive integers, there is already a short argument for an $O(N\log N)$ horizon. Take $L=20N$ in (1). Since $8/5>(5/4)^2$, some $m<L$ has $|p_m|>5/4$. Let $h$ be the least positive integer satisfying
$$
 2^h\ge \frac{\log(2N+1)}{\log(5/4)}.
$$
If none of the tests at $m,2m,\ldots,2^{h-1}m$ fails, then
$$
 2N+1\ge p_{2^h m}\ge |p_m|^{2^h}>(5/4)^{2^h}\ge2N+1,
$$
a contradiction. The first inequality uses $|S_r|\le2N$. All tested indices are below $100N\log(2N+1)$, since $2^{h-1}<\log(2N+1)/\log(5/4)$ and $\log(5/4)>1/5$. Only readings through twice that bound are needed for this argument.

## Linear horizon by comparing two scales

The key improvement comes from comparing the kernels at $L$ and $2L$. Split the pairs in $K_{2L}$ into two blocks of length $L$. The cross terms give exactly
$$
 K_{2L}(z)=2K_L(z)+2\Re\bigl(z C_L(z)^2\bigr)\le4K_L(z).
$$
Indeed $\sum_{0\le r<L\le s<2L}z^{s-r}=zC_L(z)^2$, and $|C_L(z)|^2\le K_L(z)$.

Set $L=64N$. Suppose $p_m^2\le p_{2m}$ for every $1\le m<2L$. Write $q_m=p_{2m}$. Thus $q_m\ge0$ for every $m<2L$ with $m\ge1$, and $q_m^2\le q_{2m}$ for $1\le m<L$. For $J\in\{L/2,L,2L\}$ put
$$
 A_J=E_J q_m,\qquad
 B_J=E_J S_{2m}=\frac{\sum_i K_J(x_i^2)}{J^2}-\frac{2N}{J}.
$$
We have
$$
 A_J\ge 2-\frac{8N}{J},\qquad
 |A_J-B_J|\le \frac{2}{J(R^2-1)}\le\frac1{4J}.
$$
The first inequality follows from (1) and the assumed tests. Kernel comparison gives $B_{2L}\le B_L+N/L$, so
$$
 A_{2L}\le A_L+\frac NL+\frac{3}{8L}.\tag{2}
$$
The even terms of $2E_{2L}q_m$ are exactly $E_L q_{2m}$. The odd terms are nonnegative. Therefore
$$
 E_L q_m^2\le E_L q_{2m}\le 2A_{2L}.
$$
With $V_L=E_L[(q_m-2)^2]$, equation (2) gives
$$
 V_L\le 2A_{2L}-4A_L+4(1-1/L)
 \le \frac{18N}{L}-\frac{13}{4L}<\frac12.\tag{3}
$$
On the other hand, the even terms of $2V_L$ alone give
$$
 \begin{aligned}
 2V_L
 &\ge E_{L/2}[(q_{2m}-2)^2]\\
 &\ge E_{L/2}(8q_m-13)\\
 &\ge 8(2-16N/L)-13=1.
 \end{aligned}
$$
Here $(u-2)^2\ge2u-5$ follows from $(u-3)^2\ge0$, and $q_{2m}\ge q_m^2\ge4q_m-4$. This contradicts (3) and proves the stated linear bound.

## Consequence for the Gaussian schedule

In [HeatPrimeTest.md](HeatPrimeTest.md), take $j=k^2$, $H=k^4$ and the zeta family of positive ordinates through $2k$, with multiplicity. There are $N=O(k\log(2k))$ entries. Thus $256N\le k^2$ eventually, and the full comparison fits the original block. A fixed zero with $\beta>1/2$ makes the corresponding modulus
$$
 \exp\!\left(k^4(\beta-1/2)+\frac{k^2}{4}(\beta^2-1/4-\gamma^2)\right)
$$
exceed three eventually. The paper comparison error $3/4$ is sufficient for the test. Conversely, on RH, the uniform asymptotic $P_m=1/2+o(1)$ on this schedule gives $P_{2m}-P_m^2=1/4+o(1)$ whenever $2m\le k^2$. For that direction the full asymptotic matters. An absolute error bound of one alone gives no such conclusion.

The argument leaves the arithmetic question open. Can one prove $P_{2m}\ge P_m^2$ for all $1\le 2m\le k^2$ on arbitrarily late blocks directly from the prime sums?

## Quantitative corollary

Under the finite hypotheses above, some $1\le m<128N$ actually satisfies
$$
 P_m^2-P_{2m}>\frac{R^{2m}}{50}.
$$
To see this, take $\delta=1/50$ and suppose $p_m^2\le p_{2m}+\delta$ throughout $1\le m<2L$, with $L=64N$. Now $q_m\ge-\delta$ and $A_J\ge 2-8N/J-\delta$. The comparison (2) is unchanged. The even terms of $2E_{2L}(q_m+\delta)$ give
$$
 E_L(q_m^2)\le E_L(q_{2m}+\delta)
 \le 2A_{2L}+2\delta.
$$
Consequently $2V_L\le36N/L+8\delta$. In the opposite direction,
$$
 (q_{2m}-2)^2\ge2q_{2m}-5\ge8q_m-13-2\delta
$$
implies $2V_L\ge3-128N/L-10\delta$. At the chosen constants these inequalities require $4/5\le 2V_L\le289/400$, a contradiction.

In particular, for the zeta readings $B_{\zeta,j,m}$ and any schedule $H(j)\ge j$ of [HeatPrimeTest.md](HeatPrimeTest.md), abbreviate $P_m=B_{\zeta,j,m}$ within each block. Then
$$
 \boxed{\lim_{j\to\infty}\max_{1\le 2m\le j}
 \frac{\log(1+[P_m^2-P_{2m}]_+)}{2mH(j)}=D_\zeta.}
$$
Indeed, sections 3 and 4 of that note give $N=O(\sqrt j\log(2j))$ positive-ordinate copies, $|P_m-U_m|\le3/4$ uniformly for all sufficiently late blocks, and $[\log R]_+/H(j)\to D_\zeta$. Put $R_+=\max(1,R)$. The bound $|P_r|\le(2N+1)R_+^r$ shows that the maximum is at most
$$
 \frac{\log R_+}{H(j)}
 +\frac{\log(1+(2N+1)^2+(2N+1))}{2H(j)}.
$$
For $D_\zeta>0$ eventually $R\ge3$ and $256N\le j$, so the quantitative corollary gives the lower bound $(\log R)/H(j)-(\log 50)/(2H(j))$. For $D_\zeta=0$ nonnegativity suffices. This recovers the displacement without requiring the supremum to be attained.
