# A linear horizon for the two-index power test

**12 December 2026.** For $N$ complex numbers and their conjugates the original triangular-kernel proof below gives $m<128N$ and a determinant defect greater than $R^{2m}/50$. Keeping the squared remainder improves these to **$m<32N$ and $R^{2m}/32$** with unit reading errors and $R\ge3$. The Gaussian application uses at most $\lfloor11 k\log(2k)\rfloor$ determinants for all sufficiently large $k$.

[LinearPowerDefect](Analysis/LinearPowerDefect.lean) verifies both bounds using [DiskPowerDetection](Analysis/DiskPowerDetection.lean). The argument by repeated doubling is included for comparison. The last sections separate the checked strip and growth results from the outstanding analytic and arithmetic inputs for actual prime sums.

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

## A shorter test by retaining the square

[LinearPowerDefect.lean](Analysis/LinearPowerDefect.lean) also proves a strengthened finite result in `paired_power_defect`. For $s>0$ let $R\ge3s$. It suffices to assume $|P_r-U_r|\le s^r$ at the positive indices
$$
 r<16N \quad\text{or}\quad r=2m,\quad 1\le m<32N.
$$
For some $1\le m<32N$,
$$
 P_m^2-P_{2m}> R^{2m}/32 .
$$
The index may depend on the readings. The older product proof selects an index before the perturbations. The two assertions have different quantifiers.

Normalize by $R^m$ as above. Write $u_H=K_H(a^2)/H^2$ for the boundary occurrence $a$. Retaining the last square in
$$
 p_m^2=2c\,t_mS_m-c^2t_m^2+2c\,t_m(p_m-S_m)+(p_m-ct_m)^2
$$
gives, for every $c\ge0$,
$$
 E_Hp_m^2\ge(2c-c^2/2)(1+u_H)-4cN/H+(c^2-2c)/H+E_H(p_m-ct_m)^2 .
$$
At $c=2$ the correction $(c^2-2c)/H$ vanishes. To use the extra square choose $J=8N$, $L=2J$, and suppose $p_m^2\le q_m+\delta$ for $m<2L$, with $q_m=p_{2m}$ and $\delta=1/32$. Put $A_H=E_Hq_m$. At $J$ use $c=3/2$ to get
$$
 A_J\ge 9/8-\delta+(15/8)u_J+(\delta-3/4)/J.
$$
At $L$ use $c=7/4$. The even part of the squared remainder alone contributes at least
$$
 \tfrac12 E_J(q_m-\tfrac74 t_{2m})^2
 \ge A_J-\tfrac74(u_J-1/J)-\tfrac12(1-1/J)
$$
by $x^2\ge2x-1$. Thus
$$
 A_L\ge \frac{67}{32}+\frac{85}{32L}+\frac18u_J+\frac{63}{32}u_L.
$$
The upper variance comparison from the paper, now with the mass of the constant retained, gives
$$
 0\le 2V_L\le -4A_L+4N/L+3/(2L)+(4-2/L)\delta+8(1-1/L).
$$
It follows that $A_L\le67/32-105/(64L)$. The finite corrections make the contradiction strict for every $N\ge1$. This preserves the boundary occurrence even when the boundary point is real or repeated.

## The strip and an explicit schedule

Write $N_k=N(2k)$ for the number of positive ordinates through $2k$ with multiplicities and $S_{k,r}(b)=e^{brk^4}$. In [ShortHeatDeterminant](Analysis/ShortHeatDeterminant.lean), `count_defect_at` takes $s=e^{bk^4}$. An atom of modulus at least $ds$ with $d\ge3$ forces a defect greater than $(d^2/32) S_{k,2m}(b)$ at some $m<32N_k$. Even $d=3$ beats the quarter allowance. Each fixed zero with $\beta-1/2>b$ eventually meets the test for any fixed $d$, since
$$
 \log (|z_\rho|/s)=k^4(\beta-1/2-b)+k^2(\beta^2-\gamma^2-1/4)/4.
$$
Consequently for $b\ge0$ the comparisons $|P_r-2\,\mathrm{trace}(k,r)|\le S_{k,r}(b)$ on the stated reading indices and the bounds $P_m^2\le P_{2m}+S_{k,2m}(b)/4$ for $1\le m<32N_k$ need hold together only on arbitrarily late blocks to give $D_\zeta\le b$. The half-centered comparison within $1/16$ through $r<64N_k$ gives the converse, including the endpoint.

The checked zero count $N_k\sim k\log(2k)/\pi$ gives a schedule independent of the zeros. For any $c>32/\pi$, take
$$
 M_k=\lfloor c k\log(2k)\rfloor,\qquad
 32N_k\le M_k,\qquad 2M_k\le k^2
 \quad\text{eventually}.
$$
In particular $c=11$ works. [HeatDeterminantRate](Analysis/HeatDeterminantRate.lean) proves the displayed determinant growth limit above at $j=k^2,H=k^4$ with $1\le m\le M_k$, and also on the original $2m\le k^2$ block under unit comparison. The corrected trace $2\,\mathrm{trace}+1/2$ needs no analytic premise. For prime readings it is enough that the comparison error be at most $e^{\varepsilon rk^4}$ uniformly for $1\le r\le 2M_k$, eventually for each $\varepsilon>0$.

## The remaining prime estimates

For $n=rk^4$ and $a=rk^2$ put $A_r=e^{n+a/4}$, $F_r=e^{n/2+a/16}$ and $g(v)=e^{-(v-n)^2/a}/\sqrt{\pi a}$. Use the two sums
$
 G_r=\sum_{p\le e^{2n}}(\log p)g(\log p),\qquad
 V_r=\sum_{\ell\ge2}\Lambda(\ell)g(\log\ell).
$
The first sum runs over primes. The normalized prime reading is $P_r=(A_r-G_r)/F_r$. Since $A_{2m}=A_m^2$ and $F_{2m}=F_m^2$, its determinant defect is
$
 P_m^2-P_{2m}=\frac{G_m^2+G_{2m}-2A_m G_m}{F_m^2}.
$ With $Z_r=2\,\mathrm{trace}(k,r)$ the exact identity is
$$
 P_r-Z_r=\underbrace{(A_r-V_r)/F_r-Z_r}_{C_{k,r}}
          +\underbrace{(V_r-G_r)/F_r}_{O_{k,r}}.
$$
[HeatDeterminantComparison](Analysis/HeatDeterminantComparison.lean) identifies $V_r$ with the right-edge integral and bounds $0\le O_{k,r}\le3 e^{\varepsilon n}$ for every $\varepsilon>0$, all sufficiently large $k$, and **all** $r\ge1$. To bound the full square series, put $\sigma=1+\varepsilon$ and use
$$
 -(2x-n)^2/a\le-\sigma x+\sigma n/2+\sigma^2a/16
 \le-\sigma x+n/2+a/16+\varepsilon n
$$
when $(2+\varepsilon)a\le8n$. The remaining sum $\sum\Lambda(\ell)\ell^{-\sigma}$ is absolutely convergent. The odd higher powers and prime cutoff use the uniform majorants in `RunOddLimit` and `RunPrimeReading`. Taking $\varepsilon/2$ absorbs fixed constants. Hence the rate bound for $P_r-Z_r$ is equivalent to the same rate bound for $C_{k,r}$.

Two inputs suffice in `rh_of_contour_rate_and_sign` with $c=11$.

1. **Open in Lean, analytic comparison.** For each $\varepsilon>0$ eventually $|C_{k,r}|\le e^{\varepsilon rk^4}$ for every $1\le r\le2M_k$. This is a moving-slope contour estimate, including the discarded zeros. The paper argument in [HeatPrimeTest, section 3](HeatPrimeTest.md) gives a stronger error. Right-line inversion by itself does not shift the contour.
2. **Open arithmetic sign.** For arbitrarily large $k$, simultaneously for $1\le m\le M_k$, prove
   $$
    G_m^2+G_{2m}\le2 A_m G_m .
   $$
   Equivalently $P_m^2\le P_{2m}$. Under the first input, the weaker requirement that for every $b>0$ there are arbitrarily late blocks satisfying $P_m^2-P_{2m}\le e^{2bmk^4}$ throughout the block is already equivalent to RH. Those blocks may depend on $b$.

For general readings the rate comparison alone does not force the exact sign on RH. For example, $P_r=2\,\mathrm{trace}(k,r)-1$ has unit error and tends uniformly to $-1$ on RH. For that converse `log_prime_sign_iff_of_centered` uses $|P_r-Z_r-1/2|\le 1/16$ only through $2M_k$. Neither this sharper centering nor a separate prime-square asymptotic is required for the forward implication.

## Two limits remove the comparison input

There is also a prime criterion using the same $M_k=\lfloor11k\log(2k)\rfloor$ with a different order of limits. Allow an integer center increment $H$ at slope $k^2$. Use the same formulas for $A_r,G_r,F_r$ above with $n=rH$ and $a=n/k^2$. Then
$$
 \mathrm{RH}\quad\Longleftrightarrow\quad
 \text{for arbitrarily large } k,\ \text{for arbitrarily large } H,\
 \forall\,1\le m\le M_k,\quad G_m^2+G_{2m}\le2A_m G_m.
$$
For $b\ge0$, replacing the last inequality by $P_m^2-P_{2m}\le e^{2mHb}/4$ characterizes $D_\zeta\le b$. Here the only open step towards RH is to establish the arithmetic condition. The order of the quantifiers matters. These statements do not let us prescribe $H=k^4$.

The [fixed rectangle theorem](Analysis/RunPrimeCriterion.lean) supplies a comparison at each integral slope separately. At slope $k^2$ it initially retains zeros through $2k^2$. For $\gamma>2k$ the rate $\beta-1/2+(\beta^2-\gamma^2-1/4)/(4k^2)$ is strictly negative. There are finitely many discarded zeros for each $k$, so all their contributions vanish as $H\to\infty$. This leaves exactly the cutoff $2k$. Any fixed zero outside the proposed strip has rate above $b$ for all sufficiently large $k$. Its atom then grows faster than $e^{bH}$ as $H\to\infty$, forcing a violation by the finite result. In the converse direction the scaled trace decays at each fixed slope, including the endpoint. The half correction gives the exact sign on RH.

The generic [iterated determinant theorem](Analysis/IteratedHeatDeterminant.lean) and the comparison supplied by [RunPrimeCriterion](Analysis/RunPrimeCriterion.lean) compose as follows.

```lean
import RiemannResearch.Analysis.IteratedHeatDeterminant
import RiemannResearch.Analysis.RunPrimeCriterion

namespace RiemannResearch.Analysis.PrimeRuns
open PrimePhasePassage.SharedArray

theorem prime_iterated_determinants :
    IteratedPrimeSign ↔ RiemannHypothesis :=
  iterated_prime_sign_iff_RH prime_comparison

theorem prime_iterated_strip {b : ℝ} (hb : 0 ≤ b) :
    IteratedBound runReading b (1/4) ↔ maximalDisplacement ≤ b :=
  iterated_bound_iff_strip prime_comparison hb

#print axioms prime_iterated_determinants
#print axioms prime_iterated_strip

end RiemannResearch.Analysis.PrimeRuns
```
