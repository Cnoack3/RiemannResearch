# A quantitative multiplicity test on one running-LCM Palm window

Let $D=N+1$, $L=\log D$, $\rho=1/2+i\gamma$, and $w=1/64$. Write $A_N$ for the legal diagonal and $Q_N$ for the ordinary residue kernel after deleting evaluation at zero, evaluated on the diagonal. Both use angular frequency $\gamma+2\pi x/L$. Put

$$
 S(x)=1-\operatorname{sinc}^2(\pi x),\qquad
 \Delta_N(W)=\int_W(Q_N(x)-A_N(x))\,dx,\qquad
 \operatorname{sinc}(t)=\frac{\sin t}{t},\quad \operatorname{sinc}(0)=1.
$$

The Lean window statements use $D=D_j=\operatorname{lcm}(1,\ldots,j+4)$ and $N=N_j=D_j-1$. The letter $m$ below is any positive integer **at most** the analytic order at $\rho$. At each such anchor $Q_N-A_N\ge0$ pointwise by legal subspace inclusion.

| Result on the running-LCM tower | Sufficient stage condition | Evidence |
|---|---|---|
| At least $2^{-31}$ for $m\ge2$ | $L\ge4$ and $E_N(\gamma,1/1024)\le 2^{-26}$ | Lean, [multiple threshold](RH/ParetoPalmMultiplicityThreshold.lean) |
| At least $2^{-20}$ for $m\ge3$ | $L\ge4$ and $E_N(\gamma,w)\le 2^{-18}$ | Lean, same module |
| At least $2^{-18}$ for $m\ge2$ | $L\ge 2^{18}(41+\log(n+1))$ with $n=\lceil 1+\lvert\gamma\rvert+\pi/32\rceil$ | Paper proof in §§3–4 |
| Lower limit at least the full lost-mode integral on any bounded measurable window | Fixed $m$, $\log(2+\lvert\gamma\rvert)/L\to0$ and order at least $m$ along the sequence | Paper proof in §§3–4 |
| Exact limiting trace for the specified modes | Fixed anchor and the pointwise legal diagonal limit | [Conditional Lean transfer](RH/ParetoLCMModeTrace.lean) |

The thresholds are independent of the anchor. Each finite-height assertion has a common stage for $|\gamma|\le T$ by using $T$ in the error bound. The estimates do not give one starting stage for unrestricted height.

## 1. Constants from the class row and auxiliary kernel

In [the original proof](https://github.com/Cnoack3/RiemannResearch/commit/8afe1530aa2075668fac6e7c8e9d9e2c046cd81f), the strip constant is $B=e\sum_{q\ge1}q^{-5/4}=e\zeta(5/4)$. The existential witness was $M_0=2B+1$, hence $C_0=32^4 M_0^2$. The squared norm estimate immediately before the final relaxation is $\|\mathrm{row}\|^2\le4B^2L$. The integral test gives $\zeta(5/4)\le5$ and $e<2.8$, so the normalized row has norm at most $28$. At the original radius $1/32$ this gives $C=784\cdot32^4=822083584$ for $L\ge1$.

For $s(z)=\rho+2\pi i z/L$ the strip conditions are $\Re s>1/4$ and $(1/2-\Re s)L\le1$. It suffices that $2\pi R\le\min(1,L/4)$ on the open disk $|z|<R$. For $L\ge4$ take $R=2/13$. The [Mellin jets](RH/ParetoTrialMellinJets.lean) vanish through degree $m-1$. For a physical generator the normalized complex pairing agrees with its Mellin transform times $L^{-1/2}$ as a germ, by agreement on the real diameter. Factoring $z^m$ passes through finite complex linear combinations. Apply the higher-order Schwarz bound to the pairing with the projected row $y$. Its value at $x$ is $\|y\|^2$ and its disk bound is $28\|y\|$. Cancelling the norm when nonzero gives

$$
 A_N(x)\le784(|x|/R)^{2m},\quad |x|<R.
$$

In particular the quartic coefficient on the larger disk is $784(13/2)^4=1399489$. See [the numerical row estimates](RH/ParetoComplexClassRowBound.lean) and `legal_diagonal_of_mellin_jets` in [the disk proof](RH/ParetoPalmMultipleQuartic.lean).

The [auxiliary comparison](RH/ParetoResiduePalmUniform.lean) uses

$$
 H=2(1+\zeta(3/2))^2+1+6\zeta(2)\le45,\qquad
 E_N(\gamma,b)=H\frac{1+|\gamma|+2\pi b}{L}.
$$

Here $\zeta(3/2)\le3$ and $\zeta(2)\le2$. For $L\ge1$ and $E_N(\gamma,b)\le1/2$ the Schur comparison gives $|Q_N(x)-S(x)|\le8E_N(\gamma,b)$ throughout $|x|\le b$. The pivot condition is used before estimating the Schur quotient.

## 2. A numerical lower bound with the monomial remainder

On $0\le x\le w$ one has $S(x)\ge3x^2$. Indeed $u=\pi x\le1/16$, and the sine quintic upper bound and cubic lower bound give $0\le\operatorname{sinc}(u)\le1-33u^2/200$. Squaring gives $S(x)\ge 8u^2/25\ge3x^2$.

For the proposed interval argument take $c=3$, $C=1399489$, $a=1/2048$. Then $8Ca^2\le c$ and $2a=1/1024\le w$. On $[a,2a]$ we have $A_N(x)\le cx^2/2$. For $L\ge4$ and $E_N(\gamma,2a)\le1/2$ this gives

$$
 \Delta_N([0,w])\ge \frac{7ca^3}{6}-8a E_N(\gamma,2a).
$$

We can keep more of the integral. For $0\le b\le w$, set $K_m=784(13/2)^{2m}$. The exact identity at a finite stage is

$$
\begin{aligned}
\Delta_N([0,w])
={}& b^3-\frac{K_m b^{2m+1}}{2m+1}
  +\int_0^b(Q_N-S)\,dx\\
 &+\int_0^b(S-3x^2)\,dx
  +\int_0^b(K_m x^{2m}-A_N)\,dx
  +\int_b^w(Q_N-A_N)\,dx .
\end{aligned}
$$

The last three integrals are nonnegative. Thus for $L\ge4$ and $E_N(\gamma,b)\le1/2$ the [finite-stage jet bound](RH/ParetoPalmMultiplicityThreshold.lean) is

$$
 \boxed{\displaystyle
 \Delta_N([0,w])\ge b^3-\frac{K_m b^{2m+1}}{2m+1}-8bE_N(\gamma,b).}
$$

* For order at least two choose $m=2$, $b=1/1024$. The first two terms give $3843391/5629499534213120$. Subtracting $E_N/128$ leaves more than $2^{-31}$ if $E_N\le2^{-26}$. One sufficient condition for all $|\gamma|\le T$ is $L\ge45\cdot2^{26}(1+T+\pi/512)$.
* For order at least three choose $m=3$, $b=w$. The first two terms give $33321201/17592186044416$. Subtracting $E_N/8$ leaves more than $2^{-20}$ if $E_N\le2^{-18}$.
* For $m\ge3$ each increase of $m$ multiplies the subtracted monomial integral by $(13b/2)^2(2m+1)/(2m+3)$. The basic lower bound $3x^2$ still limits the precision of this argument.

The formal thresholds use weak inequalities. At a critical zero, a strict reading below $2^{-31}$ at even one stage meeting the stated error test excludes order two or higher. Cofinal readings below it suffice without computing the first valid stage. The Lean theorem `lcmPalmDeficit_eventually_uniform` also allows moving centers with $(1+|\gamma_j|)/L_j\to0$, testing the multiplicity at each stage.

## 3. The full lost-mode lower bound with a finite-period error

**Paper proof.** This strengthens the one-sided argument in [the running-LCM note, §2](RUNNING_LCM_PALM_LIMIT.md). It uses periodicity and the vanishing moments. It does not require constructing approximating legal trials.

Use the orthonormal shifted Legendre polynomials $P_k$ on $[0,1]$, with $P_0=1$. For $e_x(u)=e^{-2\pi i x u}$ let

$$
 c_k(x)=\int_0^1 e_x(u)P_k(u)\,du,\quad
 p_x(u)=\sum_{k=0}^{m-1}c_k(x)P_k(u),\quad
 R_x(u)=e_x(u)-p_x(u).
$$

Use the same polynomial also for $u>1$. Write $d_m(x)^2=\|R_x\|_{L^2(0,1)}^2$ and $F_m(x)=\sum_{k=1}^{m-1}|c_k(x)|^2$. Orthogonality gives the exact identity $S(x)-d_m(x)^2=F_m(x)$. Centering at $1/2$ gives the squared cosine or sine coefficients in [the repository's convention](RH/ParetoLCMModeTrace.lean). The sign choice for $P_k$ drops out.

A complex legal $f$ has period $D$, vanishes on multiples of $D$, and has squared norm $\sum_{r=1}^{D-1} w_r|f(r)|^2$ with

$$
 w_r=\sum_{q\ge0}\frac{1}{(qD+r)(qD+r+1)}.
$$

Indeed each generator $g_d(n)=(n\bmod d)/d$ has $d\mid D$. Its [Mellin transform](RH/ParetoAtomMellinSignature.lean) is $\zeta(s)(1/d-d^{-s})/s$. It follows by linearity and differentiation at $\rho$ that for every polynomial $p$ of degree below $m$,

$$
 \int_1^\infty f(\lfloor t\rfloor)t^{-3/2-i\gamma}p(\log t/L)\,dt=0.
$$

For a fixed stage the periodic sequence is bounded. On a small disk about $\rho$ the differentiated integrands are dominated by a constant times $t^{-5/4}(1+\log t)^m$. Thus replacing $e_x$ by $R_x$ in the normalized evaluation is exact, also on the tail $t\ge D$.

Put $h_x(t)=t^{-3/2-i\gamma}R_x(\log t/L)$ and, for $1\le r<D$, set

$$
 a_r=\int_r^{r+1} h_x(t)\,dt,\qquad
 b_r=\sum_{q\ge1}\int_{qD+r}^{qD+r+1} h_x(t)\,dt,\qquad
 v_r=\frac{\overline{a_r+b_r}}{\sqrt{L}\,w_r}.
$$

In the weighted space, with inner product linear in the second variable, $\langle v,f\rangle=L^{-1/2}\sum_r(a_r+b_r)f(r)$. If $P$ is projection onto the physical legal subspace, the [isometry into the class fiber](RH/ParetoLegalCriticalPalmOrder.lean) and [diagonal identity](RH/ParetoLegalCriticalPalmDiagonal.lean) give $A_N(x)=\|Pv\|^2$. Define the first-period remainder

$$
 J_r=\int_r^{r+1}\frac{|R_x(\log t/L)|^2}{t}\,dt-\frac{|a_r|^2}{w_r}.
$$

It is nonnegative by Cauchy–Schwarz and $w_r\ge\int_r^{r+1}t^{-2}\,dt$. Changing variables $u=\log t/L$ in the sum and using Pythagoras gives the exact decomposition

$$
\begin{aligned}
 Q_N(x)-A_N(x)={}&F_m(x)+(Q_N(x)-S(x))+\|(I-P)v\|^2\\
 &+\frac{1}{L}\sum_{r=1}^{D-1}J_r
 -\frac{1}{L}\sum_{r=1}^{D-1}
 \frac{2\Re(a_r\overline{b_r})+|b_r|^2}{w_r}.
\end{aligned}
$$

The tail cross term is signed. For explicit bounds put

$$
 U_m(u)=1+\left(\sum_{k<m}|P_k(u)|^2\right)^{1/2},\quad
 B_m=\sup_{0\le u\le1}U_m(u),\qquad
 V_m(L)=\sum_{q\ge1}q^{-3/2}
 \sup_{1\le u\le1+\log(q+1)/L}U_m(u).
$$

Bessel's inequality gives $\sum_{k<m}|c_k(x)|^2\le1$, hence $|R_x(u)|\le U_m(u)$ uniformly in $x$. The sum $V_m(L)$ is finite and nonincreasing in $L>0$ for fixed $m$, by polynomial growth and summability of $q^{-3/2}(1+\log(q+1))^{m-1}$. In particular $|b_r|\le D^{-3/2}V_m(L)$. Also

$$
 \frac{|a_r|}{w_r}
 \le B_m\sqrt{r(r+1)\log(1+1/r)}
 \le B_m\sqrt D,\qquad
 \sum_{r=1}^{D-1}\frac1{w_r}\le\frac{D^3-D}{3}.
$$

Thus the absolute value of the entire last term of the decomposition is bounded by $C_m(L)/L$, where $C_m(L)=2B_m V_m(L)+V_m(L)^2/3$. This controls the cross term by $O_m(L^{-1})$ without a square-root loss. On a bounded measurable $W\subset[-b,b]$, with $L\ge1$ and $E_N(\gamma,b)\le1/2$, we obtain

$$
 \boxed{\displaystyle
 \Delta_N(W)\ge\int_W F_m(x)\,dx
   - |W|\left(8E_N(\gamma,b)+\frac{C_m(L)}{L}\right).}
$$

For fixed $m$ and $(1+|\gamma|)/L\to0$ this proves the full mode **lower limit**. For $m\ge2$ the linear mode has positive integral on every bounded positive-measure window, as proved in [PalmLinearModeWindows](RH/PalmLinearModeWindows.lean). The argument works along arbitrary periods tending to infinity with their full divisor spaces.

The equality question is precise. In this regime the difference between the trace and $\int_W F_m$ differs from

$$
 \int_W \left(\|(I-P)v\|^2+L^{-1}\sum_r J_r\right)\,dx
$$

by at most the displayed error. Equality in the limit is equivalent to vanishing of this nonnegative remainder on $W$. The [conditional theorem](RH/ParetoLCMModeTrace.lean) assumes the pointwise legal diagonal limit and deduces equality, including the converse at simple zeros for the true multiplicity. The matching lower estimate for $A_N$ on the running-LCM tower is a distinct approximation problem. The [proposed mesh and legal trials](RUNNING_LCM_PALM_LIMIT.md) treat that problem at paper level.

## 4. Sharper height dependence and one remaining projection error

**Paper proof.** The same cells allow logarithmic height dependence. Put $n=\lceil 1+|\gamma|+2\pi b\rceil$ and suppose $L\ge1$. For any residual $R$ in place of $R_x$, write $Y(t)=t^{1/2-i\gamma} R(\log t/L)$ and $\alpha_r=1/(r(r+1))$. Completing the square gives

$$
 J_r=\min_{z\in\mathbb C}
 \left\{\int_r^{r+1}|Y(t)-z|^2t^{-2}\,dt+(w_r-\alpha_r)|z|^2\right\}.
$$

Here the minimizing constant is $a_r/w_r$. Suppose $|R|\le B$, $|R'|\le B'$ on $[0,1]$. On $r\le n$ take $z=0$, costing in total at most $B^2\log(n+1)$. On $r>n$ take $z=Y(r)$. Then

$$
 |Y'(t)|\le K/\sqrt{t},\qquad
 K=(1/2+|\gamma|)B+B'/L,\qquad
 w_r-\alpha_r\le2/D^2 .
$$

The variation costs at most $K^2\sum_{r>n}r^{-3}\le K^2/(2n^2)$, and the extra weight costs at most $2B^2 D^{-2}\sum_{r<D}r\le B^2$. Thus

$$
 0\le\sum_r J_r\le B^2(\log(n+1)+1)+K^2/(2n^2).
$$

For $R_x$ we can take $B=B_m$ and $B'=2\pi b+\sup_{[0,1]}(\sum_{k<m}|P_k'|^2)^{1/2}$, so $K/n$ stays bounded for fixed $m,b$.

For the auxiliary estimate, apply the cell identity to the **unrestricted** normalized combination of the two evaluation rows, with $R(u)=e_x(u)+z$, $z\in\mathbb C$. This calculation uses the two evaluation rows directly. The definition of [the unrestricted row](RH/ParetoLegalCriticalPalmOrder.lean) gives its squared norm $G_N(z)=L^{-1}\sum_r |a_r+b_r|^2/w_r$ directly, with the same omitted zero residue. Indeed the Mellin difference on a cell $[s,s+1]$ divided by the Mellin parameter $\lambda$ is $\int_s^{s+1}t^{-1-\lambda}\,dt$. Grouping these integrals by $r$ and dividing by $\sqrt{L w_r}$ gives the stated norm. This row represents the functional with coefficients $e_x+z$ on all nonzero residue classes, even if no Mellin jets vanish. Hence

$$
 G_N(z)-\int_0^1 |e_x(u)+z|^2\,du
 =\frac1L\left(-\sum_r J_r+
 \sum_r\frac{2\Re(a_r\overline{b_r})+|b_r|^2}{w_r}\right).
$$

Take $B=1+|z|$ on the whole half-line, $B'=2\pi b$, $K\le nB$, and the tail bound $V\le3B$. The last sum has absolute value at most $9B^2$. Since $B^2\le2(1+|z|^2)$, we have

$$
 \left|G_N(z)-S(x)-|z+c_0(x)|^2\right|
 \le \eta(1+|z|^2),\qquad
 \eta=\frac{2(\log(n+1)+21/2)}{L}.
$$

The reduced diagonal is $\inf_z G_N(z)$ by orthogonal projection. Testing $z=-c_0(x)$ gives $Q_N\le S+2\eta$. For $\eta\le1/2$, minimizing the lower quadratic yields

$$
 Q_N\ge S-\eta-\frac{\eta|c_0(x)|^2}{1-\eta}\ge S-3\eta .
$$

Thus in the one-sided window estimate of §3 we may replace $8E_N$ by $3\eta$ whenever $\eta\le1/2$, independently of the original pivot test. In particular, for fixed $m,b$ and $\log(2+|\gamma|)=o(L)$ we have

$$
 \Delta_N(W)=\int_W F_m(x)\,dx+
 \int_W\|(I-P)v(x)\|^2\,dx+
 O_{m,b}\!\left(|W|\frac{1+\log(2+|\gamma|)}{L}\right).
$$

The constants follow from the preceding bounds. This proves the full mode lower limit for this larger height range. It identifies a single integrated projection error for equality. The estimate does not extend by this argument to $N\le\gamma\le2N$, where the [auxiliary trace tends to zero](RH/ParetoPrimePalmMovingCenter.lean).

### A numerical consequence from the linear mode

Use $m=2$ even at higher orders. Here $P_1(u)=\sqrt{12}(u-1/2)$ up to sign. We have $B_2=3$, and $U_2(1+s)\le 3+4s$ for $s\ge0$ by the triangle inequality. In the tail,

$$
 \sum_{q\ge1}q^{-3/2}\log(q+1)
 \le\log 2+\int_1^\infty t^{-3/2}\log(3t)\,dt
 =\log 2+2\log 3+4<7.
$$

Indeed on $[q-1,q]$ for $q\ge2$, $3t\ge q+1$. Thus $V_2(L)\le 9+28/L\le16$ for $L\ge4$ and $C_2(L)<182$.

Centering the linear coefficient gives $F_2(x)=48(\int_0^{1/2}t\sin(2\pi xt)\,dt)^2$. For $0\le x\le w$, the cubic lower bound for sine gives a nonnegative lower bound on the integral, namely $(\pi x/12)(1-\pi^2x^2/10)$. Therefore

$$
 \int_0^w F_2(x)\,dx\ge
 \frac{\pi^2 w^3}{9}-\frac{\pi^4 w^5}{75}+\frac{\pi^6 w^7}{2100}
 >4.18\cdot10^{-6}.
$$

The strict bound follows using $3.1415<\pi<3.1416$ with the appropriate signs. This is an anchor-independent lower bound for the **liminf** at every fixed multiple critical anchor. At finite stages §4 gives

$$
 \Delta_N([0,w])\ge4.18\cdot10^{-6}
 -\frac{245+6\log(n+1)}{64L},\qquad
 n=\lceil 1+|\gamma|+\pi/32\rceil,
$$

provided $L\ge4$ and $\eta\le1/2$. In particular

$$
 \boxed{L\ge 2^{18}(41+\log(n+1))\quad\Longrightarrow\quad
 \Delta_N([0,1/64])>2^{-18}.}
$$

Indeed the condition implies $\eta\le1/2$, and $4.18\cdot10^{-6}-6/(64\cdot 2^{18})>2^{-18}$. Already §3 with the original auxiliary error suffices at $L\ge 2^{25}(1+|\gamma|)$, since $8E_N\le396(1+|\gamma|)/L$ there. These two stronger numerical tests are paper results.

## 5. Three different arithmetic questions

**Simplicity at critical anchors.** Prove a sufficiently small observed deficit at every critical zero. For one fixed $\gamma$, the Lean criterion needs only cofinal readings strictly below $2^{-31}$. This is an upper bound on the deficit, hence a lower estimate on legal evaluation. Neither the jet bound nor the conditional formula supplies those readings. Proving simplicity of every nontrivial zero would also require treating zeros away from the line or ruling them out.

**Horizontal multiplicity hypothesis (HMH).** Use the cumulative cutoff $0<\tau\le T$. Let $a_\tau$ be the order at $1/2+i\tau$ (zero if absent), $o_\tau$ the number of off-line occurrences there and $s_\tau=a_\tau+o_\tau$. Put $M=N(T)=\sum_\tau s_\tau$. HMH asks for

$$
 \mathcal E(T)=\sum_\tau s_\tau(s_\tau-1)
 =\sum_\tau\{a_\tau(a_\tau-1)+2a_\tau o_\tau+o_\tau(o_\tau-1)\}=o(M).
$$

For example, choose one common stage valid up to $T$, set $\delta=2^{-31}$, and denote the prescribed-window readings at that stage by $\Delta_\tau$. The threshold implies
$\sum_{a_\tau\ge2} a_\tau\le\delta^{-1}\sum_{a_\tau>0}a_\tau\Delta_\tau$.
For $U=\sum_{s_\tau\ge2}s_\tau$, split according to $a_\tau\ge2$ and $a_\tau\le1$. In the latter case a tie has $s_\tau\le2o_\tau$. Consequently

$$
 U\le\delta^{-1}\sum_{a_\tau>0}a_\tau\Delta_\tau+2\sum_\tau o_\tau,
 \qquad \mathcal E(T)^2\le U\sum_\tau s_\tau^3 .
$$

The second inequality follows from Cauchy–Schwarz on tied ordinates. Thus a sublinear occurrence-weighted sum of readings and $o(M)$ off-line occurrences, together with the [third-moment input](PALM_STOP_LOSS_AND_DENSITY.md) $\sum_\tau s_\tau^3=O(M)$, would suffice. These input estimates do not follow from fixed-anchor convergence. A finite exceptional set is consistent with HMH.

**Riemann hypothesis.** Reflection of a single off-line root of order $k$ gives at least $2k^2$ ordered pairs of distinct complex roots at that same height. In the [exterior-pair criterion](Analysis/StopLossExteriorPairs.lean), on cumulative prefixes $T_j\to\infty$ and strips of half-width $d_j\to0$, the absolute count $C_{\rm out}(T_j,d_j)<2$ infinitely often is equivalent to RH. The [fixed-window transfer](RH/ParetoPalmStopLossTransfer.lean) would suffice given vanishing readings on a fixed finite anchor set and a cofinal comparison $C_{\rm out}\le b_0+K\sum\Delta_\tau$ with $b_0<2$. This absolute comparison remains open. A multiple critical anchor and an off-line reflected pair are different obstructions. No implication from the latter to the former has been established, and RH itself permits multiple critical zeros.
