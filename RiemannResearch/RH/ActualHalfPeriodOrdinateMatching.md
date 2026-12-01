# Matching actual zeta ordinates a half-period apart

Let $\rho_j=\beta_j+i\gamma_j$ run through the nontrivial zeros with $0<\gamma_j\le T$, including multiplicities. Set $L=\log T$, $d_j=|\beta_j-\tfrac12|$ and
$$
Q_T(u)=\frac L T\sum_j d_j^2 e^{iu\gamma_j}.
$$
For $h=\pi/|u|\le1$ and $q=hL\ge2$, there are disjoint pairs of actual occurrences $(j,k)$ with $\gamma_j<\gamma_k$. Write $\delta_{jk}=\gamma_k-\gamma_j-h$, $P$ for the pairs, and $U$ for the unused occurrences. We construct the pairs using only ordinates. Uniformly in this range,
$$
\frac{|U|+\sum_{(j,k)\in P}|\delta_{jk}|/h}{TL}
  \ll b(q),\qquad b(q)=\frac{\sqrt{\log(2+q)}}q. \tag{1}
$$
In particular, if $q\to\infty$, then all but $o(N(T))$ occurrences have a partner at distance $h(1+o(1))$. If also $|u|\to\infty$, the physical distance itself tends to zero. These partners generally differ from the functional-equation partners, which have exactly the same positive ordinate.

## Exact identity and horizontal error

For this matching the following finite identity keeps all terms:
$$
\begin{aligned}
Q_T(u)
={}&\frac L T\sum_{(j,k)\in P}(d_j^2-d_k^2)e^{iu\gamma_j}\\
 &+\frac L T\sum_{(j,k)\in P}d_k^2(e^{iu\gamma_j}+e^{iu\gamma_k})
 +\frac L T\sum_{j\in U}d_j^2e^{iu\gamma_j}. \tag{2}
\end{aligned}
$$
The sum of the absolute errors from the second and third terms is
$$
\frac L T\left(\sum_{(j,k)\in P} d_k^2|e^{iu\gamma_j}+e^{iu\gamma_k}|
                +\sum_{j\in U}d_j^2\right)
 \ll \frac{\log^{5/2}(2+q)}q. \tag{3}
$$
Thus the first term of (2) and $Q_T(u)$ have the same limit whenever $q\to\infty$ and either limit exists.

## Proof of matching

The Lean theorem `moving_retained_halfTurns` constructs disjoint occurrence pairs and controls their gaps and chords from Fujii’s argument-increment estimate. The formalization uses a common fixed number of complete blocks for every origin, allowing a terminal interval of length at most $4h$. The upper and lower boundary counts together contribute $O(\log T)$. The all-arc theorem `halfTurn_all_arcs_of_tsang` uses Tsang’s quantitative argument-increment estimate. [Chronological half-turns and moving arcs](../Analysis/ActualChronologicalHalfTurn.lean)

Put $C(x,s)=N(x+s)-N(x)$ and $r_s=sL/(2\pi)$. Fujii's unconditional second moment for $S(x+s)-S(x)$ gives
$$
\int_0^{T+1}|C(x,s)-r_s|^2\,dx\ll T\log(2+sL),\qquad 0<s\le1. \tag{4}
$$
Indeed the Riemann–von Mangoldt formula for $x\ge2$ gives the smooth increment $(2\pi)^{-1}\int_x^{x+s}\log(y/(2\pi))\,dy$, plus the increment of $S$ and an error $O(1/x)$ almost everywhere. The smooth increment differs from $r_s$ by $O(s(1+|\log(x/T)|))$, of squared integral $O(Ts^2)$. On $[0,2]$ the squared integral is $O(1+L^2)$. The replacement of $T$ by $T+1$ in Fujii's formula preserves (4). Cauchy–Schwarz consequently gives, uniformly for $0<s\le h\le1$,
$$
\int_0^T |C(x,s)-C(x+h,s)|\,dx \ll T\sqrt{\log(2+sL)}. \tag{5}
$$

Choose an offset $\theta\in[0,2h)$. Retain the complete periods $(a,a+2h]\subset(0,T]$ with $a=\theta+2nh$, $n\ge0$. In each period list in increasing order the positions in $(a,a+h]$ relative to $a$ and the positions in $(a+h,a+2h]$ relative to $a+h$. Break ties arbitrarily. Pad the shorter list with dummy entries at $h$ until the lengths agree, and match entries of the same rank. Discard the pairs containing a dummy. Their number equals $|C(a,h)-C(a+h,h)|$.

For the two padded lists $(x_i)$ and $(y_i)$, the exact identity
$$
\sum_i |x_i-y_i|=\int_0^h |C(a,s)-C(a+h,s)|\,ds
$$
follows by counting entries up to $s$. In each ordered list these entries form an initial segment. The number of indices where the two indicators differ is the absolute difference of these initial-segment lengths. Integrating the indicator for a single index gives $|x_i-y_i|$. Dummy entries contribute only to the counts at $s=h$, a set of integration measure zero. The sum over real-real pairs is therefore at most this integral.

For any nonnegative function $F$ of the period origin, averaging its sum over complete periods in $\theta$ gives $(2h)^{-1}\int_0^{T-2h}F(a)\,da$. Use
$$
F(a)=|C(a,h)-C(a+h,h)|+
 h^{-1}\int_0^h|C(a,s)-C(a+h,s)|\,ds .
$$
By (5) this average is $O(T\sqrt{\log(2+q)}/h)$. Some offset attains this bound. The discarded portions at the two ends have lengths at most $2h$ and contain $O(L)$ occurrences by the unit-interval zero count. This proves (1). For $0<\epsilon\le1$ the proportion of occurrences unused or lying in pairs with $|\delta_{jk}|>\epsilon h$ is $O(b(q)/\epsilon)$ by (1) and $N(T)\asymp TL$. Taking $\epsilon=\sqrt{b(q)}$ proves the individual-gap assertion.

## Proof of the marked bound

Write $X_j=Ld_j$. Reflection $\rho\mapsto1-\overline{\rho}$ preserves the positive ordinate and its multiplicity. For $z\ge0$, Baluyot's uniform density theorem with any one fixed $0<a<8/7$ therefore gives
$$
\#\{j:X_j>z\}=2N(\tfrac12+z/L,T)\ll_a TL e^{-az}. \tag{6}
$$
The count vanishes for $z\ge L/2$. Selberg's $a=1/4$ already suffices. If $0\le m_j\le2$ and $\sum m_j\ll TL\,b$ with $0<b<1$, integration of the upper tail yields
$$
\frac1{TL}\sum_j m_jX_j^2
 \ll_a bR^2+\int_R^\infty 2z e^{-az}\,dz
 \ll_a b(1+\log^2(1/b)),\qquad R=a^{-1}\log(1/b). \tag{7}
$$
For each unmatched occurrence choose $m_j=1$. In each pair use $m_j=0$ on the lower occurrence and $m_k=|e^{iu\gamma_j}+e^{iu\gamma_k}|$ on the upper one. Because $e^{iuh}=-1$, we have $m_k=|1-e^{iu\delta_{jk}}|\le\min(2,\pi|\delta_{jk}|/h)$. Formula (1) permits $b=b(q)$ in (7), proving (3). Applying (7) to the indicators of the exceptional occurrences in the individual-gap assertion gives
$$
\frac L T\sum_{\mathrm{exceptional}\ j}d_j^2
 \ll_a \sqrt{b(q)}\big(1+\log^2(1/b(q))\big)=o(1).
$$
Thus the localized pairs alone can also be used for a limiting statement. Formula (3) gives the stronger error when all the constructed pairs are retained.

## A moving-frequency Haar law and the critical marked limit

With all weights equal to one, (1) bounds the finite exponential sum by
$$
\frac1{N(T)}\left|\sum_j e^{iu\gamma_j}\right|\ll b(q).
$$
For $q\to\infty$ the angles $u\gamma_j\bmod 2\pi$ consequently converge in distribution to Haar measure on the circle. Indeed each fixed nonzero integer harmonic uses the same bound with $q/|k|$ in place of $q$. More quantitatively, Erdős–Turán's inequality bounds the star discrepancy by
$$
D^*\ll K^{-1}+\sum_{k=1}^K\frac{b(q/k)}k
 \ll K^{-1}+\frac{K\sqrt{\log(2+q)}}q .
$$
Choose $K=\lfloor\sqrt q/\log^{1/4}(2+q)\rfloor$ for large $q$. This gives $D^*\ll\log^{1/4}(2+q)/\sqrt q$. The normalization is by occurrences with multiplicity.

For one growing harmonic the explicit formula gives a sharper bound. Let $v=|u|$, fix $a=1/4$, and suppose $\pi\le v\le aL/2$. Integrating $\cosh(vd)-1$ against (6) bounds the difference between ordinate and Landau sums, divided by $N(T)$, by $O(v^2/(a^2L^2-v^2))$. For $x=e^v$, Ford–Zaharescu's uniform Landau formula has a nearest-prime-power term of size $O(T\log(2x))$ and an error $O(x\log^2(2xT)+\log(2T)/v)$ before division by $\sqrt x N(T)$. The prime power nearest $x$ is at most $2x$, by considering powers of two. Hence
$$
\frac1{N(T)}\left|\sum_j e^{iu\gamma_j}\right|
 \ll \frac{v^2}{L^2}+\frac{(1+v)e^{-v/2}}L+L T^{-15/16}.
$$
The horizontal estimate uses reflection at each positive ordinate. Conjugation of the Fourier sum treats negative $u$. At $v\asymp\sqrt L$, the bound is $O(1/L)$.

### Uniform interval bound from the higher moments

For every arc $I$ of the circle, let $p_T(I)$ be the fraction of occurrences whose angle belongs to $I$, and let $|I|$ be its normalized length. Tsang's quantitative high-moment bound improves the preceding interval estimate to
$$
\sup_I |p_T(I)-|I||\ll \frac{\log(2+q)}q,\qquad 2\le q\le L,\quad h\le1. \tag{9}
$$
This applies to both signs of $u$. It has Fujii's fixed-frequency order when $u$ is fixed with $|u|\ge\pi$, and it controls every growing $|u|=o(L)$ uniformly. At $|u|\sim |c|\sqrt L$ its right side is $O_c(\log L/\sqrt L)$.

To prove (9), put $H=2h$, $m=\lceil\log(2+q)\rceil$, and $p=2m$. For $0<w\le 3h$ we have the normalized moment bound
$$
\left(\frac1T\int_{\sqrt T}^T
  |C(x,w)-wL/(2\pi)|^p\,dx\right)^{1/p}
 \ll m+\sqrt{m\log(2+q)}. \tag{10}
$$
For a shift $s<1$, Tsang's Theorem 4 on a dyadic interval $[Y,2Y]$ gives the $2m$-th moment of the $S$ increment divided by $Y$ bounded by
$$
(Cm)^m\big[m^m+\log^m(2+s\log Y)\big]
$$
with an absolute $C$, including the main term by $(2m)!/m!\le (2m)^m$. Sum over dyadic intervals covering $[\sqrt T/2,2T]$ and take the $2m$-th root. If $w$ reaches 1, split it into four equal shifts and apply Minkowski to the four increments on translated intervals. Since $w\le 3h$, each shift is less than one and the logarithm in the estimate is $O(\log(2+q))$. The smooth increment of the Riemann–von Mangoldt formula differs from $wL/(2\pi)$ by $O(w(1+|\log(x/T)|))$. Its normalized $L^p$ norm is $O(wp)$ by $\int_0^1|\log y|^pdy=p!$. The remaining $O(1/x)$ error is bounded on this range. Since $w\le3$, these estimates prove (10).

Take $\epsilon=(4q)^{-1}$. The inverse image of an arc of length $\lambda$ under the map $x\mapsto ux\bmod 2\pi$ consists of intervals of length $\lambda H$ with successive starting points $a_n$ at distance $H$. Keep starts in $[2\sqrt T,T-4H]$, losing at most $O(\sqrt T L)$ occurrences at the two ends. There are $M=T/H+O(\sqrt T/H+1)$ starts. For every $|t|<\epsilon H$, the interval starting at $a_n-\epsilon H+t$ of length $w=(\lambda+2\epsilon)H$ encloses the original interval. If $\lambda>2\epsilon$, the interval starting at $a_n+\epsilon H+t$ of length $w=(\lambda-2\epsilon)H$ lies inside it. For $\lambda\le2\epsilon$ the empty lower bound suffices. These enclosures cover either endpoint convention, and $w\le3h$.

Average each enclosure over $t$. Its interval starts sweep disjoint strips with total length at most $2\epsilon H M\ll\epsilon T$, contained in $[\sqrt T,T]$. For the sum of count deviations from $wL/(2\pi)$ the absolute averaged error is bounded by $(2\epsilon H)^{-1}$ times the integral of $|C(x,w)-wL/(2\pi)|$ over these strips. By Hölder and (10) it is
$$
\ll \frac T H\,\epsilon^{-1/p}
     \big(m+\sqrt{m\log(2+q)}\big).
$$
The constant count term $MwL/(2\pi)$ differs from $\lambda N(T)$ by $O(\epsilon TL+T+\sqrt T L)$, since $N(T)=TL/(2\pi)+O(T)$. Dividing these bounds by $N(T)\asymp TL$ proves (9), as $HL=2q$, $\epsilon^{-1/p}=O(1)$ and $q\le L$. This proof estimates interval counts for the occurrence measure. The horizontal weights in (2) still require the signed mark estimate.

### The ordinary count moment used in Lean

In units of one turn, choose the integer period \(M=\lceil T|u|/(2\pi)\rceil+5\). The formal input uses the even moment \(p=2\lceil\log(2+q)\rceil+2\) of the ordinary number of cutoff labels in an interval of \(w\) turns, \(0\le w\le3/2\). The center is \(wN(T)/M\). The moment is averaged over \(M\) turns and its \(p\)-th root is bounded by \(C\log(2+q)\).

To obtain this input from (10) on paper, put \(s=wH\), where \(H=2\pi/|u|\). Then \(s\le3h\). Since \(M=T/H+O(1)\), Riemann–von Mangoldt gives \(wN(T)/M=sL/(2\pi)+O(1)\) uniformly for \(H\le2\). On the interior, (10) and the triangle inequality give the moment bound after recentering. The initial segment up to \(\sqrt T\), the padding, and the windows crossing the right endpoint together contribute at most \(O((\sqrt T+1)/T)(O(L))^p=o(1)\) to the normalized moment, by the unit-interval zero count and \(p=O(\log L)\). Reversing the height coordinate treats \(u<0\). At the finitely many starts where a window endpoint meets a label, changing endpoint convention preserves the integral.

From this input Lean proves the uniform arc bound. Hermite's floor identity folds the labelled sample onto one turn. Enlarging or contracting the arc by \(1/q\) preserves a large excess or deficit across an interval of starting points. The inequality \(2^p\ge q\) absorbs the loss from integrating only over that interval. For one harmonic, the Lean proof uses the absolute envelope from Ford–Zaharescu (3.1) and the horizontal comparison (3.8). [Arc formalization](../Analysis/MovingOrdinateArc.lean) · [Single harmonic](../Analysis/MovingOrdinateHarmonic.lean)

### Critical transfer

Now prescribe $u(T)/\sqrt L\to c\ne0$. The error (3) is $O_c((\log L)^{5/2}/\sqrt L)$. Write $A_T$ for the first term of (2). The repository theorem [sqrtLog_horizontal_transfer_iff](../Analysis/ActualSquareRootHorizontalTransfer.lean) gives, for each $z\in\mathbb C$,
$$
\frac1T\sum_j\big(e^{u(\rho_j-1/2)}-e^{iu\gamma_j}\big)
       \longrightarrow \frac{c^2}{2}z
 \quad\Longleftrightarrow\quad A_T\longrightarrow z. \tag{8}
$$
Conjugacy and the functional equation enforce exact horizontal reflection at each positive ordinate. Fujii's estimate supplies a short vertical half-turn at almost every occurrence. The signed horizontal mark difference in (2) compares *two different* positive heights. Proving $A_T\to0$ for a prescribed critical frequency remains the analytic obligation. Small absolute total variation $(L/T)\sum_P |d_j^2-d_k^2|=o(1)$ would suffice. Haar convergence of the unweighted occurrences proves a statement about the phases and does not give that mark estimate.

The matching, (1)–(7), and the moving-frequency discrepancy bound are analytic deductions in this note. The existing Lean theorem supplies the transfer equivalence used in (8).

## Sorted half-turns from the prime explicit formula

Write $L=\log T$, $N=N(T)$, and $\widehat\mu_T(k)=N^{-1}\sum_j e^{iku\gamma_j}$. Assume $|u|/\sqrt L\to c>0$. For a fixed constant $E$ in the one-dimensional Erdős–Turán inequality, the Landau height envelope and uniform quarter-Selberg density give
$
 D_T^*\le E\left(\frac1H+A\frac{1+\log H}{L}
                 +B\frac{H^2u^2}{L^2}\right).
$
Here every $1\le k\le H$ must satisfy $\pi\le |ku|\le L/8$. With $H=\lfloor L^{1/3}\rfloor$ the largest frequency is $O(L^{5/6})$, and the displayed bound gives $D_T^*=O(L^{-1/3})$. The constants are uniform in $k,T$. The empirical distribution uses the half-open initial intervals $[0,t)$.

Sort all occurrence labels by $\{u\gamma_j/(2\pi)\}$, retaining repeated phases. Swap the first and second blocks of $\lfloor N/2\rfloor$ ranks and fix the last rank when $N$ is odd. For $N>0$ the mean antipodal chord cost is at most $4\pi D_T^*+(\pi+2)/N$. Since $N\asymp TL$, the repository's unmarked error is $O(L^{-1/3})$. Its product with $(\log L)^4$ tends to zero. The formalized Ingham fourth-moment estimate bounds the marked phase error by $O((\log L)^2L^{-1/6})$. Reduction modulo one discards the integer number of turns between the partner heights.

| Lean declaration | Result |
|---|---|
| `sorted_chord_mean_le` | Finite discrepancy-to-cost inequality, with ties and the odd endpoint |
| `sorted_harmonic_le`, `sorted_star_le_of_landau_selberg` | Actual coefficients and discrepancy at every admissible cutoff |
| `eventually_sorted_star_cubeRoot` | Simultaneous star bound with the optimized floor cutoff |
| `sorted_unmarked_premise`, `eventually_sorted_weighted_sixthRoot` | Unmarked transfer premise and weighted phase rate |
| `sqrtLog_horizontal_transfer_iff_sorted_imbalance` | Signed endpoint equivalence for the constructed permutation, including changing signs of $u$ |
| `sorted_imbalance_iff_log_first_mode` | Signed imbalance vanishes exactly when $L\widehat\mu_T(1)\to0$ |

The last line keeps the decaying nearest-prime-power term in the explicit formula. Its contribution after division by $T$ is $O((1+|u|)e^{-|u|/2})$. The two remaining parts of the envelope are $O(L^2/\sqrt T+L/T)$ on this band. This gives $\mathrm{landauSum}(T,u)/T\to0$. The exact half-turn identity then reduces the signed step to $\mathrm{ordinateSum}(T,u)/T\to0$, equivalently $\widehat\mu_T(1)=o(1/L)$ since $N/(TL)\to1/(2\pi)$.

An even grid exhibits the role of the horizontal marks. For even $N\ge4$, take $z_j=e^{2\pi i j/N}$ and $w_j=(1+\Re z_j)/N$. Its star discrepancy is $1/N$, and every partner is exactly antipodal. Since $\sum_j z_j=\sum_j z_j^2=0$,
$
 \sum_j w_j z_j=\frac1N\sum_j\left(z_j+\frac{1+z_j^2}{2}\right)=\frac12.
$
The signed imbalance is $1$ by the exact identity. Duplicating every phase with two equal half-weights preserves the calculation. This finite comparison concerns general marked samples. Cancellation for the actual quadratic zeta marks remains open.

**Conditional research reduction.** The three explicit inputs are `FordZaharescuHeightEnvelope`, `UniformSelbergDensity (1 / 4)`, and `ErdosTuranStar`. Their provider obligations in this proof are **Open**. The arithmetic little-o estimate for the signed endpoint is **Open**. [Sorted matching](../Analysis/ActualSortedHalfTurnMatching.lean) · [Signed cancellation](../Analysis/SortedHorizontalCancellation.lean) · [Erdős–Turán, Kuipers and Niederreiter, Chapter 2, Theorem 2.5](https://math.rice.edu/~michael/teaching/426_Spr14/Kuipers_Nied_UD.pdf)

## Sources

- A. Fujii, *On the zeros of Dirichlet L-functions. I*, Trans. Amer. Math. Soc. 196 (1974), 225–235, and *II*, 267 (1981), 33–40. Goldston, Lee, Schettler and Suriajaya state the unconditional uniform increment second moment in [Proposition 2, equation (5.6)](https://arxiv.org/pdf/2503.15449#page=4).
- S. A. C. Baluyot, *On the Zeros of Riemann's Zeta-function*, University of Rochester, §1.2 and Chapter 3. [Theorem 1.2.1](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320#page=25) uses $a=2\theta$ in (6).
- K.-M. Tsang, *Some Ω-theorems for the Riemann zeta-function*, Acta Arith. 46 (1986), 369–395, [Theorem 4](https://doi.org/10.4064/aa-46-4-369-395). The moment bound with its dependence on the order is also stated in [Trudgian, Theorem 5.1](https://www.impan.pl/shop/publication/transaction/download/product/82370#page=18).
- K. Ford and A. Zaharescu, *On the distribution of the imaginary parts of the zeros of the Riemann zeta function*, [Lemma 1, equation (3.1)](https://www.ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7), for the uniform Landau formula.
