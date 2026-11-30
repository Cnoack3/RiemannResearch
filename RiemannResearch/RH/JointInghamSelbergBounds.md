# Joint Ingham and Selberg bounds for the inclusive zero count

Write $N_+(\sigma,T)$ for the number of zeta zeros $\beta+i\gamma$ with $0<\gamma\le T$ and $\beta\ge\sigma$, counted with multiplicity. Put $N(T)=N_+(0,T)$, $L=\log T$, $d=\sigma-1/2$ and $q(\sigma)=3(1-\sigma)/(2-\sigma)$. All bounds below use this same count. A fixed positive power allowance $\varepsilon$ in a density theorem can enter its implied constant.

## The shared upper bound

On the closed half-strip $1/2\le\sigma\le1$, the cumulative dyadic paper bound gives $(T L)^q$. Guth–Maynard, Theorem 1.2, gives $T^{G(\sigma)+\varepsilon}$ with $G(\sigma)=15(1-\sigma)/(3+5\sigma)$. Taking the smaller estimate improves the curved power at every fixed $7/10<\sigma<1$ when $\varepsilon$ is sufficiently small. At $\sigma=3/4$, $q=3/5$ and $G=5/9$. For every fixed $\varepsilon>0$ there is **one constant across the strip** such that
$$
 N_+(\sigma,T)\ll_\varepsilon T^{2(1-\sigma)+6/65+\varepsilon}.
$$
To see the exact intercept for the bare powers, $q-2(1-\sigma)$ increases until $2-\sqrt{3/2}$, which is above $7/10$. On the right of $7/10$, $G\le(30/13)(1-\sigma)$ and the excess is at most $(4/13)(1-\sigma)$. At $7/10$ both powers are $9/13$ and the excess is exactly $6/65$. The original Ingham-only price was $5-2\sqrt6$. The numerical optimality concerns these upper profiles. The theorem for actual zeros retains the arbitrary positive power allowance. [Guth–Maynard, *Annals of Mathematics* 203 (2026), Theorem 1.2](https://annals.math.princeton.edu/2026/203-2/p06) · [Cumulative dyadic argument](../INGHAM_DYADIC_ONE_LOG_20261125.md#uniform-cumulative-refinement-on-the-closed-half-strip)

Lewko’s separately registered uniform coefficient $39/17$ lowers the price to $20/221+\varepsilon$. At $\sigma=9/13$ its bare power is $12/17$, coinciding with Ingham, and the excess over $8/13$ equals $20/221$. The Guth–Maynard power there is $5/7>12/17$. The same increasing-left/decreasing-right argument shows optimality for the minimum including all three profiles. Lean derives the actual count statements from the project's proved all-height Ingham estimate and the explicitly named source hypotheses, absorbing $(\log T)^{2+q}$ into $T^\varepsilon$ for the global intercept result. The sharper cumulative paper input stays available for near-line logarithmic comparisons. [Lewko registry entry, v1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-11-000010&version=1) · [JointDensityEnvelope.lean](../Analysis/JointDensityEnvelope.lean)

## The exact gain over a straight Selberg slope

Put $B=T\log T$ and $r(d)=4d/(3-2d)$ so $q(1/2+d)=1-r(d)$. The cumulative Ingham majorant factors exactly as
$$
 B^{1-r(d)}
 =B^{1-4d/3}\exp\!\left(-\frac{8d^2\log B}{3(3-2d)}\right).
$$
Against the one-log Selberg majorant $T^{1-4d/3}L$, the ratio is $\exp[-r(d)\log L-8d^2L/(3(3-2d))]$. For $X=dL$ and $L\ge1$ this is at most $\exp[-8X^2/(9L)]$. Thus $X/\sqrt L\to\infty$ gives a uniform little-o improvement over the one-log slope-$4/3$ majorant. If $X/\sqrt L\to c$ for fixed $c\ge0$, the ratio of the two displayed majorants tends to $\exp(-8c^2/9)$. A finite-height one-log slope $a$ dominates the curved majorant with unit leading factor precisely when, at $0<d\le1/2$,
$$
 a(3-2d)\log T\ \le\ 4\big(\log T+\log\log T\big).
$$
For any fixed $a>4/3$ there are fixed small displacements where this test eventually fails. This identifies a limitation of the majorant and leaves open the possibility of a stronger count. The associated Lean module also proves the all-height moving-tilt bound from the repository's formal Ingham theorem, including its two additional logarithmic powers. [CurvedSelbergGain.lean](../Analysis/CurvedSelbergGain.lean)

## The inclusive boundary and the moving endpoint

Let $N_0(T)$ count occurrences on the critical line. Reflection about that line preserves the ordinate and multiplicity. Therefore
$$
 2N_+(1/2,T)=N(T)+N_0(T),\qquad
 2N_+(\sigma,T)\le N(T)-N_0(T)\quad(\sigma>1/2).
$$
Pratt–Robles–Zaharescu–Zeindler give $\liminf N_0(T)/N(T)\ge0.417293962$ in §8. This yields, simultaneously for every choice of $\sigma(T)>1/2$,
$$
 \limsup_{T\to\infty}\frac{N_+(\sigma(T),T)}{N(T)}\le0.291353019,
 \qquad
 \liminf_{T\to\infty}\frac{N_+(1/2,T)}{N(T)}\ge0.708646981 .
$$
The first bound holds in particular at $\sigma_0(T)=1/2+1/(2L)$, where the ratio to $N(T)/e$ has limsup at most $0.291353019e=0.7919796172\ldots$. This is a quantitative improvement on the constant in the endpoint upper bound. Since $N(T)\sim TL/(2\pi)$, it still permits counts of order $T\log T$. The direct strong endpoint $o(T/e)$ requires another estimate. The source proportion is explicit in the Lean statement. [PRZZ, §8, *Research in the Mathematical Sciences* 7 (2020)](https://link.springer.com/article/10.1007/s40687-019-0199-8) · [InclusiveCriticalLineDensity.lean](../Analysis/InclusiveCriticalLineDensity.lean)

## A uniform right-strip estimate with arbitrary logarithmic saving

Fix $3/4<a<1$, $c>3/(2a)$ and $B\ge0$. For the positive-height zero count with multiplicity, one has

$$
 N_+(\sigma,T)\ll_{a,c,B}
 T^{c(1-\sigma)}(\log T)^{-B}
 \qquad (a\le\sigma\le1,\ T\ge2).
$$

Taking $c=2$ proves the exact slope-two power throughout each such strip. The constant may grow as $a\downarrow3/4$. The exponent $3/(2a)$ comes from Lewko's right-hand branch. Its endpoint at $a=3/4$ has a different bound.

**The compact interval.** Write $L=\log T$. Choose $b$ strictly between $\max\{a,5/6,(1+3/c)/3\}$ and $1$. Let $\epsilon=(1-b)(c-3/(2a))/2>0$. Lewko's uniform-away theorem with separation $a-3/4$ gives, simultaneously on $a\le\sigma\le b$,
$$
 N_+(\sigma,T)\ll_{a,\epsilon}
 T^{3(1-\sigma)/(2\sigma)+\epsilon}
 \le T^{c(1-\sigma)-\epsilon}.
$$
The last power saves $L^{-B}$ for every fixed $B$. Lewko counts both ordinate signs and includes equality at the real-part threshold, so his estimate applies directly to $N_+$. [Lewko, registered theorem and verification](https://palomar-registry.org/entry?id=PALOMAR-2026-10-11-000010&version=1)

**The interval reaching one.** For $b\le\sigma\le1$, Huxley's uniform bound is $N_+\ll T^{3(1-\sigma)/(3\sigma-1)}L^A$ with absolute constants. Set $d=c-3/(3b-1)>0$. The ratio to $T^{c(1-\sigma)}L^{-B}$ is at most a constant times $L^{A+B}\exp[-d(1-\sigma)L]$. [Iwaniec–Kowalski, Theorem 10.2 and the remarks after (10.31)](https://wiki.math.ntnu.no/_media/ma3001/2025h/analyticnumbertheory/ik_chapter_10.pdf)

Whenever the count is positive, a counted zero with ordinate $3\le\gamma\le T$ gives
$$
 (1-\sigma)L\ge \frac{1}{55.241}
 \left(\frac{L}{\log L}\right)^{1/3}
$$
by the Vinogradov–Korobov zero-free region and monotonicity of its denominator. The finitely many zeros of smaller positive ordinate all have real part strictly below $1$, so the same inequality holds for them once $T$ is large enough. The displayed lower bound grows faster than $\log L$, which absorbs $L^{A+B}$. Bounded heights are covered by enlarging the constant. [Mossinghoff–Trudgian–Yang, *Explicit zero-free regions for the Riemann zeta-function*](https://doi.org/10.1007/s40993-023-00498-y)

The repository already formalizes uniform little-$o$ of $T^{2(1-\sigma)}$ on this strip under its named analytic source propositions in $\texttt{eventually\_slopeTwo\_far\_lewko}$. The arbitrary $c,B$ formulation above is a paper deduction. [Repository theorem](https://github.com/Cnoack3/RiemannResearch/blob/c508bfc54f2e6becc7a6c58ccc7a65155900f4cd/RiemannResearch/Analysis/ActualSlopeTwoCompactDetector.lean)

## Explicit one-sided density at fixed displacement from the critical line

Let $N(T)$ count all nontrivial zeros of $\zeta$ of positive ordinate at most $T$, with multiplicity. Let $N_+(\sigma,T)$ count those with $\Re\rho\ge\sigma$. For **each fixed** $X>0$, the shifted mollified second moment of Conrey and the critical-line proportion of Pratt, Robles, Zaharescu and Zeindler imply
$$
 \limsup_{T\to\infty}\frac{N_+(1/2+X/\log T,T)}{N(T)}
 \le \min\left\{0.291353019,\
       \inf_{0\le r<X}\frac{\log C(r)}{2(X-r)}\right\},
 \qquad
 C(r)=1+\frac{1-e^{-2r}}{e^{8r/7}-1},\quad C(0)=\frac{11}{4}.
$$
This is a paper deduction using published unconditional theorems. The critical-line input and finite reflection transfer are treated separately in the accompanying Lean file. The moment corollary here has a height limit for each fixed scaled displacement. Monotonicity also gives a uniform additive remainder on the scale of $N(T)$. A relative bound comparable with the displayed profile at growing $X$ would require a quantitative error.

At $X=1/2$ the critical-line proportion gives $0.291353019$. At $X=2,3,4$, inserting $r=1.14,2.14,3.13$ respectively gives upper bounds $0.167981,0.052007,0.016265$. These are rounded upward evaluations at stated choices. Optimality of those choices is unnecessary.

### The exact moment and its length

Write $L=\log H$, $y=H^\theta$, and fix a real polynomial $P$ with $P(0)=0$ and $P(1)=1$. Set
$$
 B_H(s)=\sum_{n\le y}\mu(n)P\!\left(\frac{\log(y/n)}{\log y}\right)n^{-s}.
$$
First take $0<\theta<4/7$ and a fixed real $r$. Conrey's §5 proposition uses the Gaussian kernel $K_\Delta(t)=e^{-t^2/\Delta^2}/(\sqrt\pi\Delta)$, $\Delta=H^{1-\delta}$ with $\delta>0$ taken sufficiently small. In his two independent zeta shifts put $a=b=r$ and in the two mollifiers put $P_1=P_2=P$. Real coefficients give a squared absolute value on the integration line. Uniformly in $w\in[H,2H]$, the Gaussian mean of
$$
 f_H(t)=\left|\zeta(1/2+r/L+it)B_H(1/2+it)\right|^2
$$
has main term
$$
 C_\theta(r,P)=1+\frac{1}{\theta}
  \left(\int_0^1e^{-2rz}\,dz\right)
  \int_0^1(P'(x)-\theta r P(x))^2\,dx .
$$
The differentiation in Conrey's proposition acts on both the polynomial and the exponential twist. In particular the zeta is shifted and the mollifier stays centered at $1/2$. Conrey, Ghosh and Gonek's Theorem 1 gives the same expression directly for $\int_1^T f_T(t)\,dt/T$ at $0<\theta\le1/2$, upon taking $c=1/2$, $Q_1=Q_2=1$ and $a=b=r$. [Conrey, §§4–5, especially the proposition on p. 11](https://maths.dur.ac.uk/users/herbert.gangl/morethan2_5.PDF) · [Conrey, Ghosh and Gonek, Theorem 1, pp. 186–187](https://aimath.org/~kaur/publications/23.pdf)

To pass from the Gaussian moment to a sharp count without any end-weight convention, put $A=\Delta\log H=o(H)$. For $H+A\le t\le 2H-A$, the mass $\int_H^{2H}K_\Delta(t-w)\,dw$ is $1-o(1)$ uniformly. Integration in $w$, Tonelli and positivity thus give
$$
 H^{-1}\int_{H+A}^{2H-A} f_H(t)\,dt\le C_\theta(r,P)+o(1).
$$
The discarded heights contain $O((A+1)\log H)$ zeta zeros by the Riemann–von Mangoldt formula, including multiplicity. Their count is $o(H\log H)$. The Gaussian estimate only uses the source's admitted lengths $\theta<4/7$. [Conrey, §5](https://doi.org/10.1515/crll.1989.399.1) · [Riemann–von Mangoldt formula](https://mathworld.wolfram.com/Riemann-vonMangoldtFormula.html)

### Littlewood's rectangle with both horizontal edges

Fix $v=1/2+r/L$ and use $F_H(s)=\zeta(s)B_H(s-r/L)$, so that $|F_H(v+it)|^2=f_H(t)$. Choose a large fixed $c>1$. The constant Dirichlet coefficient of $F_H$ is 1. For all large $H$, the sum of the absolute values of the remaining coefficients weighted by $n^{-c}$ is bounded by
$$
 \zeta(c)\bigl(1+\|P\|_\infty e^{\theta\max(r,0)}(\zeta(c)-1)\bigr)-1 .
$$
Choose $c$ so that this is less than $1/2$. The power series for $\log F_H$ on the right edge gives an absolutely convergent Dirichlet series with zero constant coefficient and uniformly bounded weighted coefficient sum. Since the integral of $n^{-it}$ over any interval is bounded by $2/\log 2$ for $n\ge2$, the right-edge integral of $\log|F_H|$ is $O_{c,P,r}(1)$.

Choose each horizontal height within one unit *inside* the trimmed interval, avoiding ordinates of zeros of the product. For either chosen height $h$, the analytic function
$$
 G_h(z)=\tfrac12\bigl(F_H(z+ih)+\overline{F_H(\bar z+ih)}\bigr)
$$
equals $\Re F_H(x+ih)$ for real $x$. Its value at $c$ exceeds $1/2$. In a fixed disk about $c$ whose smaller concentric disk contains $[v,c]$, its size is at most a fixed power of $H$. Indeed the poles are outside the disk for large $H$, zeta has polynomial growth on fixed vertical strips away from its pole, and the Dirichlet polynomial has length $H^\theta$ with uniformly bounded coefficients after the shift. Jensen's formula then gives $O(\log H)$ real crossings of $\Re F_H=0$ on the segment. Between successive crossings the continuous argument ranges in a half-plane, with its branch fixed by the small argument at $c+ih$. Its integral over the segment is therefore $O_{c,P,r}(\log H)$. This applies at both heights. Left-edge zeros can be handled by taking the limit of an outward shift of that edge with the product held fixed. Their distance weight tends to zero and their logarithmic singularities in the vertical integral are integrable.

The rectangle lies entirely at positive large height and is pole-free. Littlewood's lemma counts the zeros of $F_H$ with weight $\Re\rho-v$. Every zeta zero inside occurs with at least its zeta multiplicity. Using Jensen's inequality on the left edge, of length $H(1+o(1))$, proves
$$
 2\pi\sum_{H<\gamma\le2H}(\beta-v)_+
       \le \tfrac H2\log C_\theta(r,P)+o(H).
$$
In passing to the full dyadic interval, the discarded ordinates contribute $O((A+1)\log H)=o(H)$ to this weighted sum, since $(\beta-v)_+$ stays bounded. Here and below $u_+=\max(u,0)$. [Conrey, §3, equations (36)–(38), for the Littlewood and arithmetic-mean step](https://maths.dur.ac.uk/users/herbert.gangl/morethan2_5.PDF)

### Optimization and cumulative normalization

Put $a=\theta r$ and $Y=e^{-ax}P(x)$. The quadratic integral is $\int_0^1e^{2ax}Y'(x)^2\,dx$, with $Y(0)=0$ and $Y(1)=e^{-a}$. Weighted Cauchy–Schwarz gives the minimum $2a/(e^{2a}-1)$, with value 1 at $a=0$. Equality occurs for $P(x)=\sinh(ax)/\sinh(a)$, or $P(x)=x$ at $a=0$. To use only polynomial inputs, approximate this optimizer in $C^1[0,1]$ by its Taylor polynomials divided by their values at 1. They vanish at 0 and converge in the quadratic integral. Each polynomial is fixed when taking the height limit. Thus one obtains
$$
 C_\theta(r)=1+\frac{1-e^{-2r}}{e^{2\theta r}-1},\qquad
 C_\theta(0)=1+\theta^{-1}.
$$
For $\theta=1/2$ this equals $1+e^{-r}+e^{-2r}$, including by continuity at zero. After taking the height limit, send $\theta\uparrow4/7$ to get $C(r)$. This order of limits does not assert a moment asymptotic at the forbidden endpoint length.

Each zero meeting the dyadic inclusive threshold $1/2+x/L$, $x>r$, contributes at least $(x-r)/L$. Division by $N(2H)-N(H)\sim H\log H/(2\pi)$ gives the fraction $\log C(r)/(2(x-r))$. For a cumulative height $T$, write the top $J$ dyadic blocks as $(H,2H]$, where $H=2^{-j-1}T$, $0\le j<J$. In each block use $x=X\log H/\log T$ to preserve the same real-part threshold. For every fixed $J$ those $x$ converge to $X$, and all eventually exceed fixed $r<X$. The remaining low heights account for at most $N(2^{-J}T)/N(T)\to2^{-J}$. Send $J$ to infinity, then take the infimum over fixed anchors. The second bound in the displayed theorem follows. For the first bound, the functional equation pairs off-line zeros at the same positive ordinate with equal multiplicities. The PRZZ lower critical-line proportion $0.417293962$ gives one strict side at most half of the complement. [Pratt, Robles, Zaharescu and Zeindler, §8](https://eprints.lancs.ac.uk/id/eprint/139205/1/PRZZ_RMS_Post_Referee_swap_ab.pdf)

### Uniformity with an additive error

Let $E(X)$ denote the minimum in the theorem and
$p_T(X)=N_+(1/2+X/\log T,T)/N(T)$ for large $T$. Then
$$
 \sup_{X>0}\bigl(p_T(X)-E(X)\bigr)_+\longrightarrow 0.
$$
Indeed, put $g(r)=\tfrac12\log C(r)>0$. On each compact interval of positive $X$ the infimum defining the moment bound is attained away from $r=X$, since $g$ has positive minimum on the corresponding bounded range and $r=0$ gives a bounded trial value. Equivalently one can write $r=tX$ and minimize on a common compact subinterval of $0\le t<1$. The minimum therefore depends continuously on $X$. It decreases as $X$ increases. Near zero it is at least $\min_{0\le r\le X} g(r)/X$, so $E$ equals the PRZZ constant there. At infinity $E(X)\le g(0)/X\to0$.

For any $\varepsilon>0$ take a small $x_0>0$ on the constant part and a fixed $U>x_0$ with $E(U)<\varepsilon$. Below $x_0$ use the PRZZ bound, which holds uniformly for all strict-side thresholds. Above $U$ use $p_T(X)\le p_T(U)$. Subdivide $[x_0,U]$ by a finite mesh such that $E$ varies by at most $\varepsilon$ between mesh points. On each interval the decreasing $p_T$ is bounded by its left-end value, to which the fixed-window result applies. Taking the height limit and then $\varepsilon\downarrow0$ proves the assertion even for thresholds depending on height. In particular $X(T)\to\infty$ implies $p_T(X(T))\to0$. An additive $o(1)$ term can dominate $E(X(T))$ in that regime.

### Moving the anchor to the left

For $u>0$ one has $C(-u)=e^{2u}C(u)$. If $u<X$, the raw negative-anchor quotient satisfies the exact identity
$$
 \frac{\log C(-u)}{2(X+u)}
 =\frac{X-u}{X+u}\,\frac{\log C(u)}{2(X-u)}
  +\frac{2u}{X+u}\,\frac12 .
$$
If $u\ge X$, its value is already at least $1/2$. Consequently a negative anchor cannot improve the stated minimum, which already contains the strict-side constant below $1/2$. Reflection gives the same conclusion at the level of weighted sums. For the scaled real parts $y_\rho=L(\beta-1/2)$ in any ordinate interval, symmetry and $t_+-(-t)_+=t$ give
$$
 \sum_\rho (y_\rho+u)_+ = u\,\#\{\rho\}+\sum_\rho (y_\rho-u)_+ .
$$
At $X=1/2$, every nonnegative anchor costs at least $\log C(1/2)>0.5988$, since $C$ is decreasing for nonnegative $r$ and $2(X-r)\le1$. Monotonicity follows directly by writing $C(r)-1$ as the ratio of $\int_0^1 e^{-2rt}dt$ to $\int_0^{4/7}e^{2rt}dt$. The PRZZ fraction therefore supplies the quoted bound at the site's moving endpoint.

## Removing near pairs from the actual middle second moment

Fix the original taper and a proven inverse prefix $U\ge S^{1/2+\delta}$ for some fixed $\delta>0$. For example, the worked taper $\nu=0.001$ permits $U=\lfloor S^{0.53}\rfloor$ and any $\delta<0.03$ at large $S$. Let $I=\{n:U<n\le S-H\}$ denote the remaining middle interval of the actual inverse, with the already controlled terminal block of length $H$ removed. All estimates below concern
$$
 g(t)=\zeta(1/2+it)M(1/2+it)\sum_{n\in I}q_n n^{-1/2-it},
 \quad W(t)=\mathbf1_{[2S/3,3S]}(t)|\zeta(1/2+it)M(1/2+it)|^2,\quad L=\log S .
$$
The detector's mollified fourth moment gives $\int W^2\ll S$ and Cauchy–Schwarz gives $\int W\ll S$. Write $\widehat W(\xi)=\int W(t)e^{it\xi}\,dt$. On expanding the finite polynomial one obtains exactly
$$
 \int_{2S/3}^{3S}|g(t)|^2dt
 =\sum_{n,m\in I}\frac{q_n\overline{q_m}}{\sqrt{nm}}\,\widehat W(\log(m/n)).
$$
The diagonal contributes $O(S)$ by $\sum_{n\le S}|q_n|^2/n\ll1$.

Partition the possible smaller index $n$ into shells $X<n\le2X$, $X=2^j U$, including the final truncated shell. Choose nonnegative integer bandwidths $B_X$ and write
$$
 \mathcal B=\sum_X\sqrt{XB_X/S}.
$$
If $\mathcal B\le A L$ for a fixed $A$, all off-diagonal terms with $1\le |m-n|\le B_X$ in the shell of the smaller index have **total absolute contribution**
$$
 \ll_{f,\delta,A} \frac{S}{L}\,\mathcal B .
 \tag{ND}
$$
The constant is uniform in the choice of bandwidths for all sufficiently large $S$. In particular, $\mathcal B=o(L)$ gives $o(S)$ for the selected nonzero shifts. The finite expansion in [MiddleShiftMoment.lean](../Analysis/MiddleShiftMoment.lean) preserves the sign of every pair.

### The shifted coefficient sieve

Use the positive Fourier majorants from [the dyadic detector coefficient proof](../INGHAM_DYADIC_ONE_LOG_20261125.md#3-coefficient-energy-including-the-sharp-inverse-cutoff). Each kernel $v=b_{t_1}*\cdots*b_{t_k}$ is nonnegative and multiplicative, $b_t(1)=1$, $b_t(p^e)=|1-p^{it/L}|\le2$ for $e\ge1$, and $k$ is bounded in terms of the fixed taper. There is a fixed divisor function $d_K$ such that
$$
 v(db)\le d_K(d)v(b).
$$
Indeed, at a prime $p$, split each weak composition of $e+r$ into a composition of $e$ and one of $r$, for example by taking the first $r$ units in order. The map into pairs of compositions is injective since their componentwise sum recovers the original composition. Relative to the composition for $r$, a component receiving $a$ extra units increases its weight by at most the factor $a+1$: a component previously positive has the same weight and a component previously zero acquires a weight at most $2$ if $a>0$. Summing the product of these factors over all compositions of $e$ gives $d_{2k}(p^e)$. Multiplicativity proves the claim. It applies also when some phase factors vanish. The isolated unit coefficient of the inverse has no contribution on the shells used below.

Let $V$ be the fixed finite positive Schwartz mixture of these kernels that dominates the middle coefficients. Then $|q_{db}|\le d_K(d)V(b)$. For $S^{c}\le Y\le S$, fixed $c>0$, and $1\le a\le Y$, the two-polynomial sieve gives
$$
 \sum_{Y<b\le2Y} V(b)^2 V(b+a)^2
 \ll_{c,f} \frac{Y}{L^2}\,D(a),
 \qquad D(a)=\prod_{p\mid a}(1+C_f/p).
 \tag{HS}
$$
To see this for four fixed kernels, combine the two at $b$ into one multiplicative function $v_1v_2$ and do the same at $b+a$. These are bounded by a fixed divisor function: $d_K^2\le d_{K^2}$ by the prime-exponent matrix argument. They satisfy Henriot's size condition (2.10) uniformly in the Fourier parameters, since (2.10) applies to coprime products. Apply **Corollary 2** of Henriot to the irreducible forms $b,b+a$ with $x=y=Y$, $g=2$ and discriminant $a^2$. Its uniformity condition $x\ge c_0\|Q\|^{\delta'}$ holds for $a\le Y$ and a fixed small $\delta'>0$. For the multiplicative product the auxiliary majorant $\widetilde G$ equals the original function. The sieve product starts at $p>2$; hence odd shifts are included even though $b(b+a)$ then always has a factor of two. For $p>2$ not dividing $a$ the root count is two. For $p\mid a$ it is one. Relative to $\prod_{2<p\le Y}(1-2/p)\asymp (\log Y)^{-2}$, the latter primes cost at most $\prod_{p\mid a}(1+C/p)$. The extra discriminant factors are $1+O_f(1/p)$: both linear forms have degree one, the finitely many admissible nonzero valuation vectors contain a component divisible by $p$, and the normalized local root count is at most $1/p$. At primes away from $a$ the other Euler factors are bounded by a polynomial in the Fourier parameters. Indeed, at primes each constituent kernel is $O_k(\min(1,\tau\log p/L))$, $\tau=1+\max|t_i|$. Splitting the prime reciprocal sum at $\exp(L/\tau)$ gives $O_{c,f}(1+\log(2+\tau))$ in its exponent, by Chebyshev and Mertens. Integrating the four Schwartz factors proves (HS). The 2014 erratum explicitly preserves the upper bounds in Corollaries 1 and 2. Only the upper bound is used. Finally,
$$
 \sum_{a\le Y}D(a)
 \le Y\sum_{d\ge1} \frac{\mu^2(d)C_f^{\omega(d)}}{d^2}\ll_f Y
 \qquad (Y\ge1)
$$
by expanding the squarefree divisor product. [Henriot, Corollary 2, p. 7](https://arxiv.org/pdf/1102.1643#page=7) · [Henriot's published erratum](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/nairtenenbaum-uniform-with-respect-to-the-discriminant-erratum/B0BD208D979495FE06B8192209E710EA)

### Sampling the weight at reduced fractions

For frequencies $\xi_j$ separated by $\Delta>0$,
$$
 \sum_j|\widehat W(\xi_j)|^2\ll (S+\Delta^{-1})\int W^2 .
 \tag{LS}
$$
For completeness, use disjoint intervals about the $\xi_j$ of length $\ell=\min(1/S,\Delta/2)$. The one-dimensional fundamental theorem and Cauchy–Schwarz give a uniform point bound on each interval by $2\ell^{-1}\int |\widehat W|^2+2\ell\int |(\widehat W)'|^2$. Sum and apply Plancherel. The derivative costs at most $3S$ in $L^2$, since $W$ is supported in $[2S/3,3S]$. The sharp endpoints of the physical interval cause no differentiability problem for its Fourier transform.

For the upper triangle write $h=m-n>0$, $d=(n,h)$, $n=db$, $h=da$, so that $(a,b)=1$. Set $B=B_X$. Empty shells or $B=0$ may be discarded. The budget gives $B\le A^2 S L^2/X$. Since $X\ge U\ge S^{1/2+\delta}$, eventually $B\le X/2$ and $b\asymp X/d\ge X/B\gg S^{2\delta}/L^2\ge S^\delta$. Thus $X/d$ is large enough for uniform application of (HS) and $1\le a\le B/d\le X/d$. At a fixed $d$ the distinct reduced fractions $a/b$ are separated by $\gg d^2/X^2$. Taking $\log(1+a/b)$ preserves this separation up to an absolute factor since $a/b\le1$. Applying (LS) to the corresponding frequencies, and (HS) to the two squared coefficients, gives
$$
 \begin{aligned}
 \sum_{a,b}|\widehat W(\log(1+a/b))|^2
   &\ll S(S+X^2/d^2),\\
 \sum_{a,b}|q_{db}\,q_{d(b+a)}|^2
   &\ll d_K(d)^4\frac{XB}{d^2L^2}.
 \end{aligned}
$$
For the first sum retain the reduced fractions. For the coefficient estimate one may drop coprimality, sum over $a$, and use the mean bound for $D(a)$. By Cauchy–Schwarz, $1/\sqrt{nm}\ll1/X$, and the divisor sums $\sum_d d_K(d)^2/d^2\ll_K1$, $\sum_{d\le S} d_K(d)^2/d\ll_K L^{K^2}$, the absolute contribution of the shell is
$$
 \ll \frac{\sqrt{SXB}}{L}
     + S\sqrt{B/X}\,L^{K^2-1}.
$$
Now $\sum_X\sqrt{B_X/X}\le (\sqrt S/U)\mathcal B\le S^{-\delta}\mathcal B$. Summing proves (ND), since $S^{-\delta}L^{K^2}$ is bounded. The lower triangle has the same absolute contribution.

### The remaining one-sided estimate

In particular choose
$$
 B_X=\left\lfloor A\left(\frac{S}{X}+\frac{XL^2}{S}\right)\right\rfloor .
$$
The budget is $O_A(L)$ since $\sqrt{XB_X/S}\ll_A1+XL/S$, there are $O(L)$ shells, and $\sum X\ll S$. Adjusting the fixed $A$ absorbs the factor of two between $X$ and $n$. This controls polynomially many shifts on interior shells: at $n\asymp S^{0.53}$ it reaches a constant times $S^{0.47}$, and at $n\asymp S^{2/3}$ it reaches a constant times $S^{1/3}$. It also covers frequencies $|\log(m/n)|\le cL^2/S$ and shifts $|m-n|\le cL$ on all the middle shells after choosing $A$ for the fixed $c$. On one selected shell one may instead assign $B_X\asymp SL^2/X$ while retaining $B_Y\asymp S/Y$ elsewhere.

Consequently the strong mixed middle moment is $O(S)$ **if and only if**
$$
 2\,\Re\sum_{\substack{n<m,\ n,m\in I\\m-n>B_{X(n)}}}
 \frac{q_n\overline{q_m}}{\sqrt{nm}}\widehat W(\log(m/n))\ \le C S
$$
with a uniform $C$. The full-inverse equivalence then follows from the previously controlled prefix and terminal block. This is an RH-free paper reduction of the second moment, with an explicitly bounded absolute near contribution. The upper bound for the displayed signed remote sum remains an analytic obligation. The source of the mollified fourth moment is Baluyot, transferred to the repository's flat taper in the original dyadic argument. [Original dyadic estimate](../INGHAM_DYADIC_ONE_LOG_20261125.md) · [Prefix and terminal-block reduction](DyadicInverseDetectorEndpoint.md)

### Fixed nonzero rational frequencies

The same reduction can remove a finite set of neighborhoods about nonzero Mellin frequencies selected in advance. Fix coprime positive integers $P>Q$ and a rational center $P/Q$. On each middle shell in the upper triangle select the pairs satisfying $|Qm-Pn|\le B_X$, with $\mathcal B\le AL$ as above. The selected contribution with $Qm\ne Pn$ obeys (ND) with a constant also depending on $P,Q$. The exact ray $Qm=Pn$ has absolute contribution $O_{P,Q,f}(S/L)$.

For the nonzero offsets write $n=db,m=dc$, $d=(n,m)$. Then $(b,c)=1$ and $k=Qc-Pb$ is a nonzero integer with $|k|\le B_X/d$, so again $d\le B_X$. Since $B_X/X\to0$ uniformly, $c/b$ lies in a fixed compact positive interval about $P/Q$. For distinct reduced fractions the corresponding $\log(c/b)$ have spacing $\gg_{P,Q}d^2/X^2$. The sampling calculation (LS) is unchanged.

For a fixed signed $k$, let $b_0\in\{0,\ldots,Q-1\}$ satisfy $P b_0\equiv-k\pmod Q$ and put $c_0=(Pb_0+k)/Q$. Parameterize $b=Qr+b_0$, $c=Pr+c_0$. Divide the two forms by their respective positive contents, which are bounded by $Q$ and $P$. The majorant bound $v(dm)\le d_K(d)v(m)$ absorbs these bounded contents. The resulting linear forms are primitive and irreducible, and their nonzero determinant is $k$ divided by the product of their contents. Outside primes dividing $PQk$, the sieve polynomial therefore has two distinct residue roots. Primes dividing $PQ$ cost a constant depending on $P,Q$. The remaining discriminant factors are bounded by $D(|k|)$ as above. On this block the forms are positive, $r\asymp_{Q}Y=X/d$, and $1\le |k|\le B_X/d\le Y$. Their product has coefficient height $O_{P,Q}(1+|k|)$, so Henriot's uniformity range holds with a fixed small discriminant exponent; a bounded number of dyadic intervals in $r$ cover the range. The resulting shifted coefficient bound is $\ll_{P,Q,f,\delta}Y D(|k|)/L^2$. Sum over the positive and negative $k$ by the same mean estimate for $D$. The Cauchy–Schwarz and $d$ sums now give (ND) verbatim.

For the exact ray let $n=Qj,m=Pj$ and fix a prime $p\mid P$. For each positive Fourier majorant $v$, the prime-power bound in the dyadic proof gives, for fixed $e\ge1$ and $u\ge0$,
$$
 v(p^{e+u})\ll_{e,k}(1+u)^k\min(1,\tau\log p/L).
$$
In the reciprocal square energy of $v(p^ej)$ the local factor at $p$ is $\sum_{u\ge0}v(p^{e+u})^2/p^u\ll_{p,e,k}(1+\tau)^2/L^2$. All other Euler factors together are polynomial in $2+\tau$. The factor $P/p^e$ costs at most $d_K(P/p^e)$, with $e$ the exponent of $p$ in $P$. Integrating the phase bounds by Minkowski proves $\sum_{j\le S/P}|q_{Pj}|^2/j\ll_{P,f} L^{-2}$. The unshifted bound and the same content inequality give $\sum_{j\le S/P}|q_{Qj}|^2/j\ll_{Q,f}1$. Cauchy–Schwarz and $|\widehat W(\log(P/Q))|\ll S$ yield the claimed $O(S/L)$ on the ray.

One may add any fixed finite set of these rational bands to the unit band by a union bound. The one-sided criterion then concerns signed pairs outside their union. Its constants depend on the selected rationals and on their bandwidth budgets. This result concerns additive neighborhoods $|Qm-Pn|\le B_X$ about fixed ratios; proving the estimate on their complement remains open.

## What the Lean files verify

[JointDensityEnvelope.lean](../Analysis/JointDensityEnvelope.lean) proves the two exact intercept tests and transfers the external density hypotheses to the actual count. [CurvedSelbergGain.lean](../Analysis/CurvedSelbergGain.lean) proves the exact comparison, the moving-slope bound and its all-height count version. [InclusiveCriticalLineDensity.lean](../Analysis/InclusiveCriticalLineDensity.lean) proves the two finite reflection formulas and transfers a stated lower critical-line proportion. [MiddleShiftMoment.lean](../Analysis/MiddleShiftMoment.lean) proves the finite weighted second-moment expansion and the equivalence with a signed upper bound on the complementary pairs once the selected pairs are bounded.

The fixed-displacement moment calculation, the arbitrary logarithmic savings on fixed right strips, and the estimates for selected coefficient pairs are proved on paper above. The signed upper bound on the remaining pairs, the slope-two bound with one logarithm on the entire closed half-strip, and the moving endpoint estimate $o(T/e)$ remain open in this argument.
