# Lower Banach density and aggregate prime-jump savings

The [weighted half-frequency criterion](Analysis/RunWeightedHalf.lean) can be
stated using only interval counts. The length restriction below is quantitative
for a fixed translation budget. An independent estimate of the prime counts
on unbounded slope bands remains open.

## 1. The exact value as the budget vanishes

For $g\colon\mathbb N\to[0,1]$ write

$$
 A_n=\inf_{a\ge0}\sum_{i=0}^{n-1}g(a+i),\quad
 m_n=A_n/n,\quad D(g)=\sup_{n\ge1}m_n.
$$

The definition of $A_n$ allows arbitrary starts, including zero. For an
indicator $A_n$ is attained since the possible counts are integers between
zero and $n$. Splitting every interval at offset $m$ gives
$A_{m+n}\ge A_m+A_n$.

For a finite probability window of length $L$, start $a$ and weights $w_i$,
take $w_L=0$. Write $Wg=\sum_{i<L}w_i g(a+i)$,
$\ell(W)=\sum_{i<L}(w_i-w_{i+1})_+$, and
$B_\varepsilon(g)=\inf_{\ell(W)\le\varepsilon}Wg$. The shift identity is

$$
 W(g(\cdot+1))-Wg
 =\sum_{i<L}(w_i-w_{i+1})g(a+i+1)-w_0g(a).
$$

Iteration bounds the change at shift $i$ by $i\ell(W)$. Average over
$i=0,\ldots,n-1$. The resulting left side is an average of block means,
each at least $m_n$. Thus for $n,q\ge1$ and $1/q\le\varepsilon$,

$$
 m_n-\frac{n-1}{2}\varepsilon
 \ \le\ B_\varepsilon(g)\ \le\ m_q\ \le\ D(g).
$$

The middle inequality uses uniform $q$-blocks, whose loss is exactly $1/q$.
First fix $n$ and let $\varepsilon$ decrease to zero, then take the
supremum over $n$. Setting $\varepsilon=1/q$ in the comparison gives

$$
 \boxed{\lim_{\varepsilon\downarrow0}B_\varepsilon(g)
       =\lim_{q\to\infty}m_q=D(g).}
$$

There is no uniform rate for all indicators. For every $q$ the indicator of
$[q,\infty)$ has $B_{1/q}=m_q=0$ and $D=1$. If $g\le f$ from site $R$
onward, shift each $n$-block by $R$ and use the same translation estimate
to get $m_n(g)\le m_n(f)+R/n$ and $D(g)\le D(f)$.

Lean proofs are in [RunBanachDensity](Analysis/RunBanachDensity.lean).

## 2. Exact decomposition and two-interval optimization

Peel off the minimum weight from an interval, split the remainder at a
zero and repeat on strictly shorter intervals. A layer of height $h$
over $I$ contributes $h|I|$ mass and exactly $h$ to the positive drops.
Interior differences are unchanged when subtracting the layer. Its last
drop decreases by $h$, and splitting at a zero adds no drop. This proves
the simultaneous identities

$$
 \lambda_I=h_I|I|,\qquad
 \sum_I\lambda_I=1,\quad
 Wg=\sum_I\lambda_I\overline g_I,\quad
 \ell(W)=\sum_I\frac{\lambda_I}{|I|}.
$$

The sum runs over layers with multiplicity. The same list works for every
test. In particular the total mass with $|I|<H$ is at most $H\ell(W)$.

For a given $g$ center the two coordinates at their means. Set
$x_I=1/|I|-\ell(W)$ and $y_I=\overline g_I-Wg$. If one point satisfies
$x_I,y_I\le0$, use it alone. Otherwise there must be points with $x<0$
and with $x>0$ among the positive masses. Choose $I$ minimizing
$c=y_I/(-x_I)$ on $x_I<0$. The quantity $y+cx$ is nonnegative on
$x\le0$. Its mean is zero, so some $J$ with $x_J>0$ has $y_J+cx_J\le0$.
Mass $x_J/(x_J-x_I)$ on $I$ and the rest on $J$ now gives zero centered
cost and nonpositive centered reading.

Conversely, pad two uniform intervals by zeros and mix. The reading is
linear and the positive-drop loss is subadditive, even with overlap.
Taking infima over starts proves the exact formula

$$
 B_\varepsilon(g)=
 \inf_{\substack{n,m\ge1,\ 0\le t\le1\\ t/n+(1-t)/m\le\varepsilon}}
 \{t m_n+(1-t)m_m\}.
$$

When $1/n>\varepsilon\ge1/m$, check just $t=0$ and
$t=(\varepsilon-1/m)/(1/n-1/m)$. When both lengths are feasible, use
the smaller mean. This is an infimum over length pairs, with no
assumption of global attainment.

For $H\varepsilon\ge1$ let $B_\varepsilon^{<2H}$ restrict both lengths to
$[1,2H)$. Then

$$
 0\le B_\varepsilon^{<2H}-B_\varepsilon\le\frac1{H\varepsilon}.
$$

Indeed a block of length at least $H$ can be partitioned into lengths in
$[H,2H)$, so one such length has minimum mean no larger. If either length
needs replacement, put it second. Replace lengths at least $2H$ by these
shorter choices. The second cost is at most $1/H$ and the first cost times
its original mass $t$ is at most $\varepsilon$. Reduce $t$ to
$(1-1/(H\varepsilon))t$. This frees enough budget for the second component
and costs at most $1/(H\varepsilon)$ in reading. Lengths below
$2\lceil1/(\varepsilon\delta)\rceil$ therefore suffice for absolute error
$\delta\in(0,1]$. The search over starts remains unrestricted.

See [RunWindowLayers](Analysis/RunWindowLayers.lean),
[RunWindowPairs](Analysis/RunWindowPairs.lean) and
[RunBudgetTruncation](Analysis/RunBudgetTruncation.lean).

## 3. Optimal transfer for indicators

The two-interval formula improves the shift estimate. With $p=m_n$,

$$
 \boxed{p\le Wg+n p(1-p)\ell(W)\le Wg+\tfrac n4\ell(W).}
$$

In a block of length $qn+r$ each full $n$-block contributes at least
$np$. The remaining $r<n$ terms contribute at least
$\max(0,np-(n-r))$ by extending to a full block. The shortage on the
remainder is at most

$$
 \min\{rp,(n-r)(1-p)\}\le np(1-p).
$$

Apply this to the two intervals selected above and average using their
reciprocal-length costs. For an indicator $np$ is an integer. When
$np<n$, let $g$ vanish on the first $n-np$ sites and be one afterwards.
The window uniform on those zeros gives equality. If $p=1$, the indicator
is constant one. Maximizing over the allowed integer counts yields the
sharp uniform coefficient $\lfloor n^2/4\rfloor/n$ for indicators.
For general bounded tests the displayed $n/4$ bound still holds.

See [RunWindowTransfer](Analysis/RunWindowTransfer.lean) for the quadratic
bound, its real and integer corollaries, and the equality construction.
The maximizing integer counts follow from
$k(n-k)=n^2/4-(k-n/2)^2$.

## 4. Optimizing the slope band

Use the [prime-run schedule](PrimeRuns.md). For $j\ge4$, $k,r\ge0$ put
$v=2^{j-4}(2k+3)-1$ and $n=2^v(2r+1)$. With $Y_n$ the normalized reading
and $H_n$ its center, set

$$
 g_{j,k,b}(r)=\mathbf 1\{Y_{n+1}-Y_n>e^{H_n b}\},\quad
 D_{j,k}(b)=D(g_{j,k,b}).
$$

Write $I_M=[M,M^2]\cap\mathbb N$. For fixed $F\subseteq I_M$ and choices
$k_j$, the exact condition for a weighted saving $G$ at every positive
loss budget is

$$
 G\le\sum_{j\in F}\left(\tfrac12-D_{j,k_j}(d_j)\right).
$$

Indeed, apply the budget limit to the finite sum for necessity. Conversely
each interval minimum is attained and is at most the density after division
by the length. Thus **every** common positive length works, choosing starts
separately. Take the length large enough for the specified budget.
Individual signed terms can be negative here.

Optimizing the subset keeps exactly the favorable terms, with ties optional.
Define

$$
 S_M(d)=\sum_{j\in I_M}\sup_{k\ge0}
          \left(\tfrac12-D_{j,k}(d_j)\right)_+ .
$$

All $G<S_M(d)$ are feasible and none above it are. At equality, feasibility
is equivalent to attaining each row supremum. A common progression cutoff
$k\le K$ gives values increasing to $S_M(d)$ as $K\to\infty$ for fixed $M$.
The density uses a fixed progression as the length grows.

For $0\le u<1/2$, assume $d_j\to u$ and eventually
$d_j\ge\max(0,u-101.2174/j)$. Write $\Delta$ for the supremal horizontal
displacement of nontrivial zeros. Then

$$
 \Delta\le u
 \iff \forall s<\frac{3(1/2-u)}{3/2-u},\
 S_M(d)\ge(2M)^s\ \text{for arbitrarily large }M.
$$

The closed inequality works because for any such $s$ one can first use
a strictly larger exponent below the same critical value and take $M\ge1$.
The slack pays for progression approximation. For $u=0$ and $d_j=0$ the
criterion is precisely RH, with all $s<1$.
See [RunIntervalSaving](Analysis/RunIntervalSaving.lean).

## 5. A single prime sum per observation

At $k=0$ put $H=H_n$, $W=H/j$ and write

$$
 P_n=\sum_{p\le e^{2H}}\frac{\log p}{\sqrt{\pi W}}e^{-(\log p-H)^2/W},
 \qquad E_n=e^{H+W/4},\qquad Z_n=e^{H/2+W/16}.
$$

The reading is $Y_n=(E_n-P_n)/Z_n$. For $-1/2<c<1/2$ define

$$
 f_{j,c}(r)=\mathbf 1\{P_n>E_n+cZ_n\},\qquad
 \mathcal P_M(c)=\sum_{j\in I_M}\left(\tfrac12-D(f_{j,c})\right)_+.
$$

The odd successor has slope four and $Y_{n+1}\to1/2$ unconditionally.
Eventually $Y_{n+1}<1-c$. A unit jump therefore implies $Y_n<-c$, so
$g_{j,0,0}\le f_{j,c}$ from some site onward. The initial discrepancy
costs at most $R/N$ on $N$-block minima if the comparison starts at $R$.
It follows for $M\ge4$ that

$$
 \frac{|I_M\cap[4,252]|}{2}\ \le\ \mathcal P_M(c)\ \le\ S_M(0).
$$

The first bound uses the [checked height](Analysis/RunEdgeHeight.lean)
$22.467$, which gives $Y_n\to1/2$ at every indicated slope. More generally,
every progression attains the full saving $1/2$ if

$$
 d_j\ge \max\left(0,\frac{2j+3/4-22.467^2}{4j}\right).
$$

That sufficient schedule tends to $1/2$, outside the strip theorem's
range. The finite contribution at the unit threshold disappears for
$M>252$.

For every fixed $c$ as above, [RunPrimeBandSaving](Analysis/RunPrimeBandSaving.lean)
proves

$$
 \boxed{\mathrm{RH}\iff \mathcal P_M(c)\ge2M\ \text{for arbitrarily large }M.}
$$

The reverse implication follows from $\mathcal P_M(c)\le S_M(0)$ and the power
criterion. Under RH each fixed slope has $Y_n\to1/2$, so every summand
equals $1/2$ and the forward implication follows. The special case $c=0$
asks only about the sign of the finite prime error. A positive $c<1/2$
allows larger prime sums without counting an excess.

**Open arithmetic step.** Prove the unbounded-band lower bound from prime
sums independently of RH. A fixed cutoff in lengths or a finite checked
range of slopes cannot supply this step.
