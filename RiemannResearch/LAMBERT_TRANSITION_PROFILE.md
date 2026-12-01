# Lambert transition weights and the endpoint grid

Write `δ = 2σ − 1`, let `Z = ζ(1+δ)`, and use the positive real representative of Baluyot's weight. The finite-scale estimates in [ConreyBaluyotLambertNormalization.lean](Analysis/ConreyBaluyotLambertNormalization.lean) and [ConreyBaluyotTransitionProfile.lean](Analysis/ConreyBaluyotTransitionProfile.lean) concern the actual coefficients. The [endpoint grid](Analysis/ConreyBaluyotEndpointGridBudget.lean) concerns an integral of the zeta-mollified product.

## The coefficient estimates

For $0<\delta\le 1/2$ and $x\ge1$, Lean gives
$$
|w(x)-(1-x^{-\delta})|\le 6\delta x^{-\delta}.
$$
Let $y>1$ and $w(y)\ge 1/4$. For $1\le n\le y$, put $s=(n/y)^\delta$, $b=y^{-\delta}$, write $a_n=\mu(n)w(y/n)/w(y)$, and put $c_n=\mu(n)(1-s)/(1-b)$. Extend $c_n$ by zero for $n>y$. The head estimate is $|a_n-c_n|\le48\delta s$. The tail estimate is $|a_n|\le16\delta e^{-n/(2y)}$ for $n\ge y$. The squared Dirichlet masses obey
$$
\sum_{1\le n\le y}\frac{|a_n-c_n|^2}{n^{1+\delta}}\le2304\delta y^{-\delta},
\qquad
\sum_{n\in F}\frac{|a_n|^2}{n^{1+\delta}}\le256\delta^2y^{-\delta}
$$
for every finite set $F$ of integers above $y$. These estimates are uniform in the upper cutoff of the actual mollifier.

## A scalar correction from the Lambert integral

Define
$$
g_\delta(t)=t^{-\delta}\left(\frac1t-\frac1{e^t-1}\right),\qquad
A_\delta=Z^{-1}\int_0^\infty g_\delta(t)\,dt,\qquad
v(x)=1-A_\delta x^{-\delta}.
$$
The expression in parentheses is positive, has limit $1/2$ at zero, and has derivative $-1/t^2+1/(4\sinh^2(t/2))\le0$. Thus $g_\delta$ decreases and is bounded by $t^{-\delta}/2$ near zero and by $t^{-1-\delta}$ at infinity. The Lambert identity gives
$$
1-w(x)=\frac{x^{-\delta}}Z\frac1x\sum_{m\ge1}g_\delta(m/x).
$$
The difference of the integral and its right-endpoint sum lies between zero and the integral over the first mesh cell. Since $Z\ge1/\delta$, for every $x>0$,
$$
0\le r(x):=w(x)-v(x)
\le \frac{1}{2(1-\delta)Zx}\le\frac{\delta}{x}.
$$
At $x=1$, summing the geometric majorant in the Lambert series gives $w(1)\le\delta e/(e-1)^2<\delta$. Hence $|1-A_\delta|=|w(1)-r(1)|\le\delta$. This yields the constant $2$ in the uniform weight estimate for $x\ge1$. The first Lambert row also gives $w(1)\ge\delta/[(1+\delta)(e-1)]$, so the uniform error at the cutoff has first order in $\delta$.

Assume $y\ge6$ and $w(y)\ge1/3$. Then $v(y)\ge1/4$. For $1\le n\le y$, positivity and monotonicity of each Lambert factor in the scale give $0\le q_n:=w(y/n)/w(y)\le1$. The exact identity
$$
q_n-\frac{v(y/n)}{v(y)}
=\frac{r(y/n)-q_n r(y)}{v(y)}
$$
bounds the absolute difference by $4\delta n/y$. In particular, replacing $a_n$ by $c_n^*=\mu(n)v(y/n)/v(y)$ on the head gives
$$
\sum_{1\le n\le y}\frac{|a_n-c_n^*|}{n^{1+\delta}}
\le\frac{4\delta}{y}\sum_{n\le y}n^{-\delta}
\le8\delta y^{-\delta}.
$$
The absolute mixed sum with coefficients $2\overline{a_n}$ is at most $16\delta y^{-\delta}$, since $|a_n|\le1$. For comparison with the original compact profile the full extra term is
$$
c_n^*-c_n=\mu(n)\frac{(1-A_\delta)(s-b)}{(1-A_\delta b)(1-b)} .
$$
This separates a deterministic coefficient correction that otherwise enters the absolute mixed sum. Lean verifies the one-sided mesh estimate, the amplitude bias, the constant $2$, the normalized linear taper and its weighted head sum. [Corrected-profile declarations](Analysis/ConreyBaluyotCorrectedLambertProfile.lean)

## Cancellation at a common arithmetic frequency

For $t\ge1$, write $D_{-\delta}(v)=\sum_{m\mid v}m^{-\delta}$ and
$$
R_t(a)=\sum_{h\mid t} a_h h^{-\delta}D_{-\delta}(t/h).
$$
In the Gaussian ray at fixed denominator $k$, the pairs $m\mid t/h$, $n=t/(hm)$ all have frequency $mnh/k=t/k$. Thus one ray kernel multiplies $R_t(a)$ at every center. Distinct $h$ at this fixed $k$ have distinct fractions $h/k$ after reduction. Their Möbius signs can cancel before integration.

Set $c=A_\delta y^{-\delta}$. On every complete row $1\le t\le y$, [the divisor cancellation theorem](Analysis/ConreyBaluyotRayDivisorCancellation.lean) gives
$$
 R_t(c^*)=\frac{1-ct^{-\delta}}{1-c},\qquad
 \left|R_t(a)-\frac{1-ct^{-\delta}}{1-c}\right|
 \le\frac{4\delta}{y}\sum_{h\mid t} h^{1-\delta}D_{-\delta}(t/h).
$$
For the identity, $D_{-\delta}$ is the Dirichlet convolution of the constant-one function with $m\mapsto m^{-\delta}$. The two weighted Möbius convolutions give $1$ and $t^{-\delta}$ respectively. A single complete row for the corrected profile therefore retains the common ray with its explicit coefficient. At any $t>y$, Lean also gives the full closed form minus the explicit signed sum over omitted divisors $h\mid t$, $h>y$. This boundary sum and the separate actual polynomial cutoff survive the regrouping.

## The physical diagonal and the remaining center average

Let $S=U/2$, $y=S^{4/7}$, and let $W(t)$ be the Gaussian window from the chosen width and padding. Write $J=\int_S^{2S}W(t)|\zeta(\sigma+it)|^2\,dt$. The [physical diagonal theorem](Analysis/ConreyBaluyotCenterDiagonal.lean) separates the actual center average into $J\sum_{n\le N}|a_n|^2 n^{-2\sigma}$ and the signed off-diagonal integral. The inverse-distance mean estimate $J\le B S/\delta$ is uniform for all sufficiently large $S$. On the head, $|a_n|\le1$ gives $|a_n|^2-|c_n^*|^2\le2|a_n-c_n^*|$. The existing squared tail bound adds at most $256\delta^2y^{-\delta}$. Consequently
$$
 J\sum_{n\le N} (|a_n|^2-|c_n^*|^2)n^{-2\sigma}
 \le 144 B S y^{-\delta}.
$$
The theorem uses the same Gaussian width, padding and finite cutoff as the original core. This replacement cost fits the endpoint's $S y^{-\delta}$ allowance.

The signed budget still requires an upper bound of $S+B' S y^{-\delta}+K S(\log U)^{-12}$. In physical coordinates the corrected diagonal plus the actual signed off-diagonal remains to be estimated. In the ray representation the incomplete divisor rows and their weighted sum with the pole and source terms remain. In particular, the center factor in the log-ray integrand at fixed ray angle is common to the twists. Assigning orthogonality to distinct $h/k$ solely from the center integral would omit the arithmetic frequency $mnh/k$. Baluyot's dissertation, §3.6, equation (3.6.2), gives errors with $T^{-1/2}y^{7/8}$ and $T^{-1}y^{7/4}$ times a positive parameter loss. Both displayed powers have order one at $y=T^{4/7}$. [Baluyot, *On the Zeros of Riemann's Zeta-function* (2017)](https://urresearch.rochester.edu/fileDownloadForInstitutionalItem.action?itemFileId=183460&itemId=33320)
