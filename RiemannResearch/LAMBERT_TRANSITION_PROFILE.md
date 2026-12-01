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

## A scalar correction from the Lambert integral (paper derivation)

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
At $x=1$, summing the geometric majorant in the Lambert series gives $w(1)\le\delta e/(e-1)^2<\delta$. Hence $|1-A_\delta|=|w(1)-r(1)|\le\delta$. This yields the paper constant $2$ in the uniform weight estimate for $x\ge1$. The first Lambert row also gives $w(1)\ge\delta/[(1+\delta)(e-1)]$, so the uniform error at the cutoff has first order in $\delta$.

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
This separates a deterministic coefficient correction that otherwise enters the absolute mixed sum. The integral representation, the constant $2$, and the corrected-profile estimates in this section are paper results.

## The signed bound that remains

At $S=U/2$, $y=S^{4/7}$, the required one-sided upper bound for the short padded Gaussian core is $S+B S y^{-\delta}+K S(\log U)^{-12}$ with one choice of width at each admissible strike. The coefficient sums above precede multiplication by zeta. Even the Dirichlet coefficients of that product involve convolution with the constant-one function. The Gaussian core further involves off-diagonal rational twists, the pole and the source correction. [PositiveMellinWeight](Analysis/ConreyBaluyotPositiveMellinWeight.lean) proves exact total variation within each primitive fiber for the actual coefficients. The common Möbius sign supplies no gain when collecting those coefficients alone. Cancellation in the integrated ray factors across distinct twists or centers still needs a quantitative estimate.
