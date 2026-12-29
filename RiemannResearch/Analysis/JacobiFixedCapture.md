# Fixed major-arc capture for the recovered Jacobi packet

This note proves the analytic input to [JacobiMinorEnergy](JacobiMinorEnergy.lean)
at [the December 28 reduction](https://github.com/Cnoack3/RiemannResearch/commit/cffd71944aa5e2640b60a4f6e0e57eb2554f8334).
The definitions are those of [JacobiMellinArcs](JacobiMellinArcs.lean).
[JacobiFixedCapture](JacobiFixedCapture.lean) proves the abstract
capture implication and the limiting energy. The arithmetic estimates
and limit for actual packets are now formalized in
[JacobiMajorLimit](JacobiMajorLimit.lean) and its dependencies.
[JacobiMinorRigidity](JacobiMinorRigidity.lean) specializes the result
to the exact ordinate packet and analyzes cancellation on the complement.
The explicit asymptotic rates and the numerical choice of a capture
window below are paper estimates. See also the separate
[growing-window argument](JacobiGrowingWindow.md).

## Statement

Let $Q=\lfloor X^{1/4}\rfloor$, $L=\log X$, $Y=2X+2$ and $e(z)=\exp(2\pi iz)$.
Suppose the rows $R_X$ satisfy `Recovered X (R X)` eventually.
Under Dirichlet GRH, for every fixed $H>0$, uniformly on $|t|\le H$,

$$
\frac{L^2}{X}\operatorname{arc}(X,R_X,\operatorname{mellinTest}(X,t),\mathfrak M)
\longrightarrow S_2 F(t),\qquad F(t)=\int_1^2 u^{it}\,du,\qquad
S_2=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right).
$$

Here and below the product runs over primes. For the actual rows
$R_X=\mathrm{read}(X,\eta_X,P_X)$, RH and the eventual positive-radius
`Near` condition in `actual_mass_of_saving` imply recovery by `uniform_ball`.
No restriction on the spacing of zeros enters the argument.

## The sign and the integration domain

Put $w_t(x)=\exp(it\log(x/X))$ and
$P_t^\pm(\alpha)=\sum_{X<p\le Y}w_t(p)e(\pm p\alpha)$.
Combining the two real channels **after** conjugation gives exactly

$$
A_X(t)=\int_{\mathfrak M}e(-2\alpha)P_t^-(\alpha)P_0^+(\alpha)\,d\alpha .
$$

Indeed $\overline{P_{\Re w}^+}+i\overline{P_{\Im w}^+}=P_w^-$
where the subscripts in this identity denote weights. Both waves use the padded interval.
The balls at distinct reduced fractions have center distance at least $1/(qq')$
on the circle, and the sum of radii is $Q(q+q')/(Xqq')<1/(qq')$
eventually. Each radius $B_q=Q/(qX)$ is below $1/2$. Normalized Haar
integration therefore sums ordinary integrals over $|\beta|\le B_q$,
$\alpha=a/q+\beta$, including a single wrapped arc at $0/1$.
Endpoints have measure zero.

## Integrated progression error

For each reduced $r\bmod q$ define, for $X\le y\le Y$,

$$
D_r(y)=\sum_{\substack{X<p\le y\\p\equiv r\bmod q}}1
-\frac{1}{\varphi(q)}\int_X^y\frac{dx}{\log x}.
$$

Uniformly for $1\le q\le Q$, $\sup |D_r|\ll\sqrt X L$.
Indeed [progression_error](../NumberTheory/GRHProgressions/Progression.lean)
gives the von Mangoldt discrepancy $O(\sqrt X L^2)$ at integer endpoints.
Taking floors costs at most one in the main term. The higher powers contribute
at most $O(\sqrt X L)$ by counting at most $L/\log p+O(1)$ powers per
$p\le\sqrt Y$. Subtract the endpoint at $X$ and use partial summation
with $1/\log x$, whose supremum plus total variation is $O(1/L)$.
Consequently $D_{r,t}(y)=\int_{(X,y]}w_t\,dD_r$ has supremum
$\ll_H\sqrt X L$, since $\int_X^Y|w_t'|\le H\log 3$ for large $X$.

For $\sigma=\pm1$ put $V_t^\sigma(\beta)=\int_X^Y w_t(x)e(\sigma\beta x)\,dx/\log x$.
All primes in the interval are coprime to $q$. For reduced $a$, the sum
of $e(\sigma ar/q)$ over units is $\mu(q)$ by Möbius inversion. Thus

$$
P_t^\sigma(a/q+\beta)=\frac{\mu(q)}{\varphi(q)}V_t^\sigma(\beta)
+E_t^\sigma(q,a,\beta),\qquad
E_t^\sigma=\sum_{r\bmod q}e(\sigma ar/q)U_r(\beta)
$$

where the nonunit entries are zero and, on units, integration by parts gives
the exact expression

$$
U_r(\beta)=e(\sigma\beta Y)D_{r,t}(Y)
-2\pi i\sigma\beta\int_X^Y D_{r,t}(x)e(\sigma\beta x)\,dx .
$$

With $B=B_q$, Plancherel for the discrepancy extended by zero gives

$$
\int_{-B}^B |U_r|^2\,d\beta
\le 4B|D_{r,t}(Y)|^2+8\pi^2 B^2\int_X^Y|D_{r,t}(x)|^2\,dx
\ll_H L^2(BX+B^2X^2).
$$

Extend the **error transform** to all numerators, retaining the reduced
condition on the original formula. Finite Parseval gives
$\sum_{a\bmod q}|E_t^\sigma|^2=q\sum_r|U_r|^2$. Hence

$$
\sum_{q\le Q}\sum_{a\bmod q}^{*}\int_{-B_q}^{B_q}|E_t^\sigma|^2\,d\beta
\ll_H L^2\sum_{q\le Q}(qQ+Q^2)\ll_H Q^3 L^2.
$$

Thus $C=2$ suffices for the unscaled waves, or $C=4$ after multiplying
each wave by $L$. Even bounding $U_r$ pointwise by
$O_H((1+BX)\sqrt X L)$ gives $O_H(Q^3L^3)$ after finite Parseval.

Write $M^\sigma_t$ for the displayed model on the disjoint arcs.
For the actual waves, circle Parseval gives $\|P^\sigma_t\|_2^2\le Y-X$.
Use the exact expansion $P^-_t P^+_0-M^-_t M^+_0=E^-_tP^+_0+P^-_tE^+_0-E^-_tE^+_0$.
Cauchy–Schwarz bounds the normalized difference of integrals by

$$
O_H\left(X^{-1/2}Q^{3/2}L^3+X^{-1}Q^3L^4\right)=o_H(1).
$$

## Signed main term

Put $g_X(u)=1_{[1,2+2/X]}(u)L/\log(Xu)$ on its support, zero elsewhere,
and $W^\pm_{X,t}(v)=\int g_X(u)u^{it}e(\pm vu)\,du$.
The change $v=X\beta$ and the signed sum over centers give the exact
normalized model

$$
\sum_{q\le Q} d_q J_{X,q}(t),\quad
d_q=\frac{\mu(q)^2 c_q(-2)}{\varphi(q)^2},\quad
J_{X,q}(t)=\int_{-Q/q}^{Q/q} e(-2v/X) W^-_{X,t}(v) W^+_{X,0}(v)\,dv .
$$

Here $c_q(k)=\sum_{a\bmod q}^*e(ka/q)=\sum_{d\mid(q,k)}d\mu(q/d)$
by expanding the unit indicator. This gives multiplicativity and
$d_2=1$, $d_p=-1/(p-1)^2$ for odd primes, $d_{p^j}=0$ for $j\ge2$.
Thus $\sum|d_q|=2\prod_{p>2}(1+(p-1)^{-2})<\infty$ and $\sum d_q=S_2$.
The cancellation over numerators precedes every absolute value in this step.

The functions $g_X(u)u^{it}$ have uniformly bounded variation for $|t|\le H$
(including endpoint jumps), so $|W^\pm_{X,t}(v)|\ll_H(1+|v|)^{-1}$.
The $L^1$ distance from $g_X$ to $1_{[1,2]}$ is $O(1/L+1/X)$,
uniformly controlling the transform error. For fixed $q$, truncate first at
$|v|\le K$ with tails $O_H(1/K)$, then let $X\to\infty$ and $K\to\infty$.
The factor $e(-2v/X)$ tends uniformly to one on each truncation.
By polarized Plancherel, the limit of $J_{X,q}$ is $F(t)$ uniformly for
$|t|\le H$, since the positive wave at zero Mellin frequency is the
conjugate of the negative wave. The same integrable bound gives
$\sup_{X,q,t}|J_{X,q}(t)|\ll_H1$ for large $X$. Absolute summability
of $d_q$ now gives the claimed uniform limit by truncating the denominator sum.

### A rate on each fixed interval

In fact the normalized error is $O_H(1/L)$. For $q\le Q$, removing the
cutoff costs $O_H(q/Q)$ by the product decay bound. On the whole line,
removing the lag phase costs $O_H(\log(2X)/X)$ by integrating
$\min(2,4\pi|v|/X)/(1+|v|)^2$. Plancherel then gives
$\int g_X(u)^2u^{it}\,du=F(t)+O(1/L)$.
The Euler product also gives $\sum_q\sqrt q\,|d_q|<\infty$, since
$\sum_{p>2}\sqrt p/(p-1)^2<\infty$. Thus the combined cutoff error and
omitted series tail are $O_H(Q^{-1/2})$. Including the two wave errors,
the total is

$$
O_H\left(L^{-1}+Q^{-1/2}+X^{-1/8}L^3+X^{-1/4}L^4\right)=O_H(L^{-1}).
$$

## Energy and quantifiers

Set $h(x)=e^x1_{[0,\log 2]}(x)$. Then $F(t)=\widehat h(-t/(2\pi))$,
where $\widehat h(\xi)=\int h(x)e(-x\xi)\,dx$. It follows that

$$
\int_{\mathbb R}|S_2 F(t)|^2\,dt
=2\pi S_2^2\int_0^{\log2} e^{2x}\,dx=3\pi S_2^2.
$$

For fixed $H$ the normalized energy converges to the corresponding truncated
integral by uniform convergence. Given $b<3\pi S_2^2$, take $H>0$ with
truncated integral above $b$, then choose $m$ strictly between them.
Eventually the scaled energy is at least $m$, proving `FixedCapture`.
Explicitly, $F(t)=(2^{1+it}-1)/(1+it)$ implies
$\int_{|t|>H}|S_2F(t)|^2\,dt\le18S_2^2/H$.
For $C=3\pi S_2^2$ one may therefore use any $H>36S_2^2/(C-b)$
and $m=(C+b)/2$.
The total energy here belongs to the limiting profile. The order of limits
is first $X\to\infty$, then $H\to\infty$. This gives no strict saving
for the complementary arcs at growing height.
