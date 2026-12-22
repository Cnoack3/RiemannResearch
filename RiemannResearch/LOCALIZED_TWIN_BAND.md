# Localized recovery of von Mangoldt jumps in a positive zeta band

The calibrated band in [CalibratedTwins.lean](Analysis/CalibratedTwins.lean) uses $T<\gamma\le2T$, negative real parts, and every occurrence of a nontrivial zero. We retain all three conventions of [commit e636ae2f](https://github.com/Cnoack3/RiemannResearch/commit/e636ae2f79e04517edf6b8323ba2353765e50768). All logarithms are natural unless their base is indicated.

## Results at a glance

In each row the conclusion is uniform recovery of every normalized von Mangoldt jump on $X<n\le 2X+2$ to within $1/(8X)$ for all sufficiently large $X$. All heights refer to the lower edge of the positive band $(T,2T]$.

| Test | Sufficient height | Assumptions and scope |
| --- | --- | --- |
| Any fixed smooth profile, six derivatives used | $X^2$ | Lean proof, unconditional |
| Same support, four derivatives used | $O_\phi(X^{3/2})$ | RH, equation (1) |
| A specially chosen fixed profile for each $\eta>0$ | $O_\eta(X\log X(\log\log X)^{1+\eta})$ | RH, infinite convolution |
| Smooth profile varying with $X$ | $24X\log X+8X\log\log X+512X$ | RH, explicit for $\log X\ge32$ |
| Wider support and a site-dependent sine factor | $CX$ for any $C>4\pi$ | RH, different transform |

The first four rows use support radius $h=1/(8X)$ in the log variable. For uniformly bounded profiles there, the fourth row is optimal through its second term when bounding the sum of the absolute values of the omitted complex zero terms. The two independent strict inequalities at the end remain open.

## Recovery theorem

Let $X\ge2$ be an integer, $X<n\le2X+2$, $h=1/(8X)$, $T\ge2$, $\omega=3T/2$, $D=T/2$, $B=hD$. Let $\phi\in C_c^\infty(\mathbb R;\mathbb C)$ be supported in $[-1,1]$ with $\phi(0)=1$. A fixed example is $\exp(1-1/(1-v^2))$ for $|v|<1$, extended by zero. Define
$$
 H_X(s)=h\int_{-1}^1\phi(v)e^{hsv}\,dv,\qquad
 F_n(s)=n^s H_X(s-i\omega),\qquad
 R_X(n)=-\frac{1}{\log n}\Re\sum_{T<\gamma\le2T}m_\rho F_n(\rho).
$$
Here $\rho=\beta+i\gamma$ ranges over distinct nontrivial zeros and $m_\rho$ is the analytic order of vanishing. Write $A_k=\int|\phi^{(k)}(v)|\,dv$. Under RH, for any integer $k\ge2$,
$$
\boxed{\left|R_X(n)-\frac{\Lambda(n)}{\log n}\right|
 \le\frac{A_k}{\log X}
 \left[2000\sqrt X\,\log(20D)\,B^{1-k}+(3B)^{-k}\right].}
\tag{1}
$$
All constants are independent of $X,n,T$ and $k$. Dependence on the profile is displayed. This holds at the proper powers too. For the choices below the right hand side is eventually at most $1/(8X)$, which proves the requested `JumpEstimate` on restricting to the sites in the repository. In this notation $H(X,n,s)=H_X(s)$ ignores its middle argument.

### Exact localization and all signed terms

For any positive integer $m\ne n$ the nearest possible logarithm is at distance at least $\log(1+1/n)\ge1/(n+1)>h$. Also $\log n-h>0$. Thus
$$
 g(u)=\phi((u-\log n)/h)e^{-i\omega(u-\log n)}
$$
is a complex smooth test supported strictly in $(0,\infty)$, equal to one at $\log n$ and zero at every other integer logarithm. Its bilateral Laplace transform is exactly $F_n(s)$.

Use the smoothed von Mangoldt explicit formula, e.g. [Tao, 246B Notes 4, Exercise 22(ii)–(iii)](https://terrytao.wordpress.com/2021/02/12/246b-notes-4-the-riemann-zeta-function-and-the-prime-number-theorem/). In those Fourier conventions $\widehat g(is/(2\pi))=F_n(s)$. Equivalently integrate $-(\zeta'/\zeta)(s)F_n(s)$ on $\Re s>1$ and move left. The pole at 1 contributes $+F_n(1)$, nontrivial zeros contribute $-m_\rho F_n(\rho)$, and simple trivial zeros give $-F_n(-2j)$. The test supported away from 0 kills the constant term in the distributional derivative of the summatory formula. The logarithmic derivative is regular at zero. Absolute convergence follows from the estimates below, including for negative ordinates. Consequently
$$
 \Lambda(n)=F_n(1)-\sum_{\rho}m_\rho F_n(\rho)-\sum_{j\ge1}F_n(-2j).
$$
In particular the exact signed error is
$$
 \boxed{(\log n)R_X(n)-\Lambda(n)=
 \Re\left(\sum_{\gamma\notin(T,2T]}m_\rho F_n(\rho)
             -F_n(1)+\sum_{j\ge1}F_n(-2j)\right).}
\tag{2}
$$
There is no doubling. The modulated test is complex, so the entire negative-frequency sum stays in the omitted terms. A zero at $T$ is omitted, a zero at $2T$ retained. Neither receives half weight.

For comparison with the compact Weil formula used in Lean, take $k(u)=e^{u/2}g(u)$. Its transform at $(s-1/2)/i$ is $F_n(s)$. The two pole values sum to $F_n(0)+F_n(1)$, and the prime term is exactly $\Lambda(n)$ since the negative test values vanish. In real part, reflection of the test and the spatial gamma identity give
$$
 \Re\Gamma_{\rm Weil}(k)
 =-\int_{0}^{\infty}\frac{e^{u/2}}{e^u-e^{-u}}\Re k(u)\,du
 =-\Re\left(F_n(0)+\sum_{j\ge1} F_n(-2j)\right).
$$
The last equality follows from an absolutely and uniformly convergent geometric series on the support. This explains the apparent extra pole at zero and its cancellation. Estimating both terms separately also suffices.

### Uniform estimate

Integrating the entire exponential by parts $k$ times gives, for $s\ne0$,
$$
 H_X(s)=h(-hs)^{-k}\int_{-1}^1\phi^{(k)}(v)e^{hsv}\,dv,\qquad
 |H_X(s)|\le he^{h|\Re s|}\min(A_0,A_k|hs|^{-k}).
$$
All boundary derivatives vanish. This includes the proposed fourth-order decay with constant $16e^{h/2}\max(A_0,A_4)$. In particular
$$
 |F_n(1)|+\sum_{j\ge1}|F_n(-2j)|
 \le h A_k(3B)^{-k}
 \left(ne^h+\frac{1}{(ne^{-h})^2-1}\right)
 \le A_k(3B)^{-k}.
$$
Indeed $n\le3X$, $e^h<2$, $ne^{-h}>3/2$, and $h\le1/16$. The sum also admits the crude bound $h A_0/((ne^{-h})^2-1)$ without any oscillatory gain.

For a fully numerical count we use the Jensen bound proved below, at most $30\log(|U|+4)$ zero occurrences in $[U-1/2,U+1/2]$ under RH. Split the omitted terms by $2^jD\le|\gamma-\omega|<2^{j+1}D$, $j\ge0$. Each of the two intervals of length $2^jD$ can be covered by at most $2\cdot2^jD$ unit intervals with centers of modulus at most $6\cdot 2^jD$. Thus the combined count is at most $120\cdot2^jD(j+1)\log(20D)$. Now $|n^\rho|=\sqrt n$ under RH, $e^{h/2}\sqrt n\le 4\sqrt X$, and
$\sum_{j\ge0}(j+1)2^{-j(k-1)}\le4$. Hence the omitted sum has absolute mass at most $1920 A_k\sqrt X\log(20D) B^{1-k}$. This proves (1).

### Consequences for the original fixed profile

* With $T=X^2$, $k=4$, the unnormalized omitted sum is $O_\phi(X^{-5/2}\log X)$ and the combined pole and trivial error is $O_\phi(X^{-4})$. The normalized error is $O_\phi(X^{-5/2})$. For example, $X\ge\max(10,10^{11}(1+A_4))$ is more than sufficient by (1).
* With $k\ge2$ fixed, put $\alpha=1+3/(2(k-1))$ and use $T=16cX^\alpha$ where $c\ge1$ and $c^{k-1}\ge 256000(1+A_k)$. For sufficiently large $X$, $\log(20D)\le4\log X$. The zero term is at most $1/(32X)$ and the background is $o(X^{-1})$. Four derivatives therefore allow $T\asymp_\phi X^{3/2}$. Any prescribed $X^{1+\epsilon}$ works with a fixed smooth bump by taking $k>1+3/(2\epsilon)$.
* The same calculation without RH, replacing $\sqrt n$ by $n$ and using the classical unconditional local count, works at $X^2$ already with four derivatives. The Lean argument uses a different global majorant, explained below. RH is retained for the sharper constants and the joint simplicity statement.

## Optimizing the height with a profile that depends on $X$

Write $L=\log X$, $D=T/2$ and $B=hD=T/(16X)$. The following choice works for **every** $L\ge32$.

$$
B=\tfrac32 L+\tfrac12\log L+32,\qquad
T=24X\log X+8X\log\log X+512X.
$$

All sites in a window use the same profile. The first two coefficients are sharp for the continuous absolute Fourier-tail bound and, under a uniform amplitude bound, for the sum of the absolute omitted zero contributions. This qualification matters because cancellation among the actual zero terms might allow a lower height.

### Construction and exact transform

Let $A=B-1$, $a=A/B$, and take the even probability density
$$
\psi(v)=c\exp\!\left(-\frac{1}{1-v^2}\right)\mathbf 1_{|v|<1},
\qquad \psi_B(v)=B\psi(Bv),
$$
where $c$ makes the integral one and the bump is extended by zero at and outside the endpoints. Set $M(z)=\sinh(z)/z$ with $M(0)=1$, and $\Psi(z)=\int\psi(v)e^{zv}\,dv$. For a uniform point $(x,y,z)$ of the unit sphere in $\mathbb R^3$, change the probability density relative to surface probability by the factor $e^{Ax}/M(A)$. This integrates to one since $x$ is uniform on $[-1,1]$. Let $\mu$ be the resulting law of $ay$, and put
$$
f=\mu*\psi_B,\qquad \phi_X(v)=f(v)/f(0).
$$
The support lies in $[-1,1]$ because $a+1/B=1$. The tilted density of $y$ on $(-1,1)$ is
$$
\frac{1}{4\pi M(A)}
\int_{-\pi}^{\pi}\exp\!\left(A\sqrt{1-y^2}\cos\theta\right)\,d\theta.
$$
Pairing opposite angles gives an even density decreasing with $|y|$. This property survives convolution with $\psi_B$ by writing both densities as positive mixtures of indicators of centered intervals and using the overlap length of two intervals. Thus $0\le\phi_X\le1$. For $|y|\le1/A$ and $|\theta|\le1/\sqrt A$, the exponent is at least $A-2$. Using $M(A)\le e^A/(2A)$, the density of $ay$ on $[-1/B,1/B]$ is at least $e^{-2}\sqrt A/\pi$. Consequently
$$
f(0)\ge e^{-2}\sqrt A/\pi.
$$

By rotation invariance for real $s$, and then analytic continuation,
$$
H_X(s)=\frac{h\,\Psi(hs/B)}{f(0)}
\frac{M\bigl(\sqrt{A^2+(ahs)^2}\bigr)}{M(A)}.
$$
The even power series of $M$ removes any square-root choice. This is a smooth compactly supported test in the original recovery identity.

### Uniform transform bound

For $s=\sigma+it$, $0\le\sigma\le1$, $r=|t|\ge D$, put $p=ah\sigma$, $v=aht$ and $Z=A^2+(p+iv)^2$. Then $|v|\ge A$ and
$$
v^2-A^2\le |Z|=\sqrt{(v^2-A^2+p^2)^2+4A^2p^2}
\le v^2-A^2+p^2+2A|p|.
$$
Hence $|\Re\sqrt Z|^2\le p^2+A|p|\le1$ since $A\le3L$ and $h=e^{-L}/8$. Both the integral representation $M(w)=\frac12\int_{-1}^1e^{wu}\,du$ and the quotient for $M$ give
$$
|M(\sqrt Z)|\le e\min\{1,(v^2-A^2)^{-1/2}\}.
$$
Here and below the minimum at the endpoint is one. We also have $1/M(A)\le3Ae^{-A}$. Two integrations by parts give $|\Psi(hs/B)|\le e\|\psi''\|_1(D/r)^2$. For clarity, $\|\psi''\|_1\le512$ follows by bounding the unnormalized second derivative by $e^{-u}(4u^4+8u^3+2u^2)$ with $u=(1-v^2)^{-1}$, using $\sup_{u>0}u^ke^{-u}=(k/e)^k$, and bounding the normalizing integral below by $e^{-4/3}$ on $[-1/2,1/2]$.

Together these estimates give
$$
|H_X(\sigma+it)|\le 10^6 h\sqrt A\,e^{-A} W(r),
\qquad
W(r)=\left(\frac D r\right)^2
\min\!\left\{1,\frac{D}{A\sqrt{r^2-D^2}}\right\}.
$$
Indeed $3\pi e^4\cdot512<10^6$. The square-root factor is useful when summing the tail.

### Summing the errors

Here is a numerical zero-count constant sufficient for this choice of height. Under RH the zeros with $|\gamma-U|\le1/2$ lie in the disk about $2+iU$ of radius $1.6$ since $\sqrt{(3/2)^2+(1/2)^2}<1.6$. Apply Jensen's formula to $g(s)=(s-1)\zeta(s)$ with outer radius $1.9$. The center has modulus $|g(2+iU)|\ge1/\zeta(2)>1/2$. On the outer disk $\Re s\ge0.1$, and the continued identity
$$
\zeta(s)=\frac{s}{s-1}-s\int_1^\infty\{x\}x^{-s-1}\,dx
$$
gives $|g(s)|\le20(|U|+4)^2$. Thus the count with multiplicities is at most $\log(40(|U|+4)^2)/\log(19/16)\le30\log(|U|+4)$.

Every omitted occurrence has $r=|\gamma-\omega|\ge D$, where $\omega=3D$. Grouping $r$ into $[D+j,D+j+1)$ gives at most $60\log(10(D+j))$ occurrences per group, including both sides. The function $W$ decreases, so the sum of $W$ over omitted occurrences is at most
$$
60\left[\log(10D)+\int_D^\infty W(r)\log(20r)\,dr\right]
\le 60\left[\log(10D)+\frac DA(\log(20D)+1)\right]
\le180\frac DA\log(20D).
$$
For the integral use $r=Dx$ and $\int_1^\infty x^{-2}(x^2-1)^{-1/2}\,dx=1$. The same integral with $\log x$ inserted is $1-\log 2$, as follows by setting $x=\sec\theta$.

Since $n\le3X$, $B/A\le2$, $B\le3L$ and $\log(20D)\le2L$, the normalized omitted-zero sum in absolute value is at most
$$
10^6\frac{\sqrt{3X}}L h\sqrt A e^{-A}\cdot180\frac DA\log(20D)
\le 6\cdot10^9\frac{e^{-32}}X.
$$
The normalized pole term is bounded by $10^6(3Xh/L)\sqrt A e^{-A}\le 10^7 e^{-32}/X$. The trivial-zero sum is bounded after normalization by
$$
\frac{2h}{L((ne^{-h})^2-1)}\le\frac{1}{2X^3}.
$$
These three bounds add to less than $1/(8X)$. The calculation handles a zero at the left endpoint by including it in the error bound. Including the right endpoint in the band can only decrease the absolute tail estimate.

## What the height optimization proves

For a smooth $q$ supported on $[-1,1]$ with $q(0)=1$, define
$$
F(z)=\int q(v)e^{izv}\,dv,\qquad
\delta(B)=\int_{|t|\ge B}|F(t)|\,dt.
$$
The continuous absolute-tail method targets $\delta(B)\le C X^{-3/2}$ for $q(v)=e^{hv/2}\phi_X(v)$. This scale comes from the factor $\sqrt n$ on RH, with the local zero density of order $\log T$ balanced by normalization by $\log n$ at the heights considered. A bound on the integral by itself does not control samples at the zero ordinates. The decreasing majorant above gives the necessary discrete control and also gives $\delta(B)\le 2\cdot10^6(B/A)\sqrt A e^{-A}$ by integration.

We prove the universal lower bound $\delta(B)\ge c\sqrt B e^{-B}$ for $B\ge1$ with an absolute $c>0$. Write $R=B+1$, $\delta=\delta(B)$ and
$$
G(z)=\tfrac12\int_{-1}^1 F(z+t)\,dt.
$$
The inverse transform at zero remains one by Fourier inversion, since this averaging multiplies $q$ by $\sin v/v$. On $|x|\ge R$ we have $|G(x)|\le\delta/2$ and $\int_{|x|\ge R}|G(x)|\,dx\le\delta$. In the strip $|\Re w|\le\pi/2$ the function
$$
J(w)=G(R\sin w)e^{-R\cos w}
$$
is bounded by $\|q\|_1$ because $|\Im\sin w|\le\Re\cos w$. On both vertical edges $|J|\le\delta/2$. Applying the maximum principle to $J(w)e^{\epsilon w^2}$ on taller and taller rectangles, then sending $\epsilon\downarrow0$, gives
$$
|G(x)|\le(\delta/2)e^{\sqrt{R^2-x^2}}\qquad (|x|\le R).
$$

For the sharper estimate near the middle, use $K(w)=J(w)\cos w/(1+\cos w)$. This is bounded since $\Re\cos w\ge0$. On $w=\pm\pi/2+iv$ the additional factor has modulus $|\tanh v|\le|\sinh v|$. Substituting $x=\pm R\cosh v$ bounds the sum of the two vertical boundary integrals of $|K|$ by $2\delta/R$. Cauchy's integral formula at real $|u|\le\pi/6$ therefore gives $|K(u)|\le 3\delta/(\pi^2R)$. The horizontal integrals vanish since the width is fixed and the Cauchy denominator grows with the height. Taking $x=R\sin u$ gives
$$
|G(x)|\le\frac{9\delta}{\pi^2R}\exp\!\left(R-\frac{x^2}{2R}\right)
\qquad (|x|\le R/2).
$$
Integrating this estimate, the earlier strip estimate on $R/2\le |x|\le R$, and the exterior bound yields
$$
2\pi\le\int_{\mathbb R}|G(x)|\,dx
\le\delta\left(1+\frac{9\sqrt{2\pi}}{\pi^2}\frac{e^R}{\sqrt R}
+\tfrac R2 e^{\sqrt3 R/2}\right).
$$
This proves the claimed lower bound. Consequently $\delta(B)\le C X^{-3/2}$ requires
$$
B\ge\tfrac32 L+\tfrac12\log L-O_C(1).
$$
The adaptive construction attains this threshold up to an additive constant in $B$. This lower bound concerns only the specified continuous tail criterion. It places no corresponding necessity on signed sums over zeta zeros or on other recovery procedures.

## Matching lower bound for the absolute sum over actual zeros

The continuous criterion also follows from the **discrete absolute** budget, in the setting of uniformly bounded profiles. Here are the details because a mere density heuristic would miss the low ordinates.

Assume RH and $\|\phi_X\|_\infty\le C_0$, and retain $q,F,\delta$ as in the continuous argument. Suppose for at least one $X<n\le2X+2$ the sum of the absolute values of the omitted complex terms is $O((\log X)/X)$ before normalization. Equivalently, with $L=\log X$,
$$
 h\sum_{\gamma\notin(T,2T]}m_\rho |F(h(\gamma-\omega))|
 \ll L X^{-3/2}.
 \tag{3}
$$
We claim that this forces
$$
 T\ge 24X\log X+8X\log\log X-O(X).
$$
It suffices to treat $B\le 3L$. The estimates are uniform, so they also apply along any subsequence. We have $\|F'\|_\infty\le 2e C_0$ and $\|F\|_\infty\le 2e C_0$. In addition
$$
 \|F''\|_1\le C_1\|F\|_1\le C_1(4eC_0B+\delta(B)).
$$
Indeed, if $\chi$ is a fixed smooth cutoff equal to one on $[-1,1]$, Fourier inversion expresses $F''$ as the convolution of $F$ with the integrable inverse Fourier kernel of $-v^2\chi(v)$. Young's inequality applies. No bound on derivatives of $\phi_X$ is used.

The classical Riemann–von Mangoldt formula
$N(V)=\frac{V}{2\pi}\log(V/(2\pi e))+O(\log V)$
implies there are fixed $K,c>0$ such that every half-open interval of length $K$ lying in $|\gamma|\ge X^{1/8}$ contains at least $cL$ occurrences for sufficiently large $X$. Subtract the two estimates, taking $K/(2\pi)$ larger than twice the absolute remainder constant with slack. Use reflection for negative ordinates. For open intervals one can increase $K$ and use an interior half-open interval. See for example [Bellotti and Wong, arXiv:2412.15470](https://arxiv.org/abs/2412.15470) for a quantitative remainder.

In the scaled variable $t=h(\gamma-\omega)$ let $E=\{ |t|>B\}$. Remove from $E$ the interval $|t+h\omega|\le h X^{1/8}$. Each remaining component can be tiled by consecutive intervals $J$ of length $\ell=Kh$, leaving at most a single shorter remainder on a bounded component. Discard a component with fewer than three full intervals. For each full $J$ choose an interior zero sample $t_J$ minimizing $|F|$ among its samples. Then
$$
 \ell\sum_J |F(t_J)|\ll X^{-3/2}
$$
by (3) and the lower count, even with repetitions. For $t\in J$ choose a block of three consecutive full intervals containing $J$ and use its first and third samples. Both interpolation coefficients are bounded by 3. Taylor's formula with integral remainder at $t$ bounds the pointwise error by $18\ell\int_{\rm block}|F''|$. Summing the integrals over the full cells, and using bounded overlap, bounds the total by
$$
 O(X^{-3/2})+O(\ell^2\|F''\|_1).
$$
The uncovered portions of $E$ have total length $O(h X^{1/8})$. For each such portion take a covered interval of equal length in the same tail at distance $O(h X^{1/8})$, possible because only a bounded number of intervals of total length $O(h X^{1/8})$ are missing. Indeed subdivide the outward ray into consecutive intervals of this length with a large enough constant. Each missing piece meets at most two, so a bounded number of steps suffices. The integral on the portion is at most the integral on its translate plus $O((h X^{1/8})^2\|F'\|_\infty)$. There are only a bounded number of portions. This also handles small $B$ when the excluded region meets a band edge.

We conclude
$$
 \delta(B)\ll X^{-3/2}+X^{-2}(L+\delta(B))+X^{-7/4}.
$$
Absorb the $\delta(B)$ term. The continuous lower bound (with $B$ replaced by $\max(1,B)$ if needed) proves the claim. Thus the adaptive height above is sharp through the $X\log\log X$ term **for the absolute omitted-zero sum with this support and uniformly bounded profiles**. Neither (3) nor its necessity is asserted for the real signed recovery error itself. The fixed-profile obstruction below transfers to (3) as well.


## A single fixed profile at nearly logarithmic overhead

If the profile must stay fixed, for any $\eta>0$ set
$$
b_j=\frac{c_\eta}{j(\log(j+1))^{1+\eta}},
\qquad \sum_{j\ge1}b_j=1/2.
$$
Convolve the density $2\psi(2v)$ with the law of the absolutely convergent sum of independent uniforms on $[-b_j,b_j]$. The result is a smooth probability density supported on $[-1,1]$. It is even and decreasing on the positive half-line by the finite convolution argument and uniform convergence of the convolutions, which follows from the bounded derivative of the starting density and the deterministic bound $\sum_{j>m}b_j$ for the omitted displacement. Normalize by its value at zero, which is at least $1/2$.

Let $m=\lceil2L\rceil$ and $D=e/(hb_m)$. For $0\le\sigma\le1$ and $r=|t|\ge D$, the first $m$ uniform transforms give
$$
|H_X(\sigma+it)|\le 2he^h e^{-m}(D/r)^m.
$$
Indeed $|M(b_jhs)|\le e^{b_jh}/(b_jhr)$, and all remaining factors are bounded by their exponential support bounds. With $m\ge2$, the unit-interval summation above applied to $(D/r)^2$ gives a normalized zero tail $O(\sqrt X B e^{-m}\log(20D)/L)$. The normalized pole is $O(Xh e^{-m}/L)$ and the trivial zeros contribute $O(hX^{-2}/L)$. All three are $o(X^{-1})$, with
$$
T=16eX/b_m=O_\eta\bigl(X\log X(\log\log X)^{1+\eta}\bigr).
$$

For comparison, the continuous tail criterion cannot hold at every sufficiently large $X$ for a fixed profile with $T=O(X\log X\log\log X)$. In fact the Fourier transforms of $e^{hv/2}\phi(v)$ and $\phi(v)$ differ in $L^1$ by $O_\phi(h)$ by bounding the difference and its second derivative in $L^1$ and integrating by parts twice. Choosing $X=\lfloor\exp(cR/\log R)\rfloor$ with $c>0$ small enough would then force the untilted transform $F_0$ to satisfy
$$
\int_{|t|\ge R}|F_0(t)|\,dt\le \exp(-c'R/\log R)
$$
for all sufficiently large $R$ and some $c'>0$. Jensen's inequality on each $[j,j+1]$ would imply $\int \log^-|F_0(t)|\,dt/(1+t^2)=\infty$, where $\log^- u=\max(0,-\log u)$. Yet $e^{iz}F_0(z)$ is a nonzero bounded analytic function on the upper half-plane. Map the disk to this half-plane with its center sent to a point $iy$ where that function is nonzero. Jensen's formula gives a uniform bound on the circular means of the negative logarithm's positive part since the positive logarithm is bounded. Fatou's lemma at the boundary yields a finite integral with weight $y/(\pi(y^2+t^2))$, comparable to $1/(1+t^2)$. This contradiction explains the difference between the fixed and adaptive constructions.
## A separate linear-height option if the test may depend on the site

The Lean interface permits a different $H(X,n,\cdot)$ for each $n$. Here is a useful distinction between that freedom and the prescribed narrow support. Fix any $C>4\pi$, choose $a>0$ with $4\pi e^a<C$, and take a fixed smooth cutoff $\chi$ supported on $[-a,a]$ with $\chi(0)=1$ and $|\chi|\le1$. Use $T=CX$ and
$$
 H_{X,n}(s)=\int\chi(v)\frac{\sin(\pi n(e^v-1))}{\pi n(e^v-1)}e^{sv}\,dv
$$
with the continuous value at zero. At $v=\log(m/n)$ the ratio is $\mathbf 1_{m=n}$. Thus (2) holds again with $H_{X,n}$, for large $X$. The wider support and exact zeros at the other sample logs replace the small support. No arithmetic weights are used to define the transform.

For $s=\sigma+it$, $0\le\sigma\le1$, $|t|\ge D$, use the integral representation of the sine ratio to average over $-1\le y\le1$ the phase $tP(v)$ with
$$
 P(v)=v+\frac{\pi ny}{t}(e^v-1).
$$
For all sufficiently large $X$, $\pi n e^a/D\le1-\eta$ with $\eta=(1-4\pi e^a/C)/2>0$. On the support we have $P'\ge\eta$ and $|P^{(j)}|\le1$ for $j\ge2$. For $b_0=\chi e^{\sigma v}$, define $b_{j+1}=(b_j/P')'$. Three integrations by parts give
$|H_{X,n}(s)|\le 2a \sup\|b_3\|_\infty |t|^{-3}$,
where the supremum is over $\sigma\in[0,1]$ and $\pi ny/t\in[-(1-\eta)e^{-a},(1-\eta)e^{-a}]$. This is an explicit finite constant by compactness. The same zero shells as before give omitted mass $O_{C,a,\chi}(\sqrt X D^{-2}\log(20D))$. The pole costs $O_{C,a,\chi}(X D^{-3})$ and the trivial zeros at most $2a/((ne^{-a})^2-1)$. This alternative therefore proves the same jump estimate under RH at linear height. It changes the transform, so the preceding lower bound does not apply. No optimal constant is claimed for this enlarged class.

## The two remaining strict inequalities

Let $I_X$ be the actual `sites X` of the repository. A start $n$ lies in $(X,2X]$ and both $n$ and $n+2$ avoid prime divisors $q$ with $q^{16}\le X$ and all proper powers. Every twin start in the interval survives. At either site $j$, the jump divided by $\log j$ is precisely $P(j)=\mathbf 1_{j\ {\rm prime}}$. Write $\epsilon_j=R_X(j)-P(j)$, $S_X=\sum_{n\in I_X}R_X(n)R_X(n+2)$ and $C_X$ for the number of actual twin starts. Then
$$
 S_X-C_X=\sum_{n\in I_X}
 \left(\epsilon_nP(n+2)+P(n)\epsilon_{n+2}+\epsilon_n\epsilon_{n+2}\right).
$$
Using $\delta=1/(8X)$ and $|I_X|\le X$,
$$
 |S_X-C_X|\le X\delta(2+\delta)=\tfrac14+\tfrac{1}{64X}\le\tfrac{17}{64}.
$$
Thus $S_X>1/2$ is eventually equivalent to the presence of at least one twin pair in that very window. Positivity alone would leave room for a spurious small positive reading.

For each zero occurrence $i$ in the band put $w_{i,j}=-\Re F_j(\rho_i)/\log j$. For $b\ne0$ the calibrated loss at width $T$ equals $\ell_T(d)=d^2/(T^2+d^2)$ by `phaseLoss_eq`. Put
$$
 V_X=\sum_{n\in I_X}\sum_{i,j}|w_{i,n}w_{j,n+2}|,\qquad
 M_X(r)=\sum_{n\in I_X}\sum_{i,j}w_{i,n}w_{j,n+2}
 [1-\ell_T(\gamma_i-\gamma_j)^r].
$$
The signed remainder is $S_X-M_X(r)=\sum_{n,i,j}w_{i,n}w_{j,n+2}\ell_T(\gamma_i-\gamma_j)^r$. The finite band gives $|S_X-M_X(r)|\le2^{-r}V_X$. Applying `CalibratedTwins.joint_iff` under RH identifies the conjunction of global simplicity and infinitely many twins with precisely the following two conditions.

1. **Simplicity.** For every $y\in\mathbb R$ there is a natural $k$ with `PrimeMultiplicity.row k 1 y < 2`.
2. **Twin primes.** For arbitrarily large integers $X$ there is a natural $r$ with $M_X(r)>1/2+2^{-r}V_X$.

In fact one can prescribe $r=\lceil\log_2(16(1+V_X))\rceil$. The absolute remainder is then at most $1/16$. When $C_X\ge1$ we have $S_X\ge47/64>1/2+2/16$, implying the strict mixed inequality. Conversely the mixed inequality implies $S_X>1/2$. This removes any need to search in the degree to state the criterion.

For the original fixed profile at $X^2$ one can even take $r=\lceil(2+\epsilon)\log_2 X\rceil$ for any fixed $\epsilon>0$, eventually. Indeed the unit counts and the second-derivative envelope give
$\sum_i|w_{i,n}|\ll_\phi\sqrt X\, h\sum_{j\ge0}(1+hj)^{-2}\ll_\phi\sqrt X$,
using $\log(2T+5)\ll\log n$. Hence $V_X\ll X^2$. At the adaptive logarithmic height the crude bound $|H_X|\le 2he^h$ on the critical line and $O(T\log T)$ occurrences give $V_X\ll X^2\log^2 X$, still sufficient for the same prescribed degree.

## Formalization and scope

[LocalizedTwins.lean](Analysis/LocalizedTwins.lean) uses the compact Weil formula and an independent truncation proof. For a fixed smooth profile with $P=\sup |\phi|$, the bound on the real gamma integral is $8Ph$ for $X\ge16$. Put $W(s)=1+|(s-1/2)/i|^2$ and $M=\sum_\rho m_\rho/W(\rho)<\infty$. For $d=|\Im s-\omega|\ge X^2/2$, $0\le\Re s\le1$, one has $W(s)\le18d^2$. At $z=-ih(s-i\omega)$ one has $|\Im z|\le1$, $d\le8X|z|$, $X\le16|z|$ and $4X\cdot18d^2\le10^{10}|z|^6$. If $A=e A_6$, six integrations by parts therefore give $|F_n(s)|W(s)\le10^{10}Ah$. Apply this both to the omitted zeros and to $s=0,1$. The unnormalized error is at most
$$
 [(M+2)10^{10}A+8P]h.
$$
The finite constant is eventually at most $\log n$, proving the all-site jump estimate without RH. The joint theorem additionally takes RH. The optimized heights, discrete lower bound, linear variant and prescribed degree are paper results. None supplies either of the two independent strict inequalities.
