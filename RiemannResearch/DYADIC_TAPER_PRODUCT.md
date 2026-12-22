# A unit-budget signed window for shifted prime readings

The finite construction is unconditional. The application below assumes RH for ζ and leaves an explicit strict lower estimate open. In particular, no lower bound for the number of twin primes is inferred from positivity of an auxiliary Fourier coefficient.

## 1. Positive circle multiplier

Use probability Haar measure on $\mathbb R/\mathbb Z$, $e(t)=\exp(2\pi i t)$ and $\|t\|=\operatorname{dist}(t,\mathbb Z)$. Take integers $M,d\ge1$, $0<b\le1/2$, and put $D=d(M-1)$, $N=D+1$. Define

$$
P(t)=\left(\frac1M\sum_{r=0}^{M-1}e(rt)\right)^d
=\sum_{i=0}^D a_i e(it),\qquad K=|P|^2,\quad
\tau_b(t)=(b-\|t\|)_+,\quad V=K*\tau_b .
$$

The $a_i$ are the probabilities of the sum of $d$ independent uniform digits in $\{0,\ldots,M-1\}$. Extend them by zero off the support. The box $I=1_{[-b/2,b/2]}$ on the circle satisfies $I*\widetilde I=\tau_b$ by overlap of arcs, also at $b=1/2$. Direct integration gives $\widehat I(k)=b\,\mathrm{sinc}(\pi kb)$, with $\mathrm{sinc}(0)=1$. Thus for $k\in\mathbb Z$,

$$
C_k=\widehat V(k)= b^2\mathrm{sinc}^2(\pi kb)\sum_j a_{j+k}a_j\ge0,\qquad
V(t)=\sum_{|k|\le D}C_k e(kt).
$$

The expansion follows by integrating the finite expansion of $K$. There is no pointwise Fourier convergence issue. In particular

$$
V(0)=\sum_k C_k\ \ge\ C_0=b^2\sum_i a_i^2
=\frac{b^2}{N}\left(1+\frac12\sum_{i,j=0}^D(a_i-a_j)^2\right)>0 .
$$

Write $v_k=C_k/V(0)$, $U(t)=V(t)/V(0)$. The numbers $v_k$ form a symmetric probability mass function. We have $0\le U\le1$ by the convolution of nonnegative functions and the triangle inequality.

For completeness, let $r=\|t\|\le b$. Reflection of $z$ gives

$$
\tau_b(t-z)+\tau_b(t+z)\ge 2(1-r/b)\tau_b(z).
$$

Indeed it suffices to treat $s=\|z\|\le b$. The two circle distances are at most $|r-s|$ and $r+s$ in some order. For $r+s\le b$ the two real tent heights sum to $2(b-\max(r,s))$, which suffices. For $r+s\ge b$ and $r\ge s$, we have $b-r\le s$ and hence $b-r+s\ge2(b-r)\ge2(b-r)(1-s/b)$. Interchange $r,s$ for the other ordering. Integrating against the even kernel gives $U(t)\ge1-r/b$.

For $\|t\|\ge2b$ the support of $\tau_b(t-z)$ forces $\|z\|\ge b$. The geometric sum then gives

$$
K(z)\le(M\sin(\pi b))^{-2d}\le(2Mb)^{-2d}.
$$

Since $\int\tau_b=b^2$, the exact zero-mode lower bound implies

$$
0\le U(t)\le N(M\sin(\pi b))^{-2d}\le N(2Mb)^{-2d}.
$$

In particular $Mb\ge4$ implies $U(t)\le N64^{-d}$. **The condition $3N\le4^d$ is unnecessary for this circle estimate.** It occurs in an earlier general metric-space estimate. The circle proof uses the full positive Fourier expansion.

## 2. Signed coefficients and central response

Set $0<h=2\pi b\le\pi/2$, $q=\lceil\pi/h\rceil$, $n=q-1$, $\theta=\pi/q$. For $1\le j\le n$ let $s_j=\sin(j\theta)>0$, $A=\sum_j s_j$, $W(x)=\sum_j s_j e^{ijx}$. Write

$$
S(x)=\frac{\cos x-\cos h}{1-\cos h}\frac{|W(x)|^2}{A^2},\qquad
F_c(t)=S(2\pi(t-c))U(t-c).
$$

Extend $s_j$ by zero outside $[1,n]$, and define $E_\ell=s_{\ell-1}+s_{\ell+1}-2\cos(h)s_\ell$. The endpoints $E_0=s_1,E_q=s_n$ must both be retained. On $1\le\ell\le n$ the recurrence gives $E_\ell=2(\cos\theta-\cos h)s_\ell\ge0$. Hence

$$
\sum_{\ell=0}^q E_\ell e^{i\ell x}=2(\cos x-\cos h)W(x),\qquad
B=2(1-\cos h)A^2=\sum_{\ell,j} E_\ell s_j .
$$

Multiplication by $\overline{W(x)}$ now identifies the **exact grouped coefficients**. With $L=n+D$,

$$
F_c(t)=\sum_{|m|\le L}d_m e(mt),\qquad
d_m=e(-mc)\sum_{\ell=0}^q\sum_{j=1}^n
\frac{E_\ell s_j}{B}\,v_{m-\ell+j}.
$$

At a fixed frequency all summands have the same phase. Thus $\sum_m |d_m|=1$ exactly, both before and after grouping. A common translation of the two factors is important here. This also proves $|S|\le1$ and $|F_c|\le1$. With $r=\|t-c\|$, the sign and tail bounds are

$$
F_c(t)\ge0\quad(r\le b),\qquad
F_c(t)\le0\quad(r\ge b),\qquad
|F_c(t)|\le N64^{-d}\quad(r\ge2b,\ Mb\ge4).
$$

There is no claim of that exponential bound in the intervening strip $b<r<2b$.

For $r\le b/2$ use a representative with $|x|=2\pi r\le h/2$. As $\cos(h/2)\ge\cos^2(h/2)=(1+\cos h)/2$, the cosine ratio is at least $1/2$. Also $nh<\pi$ and

$$
\Re(e^{-iqx/2} W(x))=\sum_j s_j\cos((j-q/2)x)
\ge A\cos(\pi/4),\qquad |(j-q/2)x|\le (n-1)h/4.
$$

Consequently $S(x)\ge1/4$ and $U(t-c)\ge1/2$. The combined lower bound is **$1/8$**. Using only the older $1/6$ multiplier estimate gives $1/24$.

## 3. Bandwidth and physical lags

For an integer $X\ge4$ define

$$
\ell_X=\frac{\log(X+2)}{\log X},\quad r_X=\frac{\log(2X+3)}{\log X},
\quad c=\frac{\ell_X+r_X}2,\quad b=\frac{r_X-\ell_X}2,
\quad \lambda=\log\frac{2X+3}{X+2}.
$$

Then $0<b=\lambda/(2\log X)<1/4$. The largest absolute time lag is at most $2\pi L/\log X$. There is no single optimal $d$ without a leakage target. We optimize the bandwidth bound $L$ under specified certificates.

* **Signed factor.** The exact least degree is $n=\lceil\log X/\lambda\rceil-1$. In fact let $p$ have degree $s$, $p(0)=1$, coefficient norm at most one and $p(x)\le0$ for $h\le|x|\le\pi$, in angular coordinates. Equality in the triangle inequality forces all coefficients nonnegative. If $h<\pi/(s+1)$, the $s+1$ nodes $(2j+1)\pi/(s+1)$ modulo $2\pi$ are strictly exterior. Their average value is the constant coefficient, hence nonnegative. Every node is therefore a zero and a local maximum. After multiplication by $z^s$, the corresponding nonzero polynomial of degree at most $2s$ would have $s+1$ distinct double roots, impossible.
* **Original sufficient inequalities.** For $0<\varepsilon<1$, choose $M=\lceil4/b\rceil$ and the first integer $d\ge1$ with $4^d\ge3N_d$ and $64^d\ge N_d/\varepsilon$, $N_d=1+d(M-1)$. Increasing $M$ only makes the constraints and cost larger at fixed $d$, and both exponential-to-linear ratios grow with $d$. If only the old mass condition is imposed, $d=(\log M+\log\log M)/\log4+O(1)$, giving degree $\asymp\log X\log\log X$. The circle proof in §1 deletes the first constraint.
* **Smaller width parameter for the same base 8.** The precise geometric bound permits $M=\lceil8/\sin(\pi b)\rceil\sim 16\log X/(\pi\log2)$ instead. This is the smallest integer satisfying $M\sin(\pi b)\ge8$. With this choice take the least $d\ge1$ such that $N_d64^{-d}\le\varepsilon$ if that certificate is required. For the sign alone $d=1$ suffices. The application below permits either this choice or the simpler chord bound.

### Removing the spurious growth of the tail prefactor

Here is a second paper estimate using the concentration of a single peak. Suppose $Mb\ge1$ and $d\ge1$. When $\|z\|\le1/(4\pi M\sqrt d)$ the real part of the normalized geometric sum is at least $1-1/(8d)$ by $\cos u\ge1-u^2/2$. Hence $K(z)\ge3/4$ by Bernoulli's inequality, and $\tau_b(z)\ge b/2$. Integrating on that arc yields

$$
V(0)\ge\frac{3b}{16\pi M\sqrt d},\qquad
\sup_{\|t\|\ge2b}|F_0(t)|
\le \min\{N, (16\pi/3)Mb\sqrt d\}(M\sin(\pi b))^{-2d}.
$$

Thus $M=\lceil8/\sin(\pi b)\rceil$ with bounded $d=d(\varepsilon)$ gives fixed exterior accuracy at bounded physical lag. For $\varepsilon=X^{-A}$ with fixed $A>0$, the second prefactor permits
$d=\lceil(A\log X+\tfrac12\log\log X+C_A)/\log64\rceil$ with a sufficiently large constant. For the elementary $M=\lceil4/b\rceil$, the same conclusion holds using just $2Mb\ge8$.

If the required quantity is accuracy alone and the base 8 may vary, fix $\rho>1$ and set $M=\lceil\rho/\sin(\pi b)\rceil$. For $Mb<1$ the same local argument works whenever $Mb\sqrt d\ge1/(2\pi)$, which already follows from $\rho>1$ and $\sin(\pi b)\le\pi b$. Choose the least $d\ge1$ giving $(16\pi/3)Mb\sqrt d\,\rho^{-2d}\le\varepsilon$. As $b,\varepsilon\to0$ the leading term in the degree bound is

$$
L\sim\frac{\rho}{2\pi\log\rho}\frac{\log(1/\varepsilon)}b .
$$

It is minimized among these fixed-base bounds by $\rho=e$. This choice trades away the specified base 8. The order in $b,\varepsilon$ is optimal. Indeed the real even centered polynomial is $p(\cos(2\pi t))$ with $p(1)=1$ and degree at most $L$. If $|p|\le\varepsilon$ on $[-1,\cos(4\pi b)]$, affine rescaling and Chebyshev alternation give

$$
L\ge\frac{\operatorname{arcosh}(1/\varepsilon)}
{2\operatorname{arsinh}(\tan(2\pi b))}.
$$

To see this, map the interval to $[-1,1]$. The evaluation point becomes $y=(3+\cos(4\pi b))/(1+\cos(4\pi b))>1$. If $\varepsilon T_L(y)<1$, subtract $T_L(y)$ times the rescaled polynomial from the Chebyshev polynomial $T_L$. The difference has a zero at $y$ and one between each adjacent pair of extrema on $[-1,1]$, a contradiction. Use $\operatorname{arcosh} y=2\operatorname{arsinh}(\tan(2\pi b))$.

## 4. Exact arithmetic transfer

Take finite prime sets $P,Q$, $A=P+2$, $B=Q$, $D_* = A\cap B$, and suppose $D_*\subset[4,(X+2)X]$. Use $s_m=H$, $t_m=H+2\pi m/\log X$ for any common real $H$. At an integer $a$ the matched response is

$$
\Re\sum_{|m|\le L}d_m a^{i(t_m-s_m)}=F_c(\log a/\log X)=:f_X(a).
$$

The open arc $(\ell_X,r_X)$ yields $X+2<a\le2X+2$ at integers. Its preceding copy ends at $(2X+3)/X<4$ in the original $a$ coordinate, and its next copy starts at $X(X+2)$. Endpoints have zero response. Thus the stated band excludes positive aliases. In particular $f_X(a)\le0$ on every exterior match.

Average over **occurrences** $T<\gamma\le2T$ with multiplicity. Let $Z_a=(a/R)^{i\gamma}$, $\mu_a=\mathbb E Z_a$, $\rho_{ay}=\mathbb E Z_a\overline{Z_y}$, $v_a=1-|\mu_a|^2$, and

$$
C_{ay}=\frac{|\rho_{ay}-\mu_a\overline{\mu_y}|^2}{v_av_y}.
$$

Assume the block is nonempty, $v_a,v_y>0$, and $C_{ay}\le1-\delta$ on distinct cross pairs for $0<\delta\le1$. This is the exact centered-defect hypothesis of [DyadicPhaseCoherence](Analysis/DyadicPhaseCoherence.lean), since

$$
v_av_y-|\rho_{ay}-\mu_a\overline{\mu_y}|^2
=v_y(1-|\rho_{ay}|^2)-|\mu_a-\rho_{ay}\mu_y|^2.
$$

Use unit weights and the constant kernel $1$ in [window_transfer](Analysis/DyadicPhaseWindow.lean). For a positive integer tensor power $k$ define the observable

$$
\mathcal R_X=\Re\sum_m d_m \sum_{a\in A,y\in B}
 e^{i(t_m\log a-s_m\log y)} C_{ay}^{\,k}.
$$

Exactly,

$$
\mathcal R_X=\sum_{a\in D_*} f_X(a)+
\Re\sum_{\substack{a\in A,y\in B\\a\ne y}}
 e^{iH\log(a/y)}f_X(a) C_{ay}^{\,k}.
$$

Here the entire mixed exponential is real after summing the taper at site $a$ apart from the common base phase. In particular the second sum, before taking the real part, has absolute value at most

$$
E=(|A||B|-|D_*|)(1-\delta)^k .
$$

The exact error excludes the matched pairs. The central lower bound concerns only matches already present. The sign and the unit budget give the one-sided implication

$$
\mathcal R_X\le
\#\{p\in P:X<p\le2X,\ p+2\in Q\}+E .
$$

The independent sufficient comparison $\mathcal R_X>|A||B|(1-\delta)^k$ does not require computing $D_*$. With arbitrary nonnegative diagonal weights the analogous error is the product of the two absolute masses minus the matched absolute mass, multiplied by $(1-\delta)^k$, and the count is multiplied by the maximum interior diagonal weight.

## 5. Under RH a concrete phase gap and one open inequality

Use arbitrary large integers $X$, allowing all integers as block origins. Let $w=\lfloor X^{1/3}\rfloor$, $I_X=(X+2-w,2X+2+w]$,
$P=\{p\text{ prime}:p+2\in I_X\}$, and $Q=\{q\text{ prime}:q\in I_X\}$. The exterior collar makes the sign useful. Fix

$$
T=X^2,\quad R=2\lfloor 3X/4\rfloor,\quad k=2,\quad H=0.
$$

For example use $n$ from §3, $M=\lceil4/b\rceil$ and $d=1$, or the smaller geometric choice in §3. No choice depends on a twin. All sites are odd for large $X$ and $R$ is even. Two distinct sites, oriented as $m<n$, satisfy $1<n/m<3$. They cannot have ratio $2$. A site and the anchor have oriented ratio strictly between $1$ and $2$. Thus $m\nmid n$ for every ratio needed for a mean or an off-diagonal raw correlation.

Apply [the uniform rational Landau bound](Analysis/ActualUniformRationalLandau.lean#L406) at $U=T,2T$. Under RH the centered Landau sum equals the actual sum of ordinate phases, with multiplicities. The main coefficient vanishes by $m\nmid n$. With $u=\log(n/m)$ the bound is

$$
\left|\sum_{0<\gamma\le U}e^{iu\gamma}\right|
\ll e^{3u/2}(n+\log^2(U+3))+(1+1/u)\log(U+3)
\ll X\log X ,
$$

since $u\ge(n-m)/n\ge1/n$. Subtract the two heights and conjugate if needed. By [the actual zero-count normalization](Analysis/ActualZeroCountNormalization.lean#L164), the block has size $\sim T\log T/(2\pi)$. Hence uniformly $|\mu_a|,|\rho_{ay}|\le\eta=C/X$ for $a\ne y$, with a fixed $C$. It follows that $v_a\ge1-\eta^2$ and, for $\eta\le1/2$,

$$
C_{ay}\le\left(\frac{\eta+\eta^2}{1-\eta^2}\right)^2
=\left(\frac{\eta}{1-\eta}\right)^2\le4\eta^2 .
$$

Take $\delta=1-4\eta^2$. The total error is at most $|A||B|(4\eta^2)^2=O(X^{-2})$, even without a prime counting estimate. This discharges phase separation on paper for this particular schedule. General schedules still require their own estimates.

**Open arithmetic inequality.** With these fixed choices, prove independently that

$$
\boxed{\displaystyle \mathcal R_X>1/X\qquad\text{for arbitrarily large integers }X.}
$$

This would give infinitely many twin primes. In fact under RH it is equivalent for these choices. If $p,p+2$ is a large twin, take $X$ nearest $p/\sqrt2$. Then $\log((p+2)/\sqrt{(X+2)(2X+3)})=o(1)$, so $p+2$ is in the central half where $f_X\ge1/8$. All other interior matches are nonnegative. For the $O(w+1)$ exterior integers the angular distance to the nearest zero of the cosine carrier is $O((w+1)/(X\log X))$. The derivative of the cosine there is $O(h)$ and $1-\cos h\asymp h^2$ with $h\asymp1/\log X$. Thus each exterior response has magnitude $O((w+1)/X)$, since both further factors are bounded by one. Total exterior loss is $O((w+1)^2/X)=o(1)$. Therefore $\mathcal R_X\ge1/8-o(1)>1/X$ for this sequence. This converse uses unrestricted integer origins, and makes no claim for origins restricted to powers of two.

The implication from the strict inequality to twin primes uses no presumed diagonal lower bound. Reversing that logic to supply the inequality would already assume the desired arithmetic conclusion.

## 6. Scope of the formalization

[DyadicTaperProduct](Analysis/DyadicTaperProduct.lean) formalizes the Haar expansion, the zero-mode lower bound, the chord-based tail without a mass restriction, the sine choice, the finite two-time synthesis, the exact grouped and ungrouped budgets, the central and exterior estimates, the quadratic gap from bounded means and raw phases, and the finite implication from a strict reading. The sharper geometric and peak estimates, bandwidth optimality, asymptotic specialization of the Landau and counting estimates, and converse in §5 are paper arguments. The independent lower estimate is open.
