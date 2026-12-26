# Pareto Fourier, inverse Mellin and the high-divisor correlation at 9/8

**Status on 26 December 2026.** Under RH and Dirichlet GRH, the argument below removes a region extending past divisor product $T$. It uses the trilinear bound in [Pascadi, proof of Theorem 4.7, (4.11)–(4.12)](https://arxiv.org/pdf/2611.34917#page=41) as an external preprint result. The individual estimate (A) remains open. Neither Hardy–Littlewood nor a hypothesis on the joint law of zeros is used.

## 1. Statement and limits

Use the [original normalization](GUE_COMPOSITE_PAIRS.md). Write $\ell=\log T$, $\alpha_m=\log m/\ell$, $g(\alpha)=\chi(\alpha)e^{-2\pi j(\alpha-1)}$, with $\chi$ smooth, real, supported compactly in $(3/4,5/4)$ and one on $[1,9/8]$. Let $E=\Lambda-B_{\lfloor T^{1/3}\rfloor}$ with the Ramanujan subtraction in that note. Define

$$
 K(v)=\int_1^2\cos(sv)\,ds,\quad J(v)=K(v)\eta(v/T^t),\quad
 w(m)=g(\alpha_m)/\ell,\qquad
 W_J(m,n)=\frac{(-1)^j w(m)w(n)}{\sqrt{mn}}J(T\log(m/n)).
$$

Here $\eta$ is real, even, smooth, one on $[-1,1]$ and zero off $[-2,2]$. Let $A_{T,j}=\sum_{m\ne n}W_K(m,n)E(m)E(n)$. The target is

$$
 \limsup_{T\to\infty} A_{T,j}\le C e^{-\pi j/2}
 \quad\text{for every sufficiently large integer }j. \tag{A}
$$

Take $t=1/10000$, $u=1/2-4t=1249/2500$, $U=\lfloor T^u\rfloor$. The high-divisor coefficient is $F(m)=\sum_{da=m,\ d>U}\mu(d)\log a$. Define the region

$$
 \mathcal D=\{(d,e):de\le T^{1.055},\quad d^2e\le T^{1.597},\quad de^2\le T^{1.597}\}.
$$

All decimal exponents here are exact rationals. Write $B_P(m,n)$ for the sum of $\mu(d)\mu(e)\log a\log b$ over $da=m,\, eb=n,\,d,e>U,\,(d,e)\in P$. Write $C_P$ for the same sum with $\mu(a)\mu(b)$ replacing $\mu(d)\mu(e)$. No symmetry factor is suppressed.

**First comparison.** For each fixed $j$,

$$
 A_{T,j}=\sum_{\substack{m\ne n\\(m,n)=1}} W_J(m,n) B_{\mathcal D^c}(m,n)
 +O_{j,\epsilon}(T^{-t+\epsilon}). \tag{1}
$$

**Second comparison.** One can force the product of the indices to be squarefree. For each fixed $j$,

$$
 A_{T,j}=\sum_{m\ne n} W_J(m,n)\mu(mn) C_{\mathcal D^c}(m,n)
 +O_{j,\epsilon}(T^{-1/80000+\epsilon}). \tag{2}
$$

In either formula the contributing divisors satisfy

$$
 [d,e]=de>T^{1.048},\qquad \max(d,e)>T^{0.5275}.
$$

Indeed $d,e>T^u$. If $de\le T^{1.048}$ then $(de)^2/\min(d,e)< T^{1.5964}$. If both divisors are at most $T^{0.5275}$ then $de\le T^{1.055}$ and $de\max(d,e)\le T^{1.5825}$. Either case forces membership in $\mathcal D$. Coprimality gives the lcm identity. The complement is a union. In particular both mixed ranges are still present.

## 2. Pareto Fourier representation and the first reduction

On $[1,\infty)$ use $dx/x^2$, whose masses on $[n,n+1)$ are $1/(n(n+1))$. For finite jumps $c_n$ at positive integers let $P_c(x)=\sum_{n\le x}c_n$. At $z=1/2+iy$, direct integration of each ray gives

$$
 z\mathcal F_P P_c(y)
 =z\int_1^\infty P_c(x)x^{1/2-iy}\frac{dx}{x^2}
 =z\int_0^\infty P_c(e^v)e^{-zv}\,dv=\sum_n c_n n^{-z}.
$$

Let $J(v)=\int_\mathbb R e^{-isv}V_T(s)\,ds$. As in [the comparison note, §2](GUE_COMPOSITE_PAIRS.md), $V_T$ is the convolution of the symmetric half-weight indicator with a Schwartz approximate identity. Its total variation as a density is bounded. It is bounded on $1/2\le |s|\le3$ and rapidly negligible, with integrable tails, outside this set. It can be signed. For real rows $f,h$ put $c_n(f,l)=w(n)f(n)\mathbf1_{l\mid n}$, $Z_l(f;s)=z\mathcal F_P P_{c(f,l)}(Ts)$ with $z=1/2+iTs$. Then

$$
 \sum_{\substack{m\ne n\\(m,n)=1}} W_J(m,n) f(m) h(n)
 =(-1)^j\sum_{l\le H_0}\mu(l)\left[
 \int V_T(s)Z_l(f;s)\overline{Z_l(h;s)}\,ds
 -\sum_{l\mid n}\frac{w(n)^2 f(n)h(n)}n\right]. \tag{3}
$$

Here $H_0=4T^{1/4+t}$. Indeed on a smooth dyadic block $m\asymp X$ one has $|n-m|\le H\ll XT^{-1+t}$, and $l\mid n-m$. This explains the finite limit in (3) and why the diagonal must be subtracted at each $l$. For Cauchy–Schwarz below, use absolute height weights, with a bounded majorant on $1/2\le|s|\le3$, and treat the diagonal separately.

Apply [§5, formula (6)](GUE_COMPOSITE_PAIRS.md) with $\lambda=4t$. The exponent of the first GRH error is $u-1/2+3t/2=-5t/2$, that of the second is $(u+5/4)/2-1+2t=-1/8$, the elementary congruence error has exponent $2u-1+2t=-6t$, and $H/T^{1/3}\ll T^{-1/12+t}$. Thus the left side of (3) with $f=h=F$ differs from $A_{T,j}$ by $O_{j,\epsilon}(T^{-t+\epsilon})$. The exact subtraction from this new sum to (1) is the same coprime sum with $B_{\mathcal D}$. Sections 3–5 bound it, including a version with extra square divisibility needed for (2).

## 3. Congruences and the zero frequency

Put $\zeta_0=1/40000$ and $Z=T^{\zeta_0}$. For the first comparison leave the summand alone. For the second allow the extra factor $M_Z(m)M_Z(n)$ where $M_Z(m)=\sum_{r\le Z,\ r^2\mid m}\mu(r)$. This section and the next two estimate just the sum with $(d,e)\in\mathcal D$ in these two cases. Constants may depend on $j,\epsilon$ and the fixed test functions. All dyadic sums and fixed powers of logarithms can be absorbed into $T^\epsilon$.

First partition $d\asymp D,e\asymp E'$ into intervals starting at $T^u$ and doubling. A block need only be considered if it meets $\mathcal D$. Within the block separate all three product inequalities by truncated Perron inversion. For each positive integer argument $N=de,d^2e,de^2$ use the corresponding threshold $Y$ rounded to $\lfloor Y\rfloor+1/2$, real part $1/\ell$ and height $T^{50}$. Integrating $(Y/N)^s/s$ on this line with factor $1/(2\pi i)$ has error $O((Y/N)^{1/\ell}/(T^{50}|\log(Y/N)|))$ by the elementary Perron formula. This is $O(T^{-40})$ here even at the nearest integers. The coefficient cost is $O(\ell)$ per integral. The resulting row twists have bounded modulus and polynomially bounded imaginary exponents. The same argument applies to the energy estimates in §6 after expanding their bilinear expressions.

We use the following RH consequence for such twists, including logarithmic factors by partial summation. For $a,b\ge1$, $D\ge1$ and polynomially bounded parameters,
$$
 \sum_{\substack{d\asymp D,\ a\mid d\\(d,b)=1}}
       \frac{\mu(d)d^{i\tau}}d
 \ll_\epsilon T^\epsilon (Da)^{-1/2}. \tag{4}
$$
This holds for subintervals. Reduce to $d=ak$ with $(k,ab)=1$, the other cases vanishing. For $k\le y$ the twisted partial sum is $\ll_\epsilon T^\epsilon y^{1/2}$, with the exponent loss understood uniformly for quantities bounded by fixed powers of $T$. Indeed apply Perron at a half-integer with polynomial height large enough for negligible error and move to $1/2+\delta$. The reciprocal zeta function has subpower growth under RH on this closed right half-plane, and the removed factors cost $\prod_{p\mid ab}(1-p^{-1/2-\delta})^{-1}\ll_\epsilon (ab)^\epsilon$. One can choose $\delta$ and the growth loss arbitrarily small relative to the fixed polynomial heights. See [Titchmarsh, Chapter XIV](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf#page=173). This also justifies using the small real powers from Perron by partial summation.

Write $h=n-m\ne0$ on a block $m\asymp X$. Expand coprimality using $l\mid h,\ l\mid m$ with coefficient $\mu(l)$. In a term of the two masks put $D_1=[d,r^2]$, $D_2=[e,s^2]$ (take $r=s=1$ without the masks). Let
$$
 b=(D_1,l),\quad f=(D_2,l),\qquad R=D_1/b,\quad S=D_2/f,\quad g_0=(R,S).
$$
Only squarefree $l$ occur. Write $R=g_0 i$, $S=g_0 j'$, $(i,j')=1$. The congruences force $lg_0\mid h$. Writing $h=lg_0 k$, the allowed $m$ run through
$$
 m=lg_0 z,\qquad z\equiv-k i\bar i\pmod {ij'},
$$
where $\bar i$ is the inverse of $i$ modulo $j'$ (trivial character when $j'=1$). Indeed $R\mid m/l$ and $S\mid(m+h)/l$. With $\mathrm e(y)=\exp(2\pi i y)$ and $\Omega_h(x)$ the smoothly localized $W_J(x,x+h)$, Poisson gives exactly
$$
 \frac1{lg_0ij'}\sum_{v\in\mathbb Z}\mathrm e(-vk\bar i/j')
 \int \Omega_h(x)\log(x/d)\log((x+h)/e)
        \mathrm e(-vx/(lg_0ij'))\,dx . \tag{5}
$$
In (5) powers of the imaginary unit in $\mathrm e$ are unrelated to the integer index $i$.

For $v=0$ work before subdividing the folded lengths $D_1,D_2$. Fix $h,l,b,f,g_0$ and use $\sum_{a\mid (R/g_0,S/g_0)}\mu(a)$, with $\delta=g_0 a$. The first row, weighted by $1/R$, satisfies
$$
 \sum_{\substack{d\asymp D\\(D_1,l)=b,\ \delta\mid R}}
      \frac{\mu(d)d^{i\tau}}R\log(x/d)
 \ll T^\epsilon r\sqrt{\frac b{D\delta}} . \tag{6}
$$
To see this, require $b\delta\mid D_1$ and $(D_1,l/b)=1$, which are exactly the conditions since $l$ is squarefree. The latter condition requires $(r,l/b)=1$ and $(d,l/b)=1$. The former says $b\delta/(b\delta,r^2)\mid d$. Expand $1/R=b(d,r^2)/(dr^2)$ with $(d,r^2)=\sum_{c\mid d,\ c\mid r^2}\varphi(c)$. In (4) the new required multiple is at least $b\delta/r^2$, and $\sum_{c\mid r^2}\varphi(c)=r^2$. This proves (6).

Multiply the two bounds and the remaining factor $g_0/l$ from (5). Since $\sqrt{bf}\le l$ and $\int|\Omega_h|\ll_j1$, the result is $\ll T^\epsilon rs/(a\sqrt{DE'})$. Sum harmonically over $a$, by divisor bounds over $l,g_0,b,f$ at fixed $h$, then over the two square roots and $h$. The total zero mode is
$$
 \ll T^\epsilon H_0 Z^4/U ,
$$
with $Z$ replaced by one in the unmasked case.

## 4. Nonzero frequencies and inverse Mellin separation

For the nonzero modes first combine the terms with a common $D_1$ in the first row and a common $D_2$ in the second. There are at most $\tau(D_i)^2$ choices in a row since both the original divisor and the square root divide $D_i$. This prevents an extra factor $Z^2$. Keep the logarithms by expanding each difference into a function of the continuous variables and a function of the original divisor. Thus all row coefficients before the factors $1/i,1/j'$ are $O(T^\epsilon)$. No cancellation of these new coefficients is presumed.

Dyadically subdivide $D_1,D_2$. Take $P=Z^2\max(D,E')$ and $Q=Z^2\min(D,E')$, with $D,E'$ the lower endpoints of the original intervals. In the unmasked case use $Z=1$. The larger and smaller folded lengths are bounded by $2P,2Q$ respectively. Because a pair in the original block met all three cuts before separation, we have
$$
 T^u\le Q\le P,\qquad PQ\le T^{1.055}Z^4,\qquad P^2Q\le T^{1.597}Z^6. \tag{7}
$$

For fixed $l,b,f,g_0$ write $i\asymp M,j'\asymp N$ for the two reduced lengths. After ordering them the larger is $\ll P$ and the smaller $\ll Q$. The restrictions on the gcd with $l$ are separate restrictions on each row. Derivatives of order $r_0$ of $\Omega_h$ are $\ll_{j,r_0} X^{-1-r_0}T^{r_0t}$, since $|h|\ll XT^{-1+t}$, and the logarithms cost only powers of $\ell$. Repeated integration by parts thus allows the common ranges
$$
 0<|k|\ll\frac{XT^{-1+t}}{lg_0},\qquad
 0<|v|\ll\frac{T^{2t}lg_0 MN}{X}.
$$
The discarded aggregate is smaller than any fixed negative power of $T$ by taking sufficiently many derivatives. In particular $a=|kv|\ll A_0=T^{3t-1}MN$ up to a constant. With no integers in one range the sum is empty.

At fixed $v,x$ take $\omega$ smooth compactly supported on the positive axis, one on $[1,4]$, and
$$
 \Psi(y)=\omega(y)\mathrm e\left(-\frac{vx}{lg_0 MN y}\right),\qquad
 \Psi(y)=\int_\mathbb R \widehat\Psi(\tau)y^{i\tau}d\tau,\quad
 \widehat\Psi(\tau)=\frac1{2\pi}\int_0^\infty\Psi(y)y^{-i\tau}\frac{dy}{y}.
$$
In this transform the exponent $i\tau$ uses the imaginary unit. At $y=(i/M)(j'/N)$ this separates the indices into two unimodular twists. Two integrations by parts in $\log y$ give the uniform majorant $O(T^{4t}(1+|\tau|)^{-2})$. This step is essential to use a trilinear bound with one coefficient per variable.

At fixed $x,\tau$ and sign of $vk$, collect all factorizations of $a=|kv|$ into the third coefficient. Its modulus is $\ll T^{4t+\epsilon}X^{-1}(1+|\tau|)^{-2}$ since there are at most twice the divisor count of $a$ possibilities. Dyadically split $a$. In a block of length scale $A\ll A_0$ the first two coefficient norms, including $1/i,1/j'$, are $\ll T^\epsilon M^{-1/2}, T^\epsilon N^{-1/2}$ and the third costs the displayed bound times $\sqrt A$. Both signs and both orientations are retained.

## 5. The trilinear estimate and the endpoint obstruction

Use [Alexandru Pascadi, *Sums of Kloosterman fractions and applications*, pp. 41–42](https://arxiv.org/pdf/2611.34917#page=41), with integer phase multiplier $\pm1$. For the square of the trilinear sum with phase $\mathrm e(\pm a\bar i/j')$, after extracting the three squared coefficient norms and a subpower factor, (4.11) with replacement (4.12) gives the following upper bound for any $L\ge1$. Order the two lengths, use monotonicity at fixed $L$, and enlarge to $P,Q$ and $A_* = T^{3t-1}PQ$ up to constants. Expanding the eighth root by subadditivity gives
$$
 \mathcal B =
 A_*^2+\frac{P^2}L+\frac{P^{3/2}A_*}{\sqrt L}
 +\frac{PQ\sqrt{A_*}}{L^{3/2}}
 +A_*Q^{3/2}L^2
 +A_*^{9/8}P^{3/8}Q^{9/8}L
 +A_*P^{3/4}Q L^{1/4}. \tag{8}
$$
The reversal of the reduced lengths is permitted by the reciprocity argument on p. 42. In the factor from the **norms**, keep $A/(MN)\ll T^{3t-1}$ before enlargement. Integrating the bound in $x,\tau$ and using (5), the square of the contribution for fixed $l,b,f,g_0$ and fixed blocks is
$$
 \ll \frac{T^{11t-1+\epsilon}}{l^2g_0^2}\mathcal B. \tag{9}
$$
Thus after taking square roots all sums over $g_0$ and $l$ are harmonic up to divisor factors, since $b,f\mid l$. This is why inclusion-exclusion does not cost the number of shifts.

Put $p=\log_T P,q=\log_T Q,z=p+q-1+3t,\lambda=2p-1+1/400$ and $L=T^\lambda$. Under (7), $\lambda\ge0$. The seven exponents in (8) are
$$
 2z,\quad 2p-\lambda,\quad 3p/2+z-\lambda/2,\quad
 p+q+z/2-3\lambda/2,\quad z+3q/2+2\lambda,\quad
 9z/8+3p/8+9q/8+\lambda,\quad z+3p/4+q+\lambda/4 .
$$
Each is at most $1-11t-1/1000$ without the masks and at most $1-11t-7/10000$ with them. Both inequalities follow by linear arithmetic. Wolfram Language maximized the seven linear forms with the common offset $11t-1$ over each polygon. The largest values were $-11/10000$ and $-29/40000$. Lean checks the slightly relaxed margins just stated. Combining (6)–(9) proves the deletion bound $O_{j,\epsilon}(T^{-1/2000+\epsilon})$ without masks and $O_{j,\epsilon}(T^{-7/20000+\epsilon})$ with $M_Z$. This proves (1).

**Where the argument stops.** At $X=T^{9/8}$ take $P=Q=T^{9/16}$. Even with $t=0$, for every $\lambda$ the second and fifth terms in (8) satisfy
$$
 \max\{9/8-\lambda,\,31/32+2\lambda\}\ \ge\ 103/96.
$$
The right side exceeds the budget $1$ in (9). The weighted average with weights $2/3,1/3$ proves the inequality. This diagnoses a loss in this particular upper bound. It gives no lower bound on the correlation. Neither additional integration by parts at the first dual frequencies nor the separated norm estimates supply a saving for the whole remaining region.

The loss already occurs **strictly inside** the target band. At $X=T^{2p}$ with $P=Q=T^p$, the same weighted average is $(15p/2-1)/3$, exceeding one for $p>8/15$. For example at $p=11/20$ it is $25/24$. This is consequential for (A) because the two amplitude factors at $\alpha=11/10$ give $e^{-2\pi j/5}$, which decays more slowly than $e^{-\pi j/2}$. The endpoint $\alpha=9/8$ by itself would only cost the allowed rate.

## 6. Squarefree restriction

We detail two distinct steps to justify (2). Deleting a region before passing to squarefree indices would require controlling the deletion again on that support.

### 6.1. Small square divisors in the full sum

Write $L_0(n)=\sum_{d\le U,d\mid n}\mu(d)\log(n/d)$, so $F=\Lambda-L_0$. For $D>1$ the $\Lambda$ part of $F\mathbf1_{D\mid n}$ occurs only on proper powers if $n>D$, as it does for $D=[l,r^2]$ with $l\le H_0,r\le Z$. Such powers cost $O(T^\epsilon H/\sqrt X)$ on a block by counting them, with all divisor multiplicities absorbed. Hence in the difference between (3) for $FM_Z$ and for $F$, the added rows have the form $-L_0\mathbf1_{D\mid n}$ with the signed coefficients from $M_Z-1$.

For clarity here is the needed cancellation in the congruence means. Freeze the continuous argument of $L_0$ at $x\asymp X$. Denote its Ramanujan coefficients by $\widehat L_q$. By [§3, equation (4) of the comparison note](GUE_COMPOSITE_PAIRS.md),
$$
 |\widehat L_q-\mu(q)/\varphi(q)|\ll T^\epsilon/\sqrt{qU}\quad(q\le U),
 \qquad |\widehat L_q|\ll T^\epsilon/q.
$$
The first bound and the tail beyond $U$ give a squared $\ell^2$ error $\ll T^\epsilon/U$. For $D>1$ the squared $\ell^2$ norm of the coefficients of $L_0\mathbf1_{D\mid n}$ is $\ll T^\epsilon/(DU)$. In detail, as in [§4 of the comparison note](GUE_COMPOSITE_PAIRS.md), restriction to $n=Da$ gives
$$
 \gamma_j=\sum_{q/(q,D)=j}\frac{\varphi(q)}{\varphi(j)}\widehat L_q.
$$
Reduction of units gives $c_q(Da)=\varphi(q)c_j(a)/\varphi(j)$ for $j=q/(q,D)$. Each fiber has at most $\tau(D)$ elements, all of the form $q=je$ with $e\mid D$. For $j\le U/D$ the full main term cancels because either $(j,D)>1$ excludes squarefree $q$ or the sum gives $\mu(j)\sum_{e\mid D}\mu(e)/\varphi(j)=0$. The error bound on $\widehat L_q$ and $\varphi(q)/\varphi(j)\le e$ give $|\gamma_j|\ll T^\epsilon\sqrt{D/(jU)}$ there, and elsewhere $|\gamma_j|\ll T^\epsilon/j$. These bounds imply $\sum_j|\gamma_j|^2\ll T^\epsilon D/U$ also when $D>U$. Extending back by zero gives coefficient $\gamma_{q/(q,D)}/D$ by lifting each rational frequency to its $D$ preimages. This proves the norm bound.

At fixed $l$, summing these norms over $r\le Z$ with $[l,r^2]>1$ costs
$$
 \ll \frac{T^\epsilon}{\sqrt{lU}}\sum_{r\le Z}\frac{\sqrt{(l,r^2)}}r
 \ll \frac{T^{2\epsilon}}{\sqrt{lU}},
$$
by $\sqrt{(l,r^2)}\le(l,r)$ and the divisor expansion of the gcd. For $l=1$ the row $F$ in a mixed mean uses the error $\mu(q)/\varphi(q)-\widehat L_q$, since averaging $\Lambda$ over reduced residues gives the first coefficient. For $l>1$ both rows use the restricted estimate. Thus the summed means cost $\ll T^\epsilon H/U$ by Cauchy and $\sum_{0<|h|\le H}|c_q(h)|\ll H\tau(q)$, using the pointwise majorants just proved.

For the errors the Chinese remainder count involves at most $UZ$ labels per side. Sum only over $l\mid h$, giving $\ll T^\epsilon (UZ)^2T^{-1+2t}$. For the only remaining mixed case, $l=1$ with $\Lambda$, the character argument of [§3](GUE_COMPOSITE_PAIRS.md) applies to the moduli $[d,r^2]$ with multiplicity. The first character cost counts $UZ$ terms, and the second uses $\sum_{r\le Z,d\le U}[d,r^2]^{-1/2}\le 2Z\sqrt U$. This gives the two exponents $u+\zeta_0-1/2+3t/2$ and $\zeta_0+(u+5/4)/2-1+2t$. Nonunits cost $\ll T^\epsilon UZH/X$. All of these errors are $O(T^{-t+\epsilon})$. Consequently the full coprime sum can be replaced by the one with $M_Z$ on both legs at this cost.

### 6.2. Large square divisors by inverse Mellin and Cauchy

Here is a common bound for the full sum and the deleted region, including its separated twists. For a smooth block $n\asymp X$ let a divisor row have the form
$$
 L_a(n)=\sum_{d\le D,\ d\mid n}a_d\log(n/d),
 \qquad |a_d|\ll T^\epsilon,\qquad D\ll T^{0.55}.
$$
The folded cutoff is unnecessary for this step. The original $d,e$ in $\mathcal D$ are at most $T^{(1.597-u)/2}=T^{0.5487}$, so the dyadic blocks used with Perron satisfy this condition. The full short row $L_0$ does as well. For $R_0<r\le 2R_0$ let $L_a$ be multiplied by $\sum_{r^2\mid n}\mu(r)$ in that range and by $\mathbf1_{l\mid n}$, with $l\asymp L_1\le H_0$. Allow shortened ranges and the singleton $r=1$. Let $\mathcal E$ sum over such $l$ the squared transform norm on $1/2\le|s|\le3$ and the positive diagonal mass. We claim
$$
 \mathcal E \ll T^\epsilon
 \left(\frac1{R_0}+\min\left\{\frac{L_1 D R_0}{T},\frac{H_0}{L_1 R_0}\right\}\right).
 \tag{10}
$$

For the first estimate put $v=[l,r^2,d]$. Before applying the smooth weight the Dirichlet series is exactly
$$
 \sum_{r,d}\mu(r)a_d v^{-s'}
       \big(\log(v/d)\zeta(s')-\zeta'(s')\big).
$$
Invert the smooth block weight and move to $\Re s'=1/2+\delta$. The residue at one and its derivative contributions are negligible by rapid Mellin decay at height $\asymp T$. The transform of the block weight costs $\ll_{j,N} X^\delta(1+|\Im s'-Ts|)^{-N}$. RH and Cauchy's formula bound $\zeta,\zeta'$ by a subpower on the line at polynomial heights, with polynomial growth absorbed by the tails. Apply the elementary Dirichlet polynomial mean square to each of the two polynomials of length $\ll L_1DR_0^2$ after shifting the ordinate. In normalized height measure it costs $O(1+L_1DR_0^2\log T/T)$ times the squared coefficient mass. This follows directly by integrating the cross terms and summing $1/|v-v'|$ after $2|ab|\le |a|^2+|b|^2$. For each $v$ the multiplicity is divisor bounded. Summing the masses over $l$ costs at most
$$
 T^\epsilon\sum_{l\asymp L_1,r\asymp R_0,d\le D}1/[l,r^2,d]\ll T^{2\epsilon}/R_0
$$
by summing over $d$ then $l$ with $\sum_{n\le N}(n,m)/n\le\tau(m)(1+\log N)$. This proves the first bound by Minkowski. The diagonal is $\ll T^\epsilon/R_0$ just by counting multiples of $[l,r^2]$ and using divisor bounds.

Independently, the same mean square on the original coefficients, indexed by multiples $n=lk$ of $l$, has length $O(X/L_1)$ in $k$. It costs $\ll T^\epsilon(1+X/(L_1T))/R_0$. This proves (10) since $X/T\ll H_0$. The second term in (10) is $\ll (H_0D/T)^{1/2}$, a fixed power saving. These arguments also bound the absolute weighted norm in (3), since outside the comparable heights the rapidly decreasing weight beats the trivial polynomial bounds.

Summing dyadic norms gives $\mathcal E\ll T^\epsilon/Z$ for $r>Z$ and $\ll T^\epsilon$ for the complete or truncated rows. For the $\Lambda$ part of $F$, any $r>1$ or $l>1$ restricts it to proper powers because $r^2\mid n$ excludes primes when $r>1$ and $l<n$. Its squared mass aggregated over $l$ is $\ll T^\epsilon/\sqrt X$ and the ordinary mean square costs at most a further $O(T^\epsilon(1+X/T))$. For $l=r=1$ use Mellin inversion with $-\zeta'/\zeta$ on the same shifted line under RH. This proves the required bounds also for $F$.

Finally $M_\infty(n)=\sum_{r^2\mid n}\mu(r)=\mu(n)^2$. For either bilinear expression, denote the two full rows by $f_\infty,h_\infty$ and the truncated rows by $f_Z,h_Z$. The exact change is the sum of the pairings of $(f_\infty-f_Z,h_\infty)$ and $(f_Z,h_\infty-h_Z)$. Apply Cauchy over $l$ and height in (3) and separately on the diagonal, using (10). The total error is $\ll T^\epsilon Z^{-1/2}$. The Perron integrals and dyadic summations cost only subpowers. Thus the full and deleted sums can both use the exact squarefree restriction. On this coprime locus $\mu(d)=\mu(m)\mu(a)$ and $\mu(e)=\mu(n)\mu(b)$, so the coefficient is $\mu(mn)\mu(a)\mu(b)$. Off it $\mu(mn)=0$. This proves (2).

## 7. Remaining estimate and verification scope

For $m<n$ and $k=mn$, the shift bound implies $(n-m)^2+1<2(m+n)$ for all sufficiently large $T$, uniformly on the band. Indeed $H^2/X\ll X T^{-2+2t}=o(1)$. Hence
$$
 (m+n-1)^2<4k<(m+n)^2.
$$
Thus $s_k=\lceil2\sqrt{k}\rceil=m+n$ and $h_k=\sqrt{s_k^2-4k}=n-m$. There is at most one such ordered factorization with the smaller index first. For each integer $k$ define $b_{T,j}(k)=0$ unless these formulas produce positive integers $m=(s_k-h_k)/2<n=(s_k+h_k)/2$ in the support. In that case set
$$
 b_{T,j}(k)=2W_J(m,n) C_{\mathcal D^c}(m,n).
$$
Symmetry of the kernel and the region accounts for the factor two. Equation (2) now gives an equivalent single Möbius problem,
$$
 \boxed{\displaystyle
 \limsup_{T\to\infty}\sum_k \mu(k)b_{T,j}(k)\le C e^{-\pi j/2}.}
$$
The weight includes a perfect-square condition and a signed complementary divisor sum. The RH estimate (4) for smooth intervals gives no such bound with this weight. A saving for the deleted region as $T$ grows at fixed $j$ gives no decay in $j$ for what remains. In particular this argument proves neither (A) nor GUE.

[The Lean transform module](Analysis/ParetoStep.lean) verifies the step integral on the logarithmic axis and the separation and norm estimate for an integrable inverse density. [The arithmetic module](Analysis/MobiusPairRegion.lean) verifies the exact finite partition, lcm implication, squarefree coefficient change, uniqueness, exponent certificates and the limitation at $9/8$. Its comparison theorem takes two error bounds as hypotheses. The analytic estimates in this note, including the application of the external trilinear theorem, are paper arguments. See the [catalog supplement](THEOREM_CATALOG_PARETO_MELLIN_20261226.md).

## 8. A further cut depending on the size of the indices

There is an additional use of inverse Mellin in (3). It removes the part where the divisor product is appreciably smaller than the indices. The cancellation here is in the common divisor $l$ itself. The following refinement is a paper argument.

Fix a smooth dyadic partition of unity $\sum_X\phi(m/X)=1$ supported in $1/2\le m/X\le2$. In (1) and (2) replace the coefficient $B_{\mathcal D^c}$ or $C_{\mathcal D^c}$ by
$$
 \sum_X \frac{\phi(m/X)+\phi(n/X)}2
 \begin{cases}
 B_{\mathcal D^c\cap\{de>XT^{-1/1000}\}}(m,n)&\text{in (1)},\\
 C_{\mathcal D^c\cap\{de>XT^{-1/1000}\}}(m,n)&\text{in (2)}.
 \end{cases} \tag{11}
$$
The respective errors in (1) and (2) are unchanged. In particular on the remaining support the complementary product $ab=mn/(de)$ is $\ll XT^{1/1000}$ on this block. The factor two in §7 still applies since (11) is symmetric.

### 8.1. Split according to the common divisor

By symmetry fix the localization on $m$. It suffices to estimate the additional deletion inside $\mathcal D^c$. On each original block $d\asymp D,e\asymp E'$ meeting the deletion we have
$$
 DE'\le XT^{-1/1000},\qquad
 \max(D,E')\ll T^{5/4-1/1000-u}=T^{0.7494}.
$$
The cut at $XT^{-1/1000}$ and the three old inequalities can all be separated as in §3 by subtracting their intersection when necessary. For (2) we can first work with the small square masks. Indeed the proof of (10) is unchanged for $D\ll T^{0.7494}$, since $(H_0D/T)^{1/2}\ll T^{-1/4000}$, still smaller than $1/Z$. Thus passage to complete masks for this deletion costs $O(T^\epsilon/\sqrt Z)$. For (1) simply set $r=s=1$.

Take $l\asymp L_1$ in (3), with $l$ squarefree, and now use $b_0=(d,l), f_0=(e,l)$. Write $d=b_0 d', e=f_0 e'$. The row square divisors remain $r^2,s^2$ with $r,s\le Z$. Split at $B_0=L_1T^{-1/2000}$.

If $b_0 f_0>B_0$, the modulus of (5) is at most
$$
 l\,de\,r^2s^2/(b_0 f_0) \ll X T^{-1/1000+1/2000+4/40000}.
$$
Even after multiplying by $T^{2t}/X$ this tends to zero. Thus every nonzero dual mode is negligible by the integration by parts in §4. For the zero mode fix $l,b_0,f_0,r,s$. The folded gcd $b=([d,r^2],l)$ equals $[b_0,(r^2,l)]$, and similarly on the second row. In the proof of (6) the added requirements $b_0\mid d$ and $(d,l/b_0)=1$ merely enlarge the required multiple and the excluded set of primes. The same row bounds apply. The extra summations at a fixed shift are divisor bounded. This part is therefore covered by the zero-mode estimate of §3.

### 8.2. Mertens cancellation in the remaining common divisors

Suppose $b_0 f_0\le B_0$. Fix $\rho=(l,r^2)$ and $\sigma=(l,s^2)$. For squarefree $l$ these are divisors of the radicals of $r,s$. Put $m=lM,n=lN$. The conditions on the first row become
$$
 d'\mid M,\quad R'=r^2/\rho\mid M,\quad (d',l)=1,
$$
where the last condition uses squarefreeness of $d$ on the support of $\mu(d)$. The second row is identical with $e',S'=s^2/\sigma$. Open the two coprimalities by $i\mid d',i\mid l$ and $j'\mid e',j'\mid l$ with coefficients $\mu(i),\mu(j')$. Then the exact restrictions left on $l$ are
$$
 v=[b_0,f_0,\rho,\sigma,i,j']\mid l,\quad
 (l,(\operatorname{rad}r/\rho)(\operatorname{rad}s/\sigma))=1
$$
together with the interval and squarefreeness. Here the radical is the product of distinct prime factors. Row divisibilities have become independent of $l$.

To separate the weights, insert fixed smooth cutoffs on $M,N\asymp X/L_1$ equal to one on the support of the original weights and $J$. Insert also a fixed smooth cutoff on $n/X$ equal to one on that support. Invert the two smooth weights in $\log(m/X)$ and $\log(n/X)$ by Fourier inversion. Their transforms are uniformly Schwartz for fixed $j$. Each frequency contributes a power of $l/L_1$ and a separate power of $M/(X/L_1)$ or $N/(X/L_1)$. Split $\log(m/d)=\log(l/b_0)+\log(M/d')$, and likewise on the other side. The oscillatory kernel is unchanged since $m/n=M/N$. Its height representation in (3) now uses the two indices $M,N$, with their diagonal subtracted. The $1/\sqrt{mn}$ weight supplies $1/l$. Truncate the two smooth Fourier variables at $\sqrt T$, with negligible error by rapid decay. At fixed frequencies the common divisor sum thus costs
$$
 \left|\sum_{l\asymp L_1,\ v\mid l}^{*}
       \frac{\mu(l)}l(l/L_1)^{i\tau} P_2(\log l)\right|
 \ll T^\epsilon (L_1v)^{-1/2} \tag{12}
$$
by (4), where the star imposes the displayed prime exclusions and $P_2$ is a polynomial of degree at most two with polylogarithmic coefficients.

The two remaining row polynomials at heights $|y|\asymp T$ are bounded by $T^\epsilon/\sqrt i$ and $T^\epsilon/\sqrt{j'}$. To justify the first bound, for $\nu=0,1$ consider the $M$ row with coefficient $\mu(b_0d')$ times the separated divisor twist, divisibilities $d'\mid M,\ R'\mid M,\ i\mid d'$, and logarithm $\log^\nu(M/d')$. Before the smooth cutoff in $M$, each $d'$ gives the Dirichlet series factor
$$
 [d',R']^{-w}
 \begin{cases}
 \zeta(w)&\nu=0,\\
 \log([d',R']/d')\zeta(w)-\zeta'(w)&\nu=1 .
 \end{cases}
$$
As in §6.2 move the smooth Mellin integral to $\Re w=1/2+\delta$. The pole is negligible at the stated heights. Split by $a=(d',R')$. The ratio $[d',R']/d'=R'/a$ is constant on this part. Requiring that gcd is equivalent to $a\mid d'$ and $(d'/a,R'/a)=1$. With $\mu(b_0d')\ne0$ we may discard nonsquarefree $a$ and $(a,b_0)>1$. For the other $a$, write $d'=a d''$ and apply (4) by partial summation to $d''$, with required multiple $i/(i,a)$ and coprimality to each of $a,b_0,R'/a$. Including $a^{-1/2}$ this costs $\ll T^\epsilon/\sqrt{[i,a]}$. Summing over $a\mid R'$ proves the asserted bound. All imaginary powers are of polynomial height after truncation of the rapidly decaying transforms. The shift by the smooth Fourier variables is $O(\sqrt T)$ and does not move the height out of the comparable range. The diagonal $M=N$ separately costs $\ll T^\epsilon/[i,j']$ by counting multiples, which is at most $T^\epsilon/\sqrt{ij'}$.

Finally put $v_0=[b_0,f_0,\rho,\sigma]$. Grouping by $v=[v_0,i,j']\ll L_1$ gives
$$
 \sum_{i,j'}(ij'v)^{-1/2}
 \ll T^\epsilon\sum_{v_0\mid v,\ v\ll L_1}\sqrt{v_0}/v
 \ll T^{2\epsilon}/\sqrt{v_0},
$$
since $ij'\ge v/v_0$ and each $v$ has at most $\tau(v)$ choices per index. Also
$\sum_{b_0 f_0\le B_0}[b_0,f_0]^{-1/2}\ll T^\epsilon\sqrt{B_0}$ by grouping by the lcm. Combining this with (12), summing $r,s\le Z$ and absorbing the choices of $\rho,\sigma$ gives
$$
 \ll T^\epsilon Z^2\sqrt{B_0/L_1}=T^{-1/5000+\epsilon}.
$$
This proves (11). The block $d,e\asymp T^{9/16}$ at $X=T^{9/8}$ remains inside the unresolved range.
