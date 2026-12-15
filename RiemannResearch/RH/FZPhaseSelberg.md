# A phase-local Selberg estimate for zeta zeros

**Research note for independent review.** The argument below is a paper proof. The accompanying [Lean module](../Analysis/FZPhaseSelberg.lean) proves the finite layer cake and the implications connecting the phase bound, the annular comparison and local mass. Its analytic premise is explicit. Sections 2 through 6 supply the proposed analytic proof of that premise.

## 1. Statement and scope

Fix $\alpha>0$ and $W>0$. Count every nontrivial zero $\rho=\beta+i\gamma$ with analytic multiplicity. Write $L=\log T$, $d_\rho=|\beta-1/2|$, and let $\|x\|$ denote distance to the nearest integer. For any real $z$ set
$$
\begin{aligned}
\mathcal A_z &=\{\rho:0<\gamma\le T,\ L\|\alpha\gamma-z\|\le W\},\\
M_z &=\#\mathcal A_z,\qquad
N_z(s)=\#\{\rho\in\mathcal A_z:Ld_\rho>s\}.
\end{aligned}
$$

**Theorem.** For every fixed $0<b<1$, uniformly in $z$ and $s\ge0$,
$$
 M_z\ll_{\alpha,W}T,\qquad N_z(s)\ll_{\alpha,W,b}T e^{-bs}. \tag{1}
$$
Consequently for each fixed $0\le c<1$,
$$
 \sup_z\sum_{\rho\in\mathcal A_z}e^{cLd_\rho}\ll_{\alpha,W,c} T.
 \tag{2}
$$
Constants can deteriorate as the exponent approaches one. There is no restriction on spacings, common ordinates or multiplicities.

The proof starts with a discrete mollified second moment on a vertical arithmetic progression. A gap in the Dirichlet coefficients of the product minus one turns that moment into exponential decay to the right of the critical line. For each lattice point and horizontal strip we move the Jensen center until the product is bounded away from zero. The number of centers requiring a long move decreases exponentially. This handles large clusters without assigning a minimum spacing.

**Relation to the literature.** Li and Radziwiłł [1, Theorem 3 and Section 6] compare a discrete mollified second moment to a continuous one. Gonçalves, Kerr, Klurman and Vedana [2, Propositions 5 and 7] analyze the related rational frequency sums. We need only a bound of order the height, with a constant independent of the translation. We give the details because a fixed-translation asymptotic by itself does not justify a supremum over translations depending on height. The repository's [earlier proposal](FZEndpointEstimates.md) uses a flat taper and a local reproducing kernel for a small tilt. The argument below uses interpolation of the entire sampled vector and counts separate horizontal strips to reach every fixed exponent below one.

## 2. The uniform arithmetic input

Fix a step $h>0$, a real scale $Y$ tending to infinity, $\ell=\log Y$ and $0<\theta<1/2$. Put $X=Y^\theta$ and
$$
 B_X(s)=\sum_{n\le X} b_X(n)n^{-s},\qquad
 b_X(n)=\mu(n)\frac{\log(X/n)}{\log X}.
$$
We prove
$$
 \sup_{v\in\mathbb R}
 \sum_{Y/2\le hj+v\le 3Y}
 |(\zeta B_X)(1/2+i(hj+v))|^2\ll_{h,\theta}Y,\qquad j\in\mathbb Z.
 \tag{3}
$$
We abbreviate $\zeta(s)B_X(s)$ as $(\zeta B_X)(s)$. Take $0\le\psi\in C_c^\infty((1/4,4))$ with $\psi\ge1$ on $[1/2,3]$. Majorize by inserting $\psi(t/Y)$ and summing over all $t=hj+v$. The cutoff is in the physical height.

Choose $\eta>0$ small enough that $1/2+\theta+3\eta<1$. We use the smooth approximate functional equation of [1, Lemma 3 in the arXiv version] in the weaker form
$$
 |\zeta(1/2+it)|^2=
 2\sum_{mn\le Y^{1+\eta}}\frac{(m/n)^{it}}{\sqrt{mn}}
 V(2\pi mn/t)+O_\eta(Y^{-1/2+\eta}),\qquad t\asymp Y,
 \tag{4}
$$
where
$$
 V(x)=\frac1{2\pi i}\int_{\Re w=2}x^{-w}e^{w^2}\frac{dw}{w}.
$$
The weight and each fixed logarithmic derivative are bounded, with rapid decay at infinity. The truncation at $Y^{1+\eta}$ costs an arbitrary negative power of $Y$. The error in (4) costs $O_{h,\theta}(Y^{1/2+\theta+\eta})$ in (3), since $|B_X(1/2+it)|^2\ll X$.

For completeness, (4) follows by integrating the product of the two completed zeta factors at $1/2\pm it+w$, normalized by the gamma factors at $w=0$, against $e^{w^2}/w$. Shifting from $\Re w=2$ to $-2$ and using the functional equation doubles the initial integral. The extra residues from the completed poles are exponentially small. On $\Re w=\eta$ the normalized gamma ratio, including the power of $\pi$, is $(t/(2\pi))^w(1+O((1+|w|)^2/Y))$ for $|\Im w|\le\log Y$ by Stirling's formula. The complementary tail is negligible by Gaussian decay and Stirling's bounds. The convexity bound $|\zeta(1/2+\eta+i\tau)|\ll_\eta Y^{1/4}$ for $|\tau|\asymp Y$ makes the replacement cost $O_\eta(Y^{-1/2+\eta})$. Return to the line of absolute convergence and expand. The crossed zeta poles again have negligible residues.

Expand $|B_X|^2$ using the phase $(k/l)^{it}$, so the total ratio is $mk/(nl)$. For
$f_{mn}(t)=\psi(t/Y)V(2\pi mn/t)$, extended by zero, and $\widehat f(u)=\int f(t)e^{-2\pi iut}\,dt$, Poisson gives
$$
 \sum_j f_{mn}(hj+v)e^{i(hj+v)\log(mk/(nl))}
 =\frac1h\sum_{q\in\mathbb Z}e^{2\pi iqv/h}
 \widehat f_{mn}\!\left(\frac qh-\frac{\log(mk/(nl))}{2\pi}\right).
 \tag{5}
$$
This is the only dependence on $v$ in the main sum. Uniformly in $m,n$ one has $|\widehat f_{mn}(u)|\ll_A Y(1+Y|u|)^{-A}$ by integration by parts. Retain only
$$
 |\log(mk/(nl))-2\pi q/h|\le Y^{-1+\eta}.
 \tag{6}
$$
Indeed, for each quadruple the discarded $q$ cost $O_{A,h}(Y^{1-A\eta})$ by spacing on the frequency lattice. There are polynomially many quadruples, so choose $A$ large.

Reduce $mk/(nl)=r/s$ to lowest terms and put $mk=rd$, $nl=sd$. For each retained triple $(q,r,s)$ the restriction (6) is independent of $d,k,l$. Its contribution, up to the common factor $2/h$ and a unit complex number, is
$$
 \frac1{\sqrt{rs}}\int \psi(t/Y)e^{it(\log(r/s)-2\pi q/h)}
 F_{r,s}(t)\,dt,
$$
where
$$
 F_{r,s}(t)=\sum_{d\ge1}\frac1d
 \sum_{\substack{k,l\le X\\k\mid rd,\ l\mid sd}}
 b_X(k)b_X(l)\,V\!\left(\frac{2\pi rsd^2}{tkl}\right).
 \tag{7}
$$
Here we have restored the tail $mn>Y^{1+\eta}$ only for the finite list of retained triples. Its total cost is negligible by rapid decay, since a given quadruple has at most one $q$ satisfying (6). Each retained triple satisfies $rs\le Y^{1+2\theta+\eta}$ and $|q|\ll_h\log Y$.

## 3. Bounding the rational sums and finishing (3)

We prove, including $r=s=1$, that for every $\epsilon>0$,
$$
 |F_{r,s}(t)|\ll_{\theta,\eta,\epsilon}(rs)^\epsilon\qquad(t\asymp Y).
 \tag{8}
$$
A logarithmic saving for $rs>1$, of the kind studied in [2, Proposition 7], is unnecessary. We give an elementary argument for (8).

Write $g=(rl,sk)$. Coprimality of $r,s$ gives
$[k/(k,r),l/(l,s)]=kl/g$, where brackets denote least common multiple. This follows prime by prime, or by observing that $\gcd(rl,sk)$ divides $kl$ and the conditions on $d$ are $kl\mid rld$ and $kl\mid skd$. Thus (7) equals
$$
 \sum_{k,l\le X} b_X(k)b_X(l)\frac{g}{kl}
 H\!\left(\frac{tg^2}{2\pi rskl}\right),\qquad
 H(x)=\sum_{a\ge1}\frac1a V(a^2/x).
 \tag{9}
$$
The Mellin integral for $H$ has integrand $x^w e^{w^2}\zeta(1+2w)/w$. Moving the contour past zero gives
$H(x)=\tfrac12\log x+\gamma_E+O_A(x^{-A})$ for $x\ge1$, with $\gamma_E$ Euler's constant. For $0<x<1$, $H(x)\ll_A x^A$.

Set $Q=\operatorname{rad}(rs)$. Both $k,l$ are squarefree on the support. Write $k=u m$, $l=v n$ with $u,v\mid Q$ and $(mn,Q)=1$. Then
$$
 g=g_0\cdot(m,n),\qquad g_0=(rv,su)=(s,v)(r,u),\qquad g_0/(uv)\le1 .
$$
The sum of $g/(kl)$ over these $k,l$ is $\ll \tau(Q)^2(1+\log X)^3$, by expanding $(m,n)=\sum_{d\mid m,\,d\mid n}\varphi(d)$. Since $g^2\le rskl$, the weight in (9) is $O(1+\log Y)$ in absolute value. When $rs>Y^\eta$, the divisor bound and absorption of logarithms prove (8).

For $rs\le Y^\eta$, the argument of $H$ is $\gg Y^{1-2\theta-\eta}$. We may use its expansion with total error $O(Y^{-2})$. For fixed $u,v\mid Q$ with $u,v\le X$, put $U=X/u$, $V_0=X/v$ and
$\rho_U(m)=\mu(m)\log(U/m)\mathbf1_{m\le U}$. After removing the factor $\mu(u)\mu(v)g_0/(uv\log^2 X)$, the sum to bound is
$$
 \sum_{(mn,Q)=1}
 \frac{\rho_U(m)\rho_{V_0}(n)}{mn}(m,n)
 \left(C+\log(m,n)-\tfrac12\log m-\tfrac12\log n\right),
 \tag{10}
$$
where $C=\tfrac12\log(tg_0^2/(2\pi rsuv))+\gamma_E=O_\theta(\log X)$.

**Elementary cancellation.** Write $P(q)=\prod_{p\mid q}(1-1/p)^{-1}$. For every $Z\ge1$,
$$
 A_q(Z)=\sum_{\substack{n\le Z\\(n,q)=1}}
 \frac{\mu(n)}n\log(Z/n)\ll P(q),\qquad
 \sum_{\substack{n\le Z\\(n,q)=1}}\frac{\mu(n)}n\log(Z/n)\log n
 \ll P(q)\log Z .
 \tag{11}
$$
Use $\sum_{n\le Z}\mu(n)\lfloor Z/n\rfloor=1$ to obtain $|\sum_{n\le Z}\mu(n)/n|\le2$. For the harmonic sums $H_j=\sum_{a\le j}1/a$ divisor inversion gives $\sum_{n\le Z}\mu(n)H_{\lfloor Z/n\rfloor}/n=1$. Substituting $H_{\lfloor Z/n\rfloor}=\log(Z/n)+\gamma_E+O(n/Z)$ now yields $A_1(Z)=O(1)$. Convolving $\mu$ with the indicator of the integers supported on primes dividing $q$ gives $\mu(n)\mathbf1_{(n,q)=1}$. The reciprocal sum of that indicator is $P(q)$. The second estimate follows by expressing the sum as
$$
 \log Z\, A_q(Z)-2\int_1^Z A_q(t)\,dt/t .
$$

For $j=0,1$, $1\le U\le X$, it follows that
$$
 \left|\sum_{\substack{d\mid m\\(m,Q)=1}}
 \frac{\rho_U(m)}m(\log m)^j\right|
 \ll\frac{P(d)P(Q)}d(1+\log X)^j .
 \tag{12}
$$
The sum vanishes unless $d\le U$, $d$ is squarefree and $(d,Q)=1$. Otherwise put $m=da$ and apply (11) with $q=dQ$, $Z=U/d$.

In (10) expand the gcd by $\varphi$ as above. For $D\log D$, where $D=(m,n)$, use $D\log D=\sum_{d\mid D}a(d)$ with $a(d)=\sum_{e\mid d}\mu(d/e)e\log e$. For squarefree $d$,
$a(d)=\varphi(d)\sum_{p\mid d}p\log p/(p-1)\le2d\log d$, by differentiating $\prod_{p\mid d}(p^w-1)$ at one. Only squarefree $d$ occur. Also
$$
 \sum_{d\le X}\frac{P(d)^2}{d}\ll 1+\log X,
$$
since $P(d)^2=\prod_{p\mid d}(1+u_p)$ with $u_p=(1-1/p)^{-2}-1\ll1/p$ and $\prod_p(1+u_p/p)<\infty$. Expanding the product and summing multiples gives the displayed bound. Applying (12) twice now bounds (10) by
$O(P(Q)^2(1+\log X)^2)$. Restore the factor $1/\log^2 X$ and sum over $u,v$. The result is $O(\tau(Q)^2 P(Q)^2)\ll_\epsilon (rs)^\epsilon$, proving (8).

**Summation over ratios.** Put $R=e^{2\pi q/h}$ and group by dyadic $D\le\sqrt{rs}<2D$. In (6) the fractions $r/s$ lie in an interval of length $O(RY^{-1+\eta})$ and have $s\ll D/\sqrt R$. Distinct reduced fractions here differ by $\gg R/D^2$. Hence there are $O(1+D^2Y^{-1+\eta})$ possibilities. The contribution is
$$
 \ll YD^{-1+2\epsilon}(1+D^2Y^{-1+\eta}).
$$
We have $D\gg e^{\pi |q|/h}$, since $r,s\ge1$, and $D\le Y^{1/2+\theta+\eta/2}$. For $0<\epsilon<1/2$ the first terms sum to $O_h(Y)$ by two geometric sums. The second terms cost at most
$$
 O_h\!\left((1+\log Y)Y^{\eta+(1/2+\theta+\eta/2)(1+2\epsilon)}\right)=o(Y)
$$
for sufficiently small $\epsilon$. This proves (3), including the zero frequency and every exact resonance. No Diophantine condition on $h$ was used.

## 4. From a critical-line square to horizontal decay

Fix $b<1$ positive. Choose $b/2<\lambda<\theta<1/2$. Form the flat taper
$$
 M(s)=\frac{\theta B_{Y^\theta}(s)-\lambda B_{Y^\lambda}(s)}
                  {\theta-\lambda},\qquad
 F(s)=\zeta(s)M(s),\qquad E(s)=F(s)-1 .
$$
Its coefficients are $\mu(n)$ through $Y^\lambda$, and have absolute value at most one everywhere. Consequently on $\Re s>1$,
$$
 E(s)=\sum_{n>Y^\lambda}a_n n^{-s},\qquad |a_n|\le\tau(n).
 \tag{13}
$$
The constant term cancels, and the remaining small coefficients vanish by $\sum_{m\mid n}\mu(m)=0$ for $n>1$. This is the arithmetic reason for using two lengths.

Put $t_j=hj+v$ and $J=\{j:Y-1\le t_j\le 2Y+1\}$. Write
$$
 E_j(w)=E(1/2+it_j+w/\ell),\qquad G_j(w)=1+E_j(w).
$$
There exist $a>b$ and $C>0$ such that, uniformly for $|y|\le5\ell$,
$$
 \sum_{j\in J}|E_j(x+iy)|^2\ll Y
 \begin{cases}
 e^{-a x} & 0\le x\le 8\ell,\\
 e^{C|x|} & -4\ell\le x\le0 .
 \end{cases}
 \tag{14}
$$

**Proof.** Choose $B\ge10$ so large that
$a=2\lambda(B-2)/(B-1/2)>b$. The slack in $B-2$ lets us use even $\tau(n)\le n$ in (13). Use an unscaled complex variable $u$ and the finite vector with components
$$
 H_j(u)=e^{u^2}\frac{s_j(u)-1}{s_j(u)+5} E(s_j(u)),
 \qquad s_j(u)=1/2+it_j+u.
$$
On $-4\le\Re u\le B-1/2$ the rational factor cancels the pole and its denominator has real part at least $3/2$. The vector is holomorphic and bounded there. Indeed the regularized zeta function has polynomial growth in this fixed strip by the functional equation and standard vertical-strip bounds. The mollifier has a trivial polynomial bound in $Y$. The Gaussian absorbs all growth as $|\Im u|\to\infty$.

On $\Re u=0$, $\|H(u)\|_2^2\ll Y$ uniformly. For $|\Im u|\le Y/4$ all the translated heights lie in $[Y/2,3Y]$ for large $Y$, so (3) applies twice to the same translated lattice. The term one costs $O(\#J)=O_h(Y)$. For $|\Im u|>Y/4$ the Gaussian beats the polynomial bounds, even when a translated ordinate is small. On $\Re u=B-1/2$ equation (13) bounds each error by $O_B(Y^{-\lambda(B-2)})$, hence the squared norm by $O_B(Y^{1-2\lambda(B-2)})$. On $\Re u=-4$ it is $O_B(Y^{1+D})$ for some fixed $D>0$.

Apply Hadamard's three-lines theorem to scalar products with unit vectors on each of the two strips, and take the supremum over these vectors. At $\Re u=x/\ell$ the corresponding squared-norm bounds are $O(Y e^{-ax})$ and $O(Y e^{D|x|/4})$. For $u=(x+iy)/\ell$ in (14), $|\Im u|\le5$ and $t_j\asymp Y$, so the multipliers are bounded away from zero. This proves (14). The lattice offset in (3) had to be uniform to permit this boundary argument.

## 5. Jensen centers chosen separately for each node

Take $h=1/\alpha$, $v=z/\alpha$ and $H=W/\alpha$. In $Y<\gamma\le2Y$, a zero satisfying $\ell\|\alpha\gamma-z\|\le W$ lies within $H/\ell$ of a point $t_j$ with $j\in J$ for large $Y$. We first count the right half including the line. For $0\le k\le\lfloor\ell/2\rfloor$, let $n_{jk}$ count zeta zeros with
$$
 k\le\ell(\beta-1/2)\le k+1,\qquad
 |\ell(\gamma-t_j)|\le H .
$$
We claim
$$
 \sum_{j\in J}n_{jk}\ll Y e^{-ak}.
 \tag{15}
$$
The closed edges can cause overcounting, which is harmless. The following proof uses no separation.

For each $j$ choose the first integer $r\ge0$ such that $|E_j(k+r)|\le1/2$. Such an $r$ exists by $r=\lceil2\ell\rceil$, since at real part at least $5/2$, (13) gives $O(Y^{-\lambda/2})$. Call the set of indices with this first success $J_r$ and write $m_r=\#J_r$. For $r\ge1$, failure at $r-1$ and (14) give
$$
 m_r\le4\sum_{j\in J}|E_j(k+r-1)|^2\ll Y e^{-a(k+r)} .
 \tag{16}
$$

Let $D_r=r+1+H$. The rectangle for $n_{jk}$ lies in the closed disk of radius $D_r$ centered at $k+r$. The outer disk of radius $2D_r$ lies within the range in (14) for sufficiently large $Y$ depending on $H$. Indeed its real extremes are $k-r-2(1+H)$ and $k+3r+2(1+H)$, and $2D_r\le5\ell$. The physical imaginary parts stay within $5$ of $t_j$, avoiding the zeta pole. All the zeta zeros in the disk are zeros of $G_j$ with at least their original multiplicity.

Write $\langle\cdot\rangle_r$ for the normalized circular average on this outer circle. For $j\in J_r$, Jensen gives
$$
 n_{jk}\log 2
 \le \langle\log|G_j|\rangle_r-\log|G_j(k+r)|.
 \tag{17}
$$
The center value has modulus at least $1/2$. Isolated zeros on the outer circle are allowed by the integrable logarithm form of Jensen, or by the continuous circle-mean formula with zero boundary weights. Put $Q_{jr}=\langle |E_j|^2\rangle_r$. By (14), for some $C_1$,
$$
 \sum_{j\in J} Q_{jr}\ll Y e^{-ak+C_1(r+1)} .
 \tag{18}
$$
For a point with real coordinate $x\ge0$ use $x\ge k-r-2(1+H)$. For $x<0$ one has $k+|x|\le r+2(1+H)$, which gives the same bound after increasing $C_1$.

**Centers with $r=0$.** The global upper estimate
$\log|1+u|\le\Re u+|u|^2/2$ follows from $\log v\le v-1$. For $|u|\le1/2$ the power series gives $\log|1+u|\ge\Re u-|u|^2$. The two linear terms cancel in (17) by harmonicity of $\Re E_j$. Therefore
$$
 n_{jk}\log 2\le Q_{j0}/2+|E_j(k)|^2 .
$$
Summing (14) and (18) gives $O(Y e^{-ak})$. This cancellation prevents a constant cost at every good center.

**Centers with $r\ge1$.** Now $|1+u|^2\le2(1+|u|^2)$ and the center lower bound give
$$
 n_{jk}\log 2\le\tfrac32\log 2+\tfrac12\log(1+Q_{jr})
$$
by concavity. An exponential weight removes the growth of $Q_{jr}$. For $x,t\ge0$,
$$
 \log(1+x)\le t+e^{-t}x,
$$
since $\log(e^{-t}(1+x))\le e^{-t}(1+x)-1$. Set $p_j=n_{jk}\log(2)/2$. Then $p_j\le 1+\log(1+Q_{jr})$. By (16) and (18) we can take $B_0=C_2Y e^{-ak}$ so that $m_r\le B_0 e^{-ar}$ and $\sum_{j\in J_r}Q_{jr}\le B_0e^{C_1r}$ for every $r\ge1$. With $t=(a+C_1)r$ this gives
$$
 \sum_{j\in J_r}p_j
 \le (1+t)m_r+e^{-t}\sum_{j\in J_r}Q_{jr}
 \le B_0(2+(a+C_1)r)e^{-ar}.
$$
For $q=e^{-a}$ and $D=a+C_1$, the exact finite sum is
$$
 \sum_{r=0}^{N-1}(2+Dr)q^r
 =\frac2{1-q}+\frac{Dq}{(1-q)^2}
 -\left(\frac{2+DN}{1-q}+\frac{Dq}{(1-q)^2}\right)q^N .
$$
Taking the exceptional group at zero to be empty makes this a common bound after multiplication by $B_0$. This proves (15). The [finite aggregation proof](../Analysis/FZAdaptiveJensen.lean) uses just the three displayed inputs on the group size, the square sum and the rescaled count. No lower bound on a nonempty group size is needed.

## 6. From dyadic heights to the exact global cutoff

Reflection $\rho\mapsto1-\overline\rho$ preserves the ordinate, the absolute mark and the multiplicity. Twice the right-half count is therefore an upper bound for the full count, including zeros on the line. Summing (15) over $k\ge0$ gives $O(Y)$ on $Y<\gamma\le2Y$. For a strict local threshold $u\ge0$, sum from $k=\lfloor u\rfloor$ onward to get $O(Y e^{-bu})$. This step uses $a>b$. The unweighted estimate can use a fixed $b$, say $1/2$.

Take $Y=T/2^{j+1}$ for $j\ge0$ while $Y$ exceeds the fixed starting height $Y_0$. The global arc is contained in the local arc because $\ell\le L$. The threshold $Ld_\rho>s$ becomes $\ell d_\rho>s\ell/L$. For $0\le s\le L/2$ the block cost is
$$
 Y e^{-bs\ell/L}=T e^{-bs}\,2^{-(j+1)(1-bs/L)} .
$$
The sum of the geometric factors is at most $(2^{1-b/2}-1)^{-1}$. The remaining ordinates lie in $(0,2Y_0]$ and cost $O(1)$, absorbed since $Te^{-bs}\ge T^{1-b/2}$. For $s>L/2$ the tail is empty. This proves (1) with the requested height normalization.

## 7. Exact transfers and the annular boundary

For an individual mark $x=Ld_\rho$, write $e^{cx}=1+\int_0^{L/2}c e^{cs}\mathbf1_{s<x}\,ds$. Thus
$$
 \sum_{\rho\in\mathcal A_z} e^{cLd_\rho}
 =M_z+c\int_0^{L/2} e^{cs}N_z(s)\,ds.
 \tag{19}
$$
The first term includes all line zeros. If the two constants in (1) are $K_0,K_b$, then for $0\le c<b<1$ the right side is at most
$$
 T\left[K_0+K_b\,\frac{c}{b-c}\left(1-e^{-(b-c)L/2}\right)\right].
 \tag{20}
$$
This proves (2). For example take $b=(1+c)/2$. At $b=c>0$ the corresponding integral upper bound is $K_b cTL/2$, so the strict gap matters. Conversely the weighted bound at $b$ gives (1) at the same $b$ directly by Markov's inequality. The equivalence is exact for families over the open range.

For the soft version of local mass partition into $m\le L\|\alpha\gamma-z\|<m+1$ for integers $m\ge0$. Each band is covered by two arcs of half-width $1/(2L)$ with centers $z\pm(m+1/2)/L$ modulo one. Thus (2) at width $1/2$ yields
$$
 \sup_z\sum_{0<\gamma\le T}
 \frac{e^{cLd_\rho}}{(1+L\|\alpha\gamma-z\|)^2}
 \le \frac{\pi^2}{3} C_{\alpha,1/2,c}T .
$$

For the full annular rows $A_j$, use the [outer-disk estimate](FZAnnularEquivalence.md) with
$$
 K=2+1/\alpha,\quad W=2\alpha K=4\alpha+2,\quad
 F_c=(\lfloor2K\rfloor+1)e^{c(K+1)},\quad U=T+2 .
$$
A copy in an outer disk has $|L(\beta-1/2)-n|\le K$ and $|\alpha\gamma-z-j|\le\alpha K/L$. Hence at most $\lfloor2K\rfloor+1$ horizontal indices and eventually just one vertical index are possible. The normalized two-circle weight lies in $[0,1]$. All positive ordinates up to $U$, including those above $T$, are paid at the larger tilt and width $W/\log U$ since $\log U\le2L$. In the fixed lower interval $(-1/\alpha-2,0]$ the shrinking strip eventually retains only line zeros. If $B_\alpha$ counts all zero copies in that interval in the critical strip, they cost at most $B_\alpha$ before the common factor. Consequently for every stack length $m$ and all sufficiently large $T$,
$$
 0\le\sum_j X_j(m)\le \sum_j A_j
 \le F_c\left(B_\alpha+C_{\alpha,W,c}(T+2)\right).
 \tag{21}
$$
Here $C_{\alpha,W,c}$ can be taken as $K_0+K_b c/(b-c)$ with constants for this width. This treats both cutoff edges and gives a common bound even for the empty stack.

**What the shifted product contributes.** The exact saving for an admissible stack equals
$$
 X_j(0)-X_j(m)=\min(X_j(0),S_j(m)).
$$
 An upper bound on this saving gives no upper bound on $X_j(0)$. The argument above uses a different piece of information from the product. The critical-line square estimate (3) combines with the coefficient gap (13) to give (14), including decay away from the line. Jensen then charges zeros directly, without asking for any positive lower bound on the saving. The arbitrary choice of the two taper lengths is important for the range of exponents.

**Scope of the conclusion.** Applying the existing [smoothing transfer](../Analysis/FZAnnularTransfer.lean) at any positive $c<1$ would also give star discrepancy $O_\alpha(1/\log T)$. Ford, Soundararajan and Zaharescu [3, introduction] discuss the classical discrepancy bounds and their sharper signed conjectures. The argument here supplies no sharp asymptotic constant, no uniform signed secondary term, no assertion at $b=1$ and no inference of RH.

## Parameter choices and checks

Given $0\le c<1$, one explicit choice is
$$
 b=\frac{1+c}{2},\quad \lambda=\frac{1+b}{4},\quad
 \theta=\frac{1/2+\lambda}{2},\quad
 \eta=\frac{1/2-\theta}{4},\quad\epsilon=\frac{\eta}{2}.
$$
Choose $B\ge10$ with $B>(4\lambda-b/2)/(2\lambda-b)$. Then $1/2+\theta+3\eta<1$, the exponent in the final error of Section 3 is $1-3\eta/2-7\eta^2/2<1$, and $a>b$. For $c=1/2$ this gives $b=3/4$, $\lambda=7/16$, $\theta=15/32$. With $B=12$ we have $a=35/46>3/4$, and (20) is bounded by $(K_0+2K_b)T$.

Three points are especially useful to check independently. Equation (5) keeps the phase outside the gcd sum, including for exact resonances. Equation (14) uses the same finite index set on both boundary lines and cancels every pole before interpolation. At (17) the linear term cancels only after taking the full circular average. Using the absolute value of that linear term would lose half the decay exponent.

## Sources and formal status

1. X. Li and M. Radziwiłł, [The Riemann Zeta Function on Vertical Arithmetic Progressions](https://doi.org/10.1093/imrn/rnt197), *International Mathematics Research Notices* 2015 (2), 325–354. See the [preprint](https://arxiv.org/abs/1208.2684) for Theorem 3, the smooth approximate functional equation and the Poisson method.
2. F. Gonçalves, B. Kerr, O. Klurman and G. Vedana, [The Riemann zeta function at the zeros of real-rooted trigonometric polynomials](https://arxiv.org/abs/2610.26705), preprint, October 2026. Propositions 5 and 7 and the proof using the common-divisor decomposition motivate (7)–(10).
3. K. Ford, K. Soundararajan and A. Zaharescu, [On the distribution of imaginary parts of zeros of the Riemann zeta function, II](https://doi.org/10.1007/s00208-008-0280-x), *Mathematische Annalen* 343 (2009), 487–505. [Preprint](https://arxiv.org/abs/0805.2745).

The cited publications provide the background and ingredients indicated above. The uniform conclusion (1) is a deduction proposed here. The formal statements in [FZPhaseSelberg](../Analysis/FZPhaseSelberg.lean) and [FZAdaptiveJensen](../Analysis/FZAdaptiveJensen.lean) hold independently of the proposed paper proof. In particular, the Lean theorem on the family equivalence has a genuine hypothesis on each side. The [metric result](../Analysis/FZMetricAnnular.lean) already yields (1) in Lean for Lebesgue-almost every frequency, simultaneously for every fixed width and exponent below one, via `phaseSelberg_ae`. For an individually prescribed frequency the [prescribed-frequency supplement](FZPrescribedMass.md) records a separate Lean proof of the interpolation, Jensen transfer and height assembly from uniform discrete moments. The discrete critical-line estimate remains open in Lean. The supplement also records the unconditional Fourier tail and the precise scope of the checked rational coefficient bounds.
