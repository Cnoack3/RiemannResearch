# Singleton Poisson probe and the signed Dirichlet sum

[Lean source](Analysis/UnitProbeDirichlet.lean) in
`RiemannResearch.Analysis.UnitProbe.Dirichlet`. The singleton centered
Mellin energy limit is **open**, even with RH and Dirichlet GRH as inputs.

## Formal statements

For a finite set of positive integers and real coefficients put
$P(u)=\sum_{n\in S}a_n n^{-i(u+d)}$. The intended polynomial has its
constant removed. Write $F$ for the actual singleton amplitude at the
chosen center and $b=\exp(-1/2)$.

* `poly_square` and `mean_square` give the exact pointwise and averaged
  square, including every ordered pair off the diagonal. For $T>0$ the
  averaged square is $D_T+O_T$, with $D_T=\sum_{n\in S}a_n^2$ and
  $O_T$ the signed sum over $m\ne n$.
* `pair_endpoints` evaluates the kernel at $v=\log m-\log n\ne0$ as
  $[\sin((2T+d)v)-\sin((T+d)v)]/(Tv)$, times $a_ma_n$.
* `energy_error` assumes RH. For $T>1$, if $|F-b-P|\le r\le1$
  almost everywhere on the height window, the absolute difference
  between the actual Mellin energy and $D_T+O_T$ is at most $5r$.

## Conditional research reduction

`singleton_iff_signed` assumes RH, convergence $D_T\to D$, and
vanishing essential uniform error for the centered amplitude.
The energy tends to the singleton Fredholm target $E_*$ if and only
if $O_T\to E_*-D$. No statement of this theorem identifies the actual
prime coefficients or proves asymptotics for their correlations.

The paper arguments below supply candidates for the first two analytic
estimates. They have not been formalized. The signed pair asymptotic is
also open on paper.

## 1. The statistic and the bound

Put $L=\log T$, $b=e^{-1/2}$, $\delta=2\pi/L$, and write $\xi$ for the completed entire Riemann xi function. For $y>0$ set

$$
 F_y(t)=\exp\!\left(-\frac{1}{L}\frac{\xi'}{\xi}(\tfrac12+y+i t)\right),
 \qquad E_T(q)=\frac1T\int_T^{2T}\left|{F_\delta(t+q\delta)-b}\right|^2\,d t .
$$

By Mellin Plancherel this is the repository's `mellinEnergy` for a singleton center $q$. With $P(x)=1/[\pi(1+x^2)]$, the proposed limit is

$$
 E_*=D_{\rm sine}-e^{-1},\qquad
 D_{\rm sine}=\mathbb E_{\rm sine}\exp\left(-\sum_{x\in X}P(x)\right)
$$

for the stationary unit-intensity sine process. Translation invariance removes $q$ from the reference side. On the arithmetic side RH and the symmetrically paired Hadamard expansion give $\Re(\xi'/\xi)(\tfrac12+y+i t)\ge0$, hence $|F_y|\le1$. Moving the endpoints changes $E_T$ by at most $2|q|\delta(1+b)^2/T$. We work at $q=0$.

**Theorem.** Define

$$
 M=e^{-1}\sum_{k\ge0}\frac1{k!(2k)!},\qquad
 B=e^{-1}\sum_{k\ge1}\frac{\int_0^1 x^{2k-1}e^{-4\pi x}\,d x}{k!(2k-1)!}.
$$

Then, for every fixed $q$,

$$
 B\ \le\ \liminf_{T\to\infty}E_T(q)\ \le\ \limsup_{T\to\infty}E_T(q)
 \ \le\ B+e^{-4\pi}(1-M).
$$

The endpoints are approximately $0.00233689430206$ and $0.00233843023625$.

**What remains.** Section 4 expresses the difference $E_T(q)-B$ as a nonnegative weighted Fourier tail up to $o(1)$. Section 5 gives a second, signed description in prime coefficients. Section 6 shows that dropping all off-diagonal terms in the second description would give a strictly incorrect sine target.

## 2. Analytic propagation and normalization

The identities $\xi(s)=\xi(1-s)$ and $\xi(\overline{s})=\overline{\xi(s)}$ imply that $\xi'/\xi$ is purely imaginary on the critical line away from the zeros. Thus the almost-everywhere boundary value $F_0$ has modulus one. Its values at the discrete zero set are immaterial.

Choose a real $w\in C_c^\infty(1,2)$ with $\int w^2=1$. Write

$$
 f_y(t)=T^{-1/2}w(t/T)F_y(t),\qquad
 \widehat f(\lambda)=(2\pi)^{-1/2}\int_{\mathbb R} f(t)e^{i\lambda t}\,d t .
$$

The Cauchy--Riemann equation $\partial_y F_y=-i\partial_t F_y$ gives

$$
 (\partial_y+\lambda)\widehat f_y=R_y,\qquad
 R_y=i T^{-3/2}\widehat{w'(\cdot/T)F_y},\qquad
 \left\|{R_y}\right\|_2\le \left\|{w'}\right\|_2/T. \tag{1}
$$

Boundary passage follows by dominated convergence in $L^2$. In particular $\left\|{\widehat f_0}\right\|_2=1$. For $Y=\tfrac12+1/L$ and $0\le y\le Y$, integration of (1) backwards yields

$$
 \left\|{\mathbf1_{\lambda\le L}
  (\widehat f_y-e^{(Y-y)\lambda}\widehat f_Y)}\right\|_2
 \le Y e^{YL}\left\|{w'}\right\|_2/T=O_w(T^{-1/2}).\tag{2}
$$

Above $L$, forward propagation gives

$$
 \left\|{\mathbf1_{\lambda>L}
  (\widehat f_\delta-e^{-\delta\lambda}\widehat f_0)}\right\|_2
 \le \delta\left\|{w'}\right\|_2/T .\tag{3}
$$

## 3. The low frequencies

For $\Re s>1$ put $G(s)=\exp[-(\zeta'/\zeta)(s)/L]=\sum_n a_T(n)n^{-s}$.
The prime-power expansion gives nonnegative multiplicative coefficients, with

$$
 \sum_{j\ge0}a_T(p^j)z^j=\exp\!\left(\frac{(\log p)z}{L(1-z)}\right).
 \tag{4}
$$

In particular $\sum_n a_T(n)n^{-1-1/L}=O(1)$ by the Laurent expansion at $1$.
On the right line,

$$
 f_Y(t)=T^{-1/2}v_T(t/T)\sum_{n\ge1} a_T(n)n^{-1-1/L}e^{-i t\log n}.
$$

Here $v_T(x)=w(x)\exp[-(\xi'/\xi-\zeta'/\zeta)(1+1/L+i Tx)/L]$.
The rational and gamma terms give $v_T=bw+O_{C^j}(1/L)$ for each fixed $j$ by differentiated Stirling estimates on $1\le x\le2$.

## 3.1. A coefficient measure

The squared coefficients have a useful local weak limit. Write

$$
 \mu_T=\sum_{n\ge1}\frac{a_T(n)^2}{n}\,\delta_{\log n/L},\qquad
 \mu=\delta_0+\sum_{k\ge1}\frac{x^{2k-1}\mathbf1_{x>0}\,d x}{k!(2k-1)!}.
 \tag{5}
$$

For each $s>0$, the Laplace transform of $\mu_T$ tends to $\exp(1/s^2)$.
Indeed let $v=\log p/L$ and $r=p^{-1/2-s/(2L)}$. The contribution of powers $j\ge2$ at $p$ satisfies

$$
 \sum_{j\ge2}a_T(p^j)r^j
 =\exp(vr/(1-r))-1-vr\ll v(1+v)r^2
$$

since $r\le2^{-1/2}$ and $vr\ll 1/L$. Squaring bounds their total contribution to the local squared series. Summed over $p$, it is $O(L^{-2})$. The quadratic errors in taking logarithms of the remaining factors are $O(L^{-4})$. Consequently

$$
 \log\int e^{-sx}\,d\mu_T
 =L^{-2}\sum_p(\log p)^2p^{-1-s/L}+O(L^{-2})
 =L^{-2}(\log\zeta)''(1+s/L)+O(L^{-2})\longrightarrow s^{-2}.
$$

The omitted prime powers in $(\log\zeta)''$ are absolutely bounded. Termwise integration of (5) gives the claimed transform. The continuity theorem for Laplace transforms applied to $e^{-s_0x}\mu_T$ for each $s_0>0$ gives weak convergence of these finite tilted measures. In particular the masses of bounded intervals converge if their relative boundaries in $[0,\infty)$ have zero $\mu$-mass. There is no atom at $1$.

## 3.2. Recovering the low part from the right line

Put $V_T(\lambda)=\sqrt T\,\widehat v_T(T\lambda)$. These packets have bounded $L^2$ norm and satisfy $|V_T(\lambda)|\ll_N \sqrt T(1+T|\lambda|)^{-N}$ for every fixed $N$. Equations (2) and (4) imply for $y=0,\delta$ that

$$
 \mathbf1_{\lambda\le L}\widehat f_y(\lambda)
 =\mathbf1_{\lambda\le L}
 \sum_{n\le2T}\frac{a_T(n)}{n^{1/2+y}}V_T(\lambda-\log n)+o_{L^2}(1).
 \tag{6}
$$

To see this, the centers with $n>2T$ are at distance at least $\log 2$ from the retained half-line. Their total error is rapidly decreasing by the right-line absolute sum and $e^{YL}=O(\sqrt T)$. For $n\le2T$, on $|\lambda-\log n|\le1$ the error in replacing $e^{(Y-y)\lambda}$ by $n^{Y-y}$ is at most $C n^{Y-y}|\lambda-\log n|$. The packet weighted by this last distance has norm $O(1/T)$. The summed error is $O(T^{-1/2})$ using $\sum_{n\le2T}a_T(n)n^{-1/2}\ll\sqrt T$ from the same absolute sum. Outside that neighborhood rapid decay applies again.

## 4. The exact spectral remainder

The Gram entries of the full packets $V_T(\cdot-\log n)$ are bounded by $C_N(1+T|\log(m/n)|)^{-N}$, by integration by parts against $|v_T|^2$. For $m,n\le2T$ one has $T|\log(m/n)|\ge |m-n|/2$. Thus their absolute row sums are bounded uniformly, and any subsum has squared norm at most a constant times its squared coefficient sum. Projection onto the half-line only decreases the norm.

Fix $0<c<1$. The range $T^c<n\le2T$ in (6) therefore has limiting upper squared norm at most $C\mu([c,1])$ by (5), first enlarging the endpoint to $1+\varepsilon$ and then sending $\varepsilon$ to zero. For $n\le T^c$, removing the frequency cutoff costs $o(1)$ in norm by packet decay. Here the off-diagonal row sums are $o(1)$ since $T|\log(m/n)|\ge T^{1-c}|m-n|$. The diagonal entry is $\|v_T\|_2^2\to e^{-1}$. Taking $T\to\infty$ first and then $c\uparrow1$ proves

$$
 \int_{-\infty}^L|\widehat f_0|^2\,d\lambda\to M,\qquad
 \int_{-\infty}^L|\widehat f_\delta|^2\,d\lambda\to e^{-1}+B .
 \tag{7}
$$

All the displayed limits concern full squared norms, since deleting a subsum of small norm changes a bounded squared norm by a small amount.

For the sharp window put $g_y(t)=T^{-1/2}\mathbf1_{[T,2T]}(t)F_y(t)$. The norm $\|g_y-f_y\|_2$ is at most $\|\mathbf1_{[1,2]}-w\|_2$, uniformly in $T,y$. Smooth normalized approximations therefore transfer (7) and (3), with $o(1)$ error in (3), to $g$. By Plancherel and the unimodular boundary value,

$$
 \int_L^\infty |\widehat g_0(\lambda)|^2\,d\lambda=1-M+o(1).
$$

The one-sided mean $T^{-1}\int_T^{2T}F_\delta(t)\,d t=b+o(1)$ follows by shifting right by one unit. The horizontal sides cost at most $2/T$ and the shifted integrand tends uniformly to $b$ by absolute convergence and Stirling. Expanding the centered square now gives

$$
 \boxed{\displaystyle E_T(q)=B+R_T+o(1),\qquad
 R_T=\int_L^\infty e^{-4\pi\lambda/L}|\widehat g_0(\lambda)|^2\,d\lambda.}
 \tag{8}
$$

In particular $0\le R_T\le e^{-4\pi}(1-M)+o(1)$, proving the theorem. The exact missing assertion is $R_T\to E_*-B$. The total mass of the tail is known. Its weighted mass depends on the distribution within the tail.

### No loss at infinite frequency

There is also a strict lower bound for the positive tail in (8).
Write $W=1-M$ and take $0<a<\min(2\pi,\pi W^2/2)$. At width $y=a/L$,
the Hadamard expansion under RH and subadditivity of $1-e^{-u}$ for $u\ge0$ give

$
 1-|F_{a/L}(t)|^2
 \le \sum_\gamma \left(1-\exp\left[-\frac{2a}{a^2+L^2(t-\gamma)^2}\right]\right).
$

Here each ordinate occurs with its multiplicity. For the zeros in
$[T-\sqrt T,2T+\sqrt T]$, integrate each term over the entire line.
Its integral is at most $2\sqrt{2\pi a}/L$, by dropping $a^2$ in the
denominator, substituting $u=\sqrt{2a}/|L(t-\gamma)|$ and integrating
by parts. Riemann–von Mangoldt gives $(1+o(1))TL/(2\pi)$ such zeros.
The others contribute $o(1)$ uniformly on $[T,2T]$ by summing
$O_a(L^{-2}\log(2T+j)/j^2)$ over integer distances $j\ge\sqrt T-1$.
Thus $\|g_{a/L}\|_2^2\ge 1-\sqrt{2a/\pi}-o(1)$.

The low-frequency proof for (7) works unchanged with $y=a/L$,
giving a limiting low mass at most $M$. By (3) with this width,
the integral over $\lambda>L$ of $e^{-2a\lambda/L}|\widehat g_0|^2$
has limit inferior at least $W-\sqrt{2a/\pi}$.
Since the unweighted tail mass tends to $W$, Jensen's inequality with
power $2\pi/a$ on the normalized tail yields

$
 \liminf_T R_T\ge W\left(1-\frac{\sqrt{2a/\pi}}W\right)^{2\pi/a}>0.
$

Moreover the mass above $K L$ has limit superior at most
$\sqrt{2a/\pi}/(1-e^{-2a K})$ for $K>1$. Letting $K$ grow, then
$a$ decrease to zero, proves tightness on the normalized frequency axis.
This does not identify the first moment in Section 7.

## 5. A smooth truncation that retains the long terms

Choose $\varphi\ge0$ smooth with compact support in $(0,1)$ and integral one. For $A>1$ set

$$
 W_A(x)=\int_0^1\varphi(v)\mathbf1_{x\le A+v}\,d v,\quad
 K_A(z)=\frac1z\int_0^1\varphi(v)e^{(A+v)z}\,d v .
$$

For $\sigma=\tfrac12+\delta$ define $c_{T,A}(n)=b\,a_T(n)n^{-\sigma}W_A(\log n/L)$ for $2\le n\le T^{A+1}$, zero elsewhere. The missing $n=1$ term equals $b$. Uniformly on $T\le t\le2T$ for fixed $q$,

$$
 F_\delta(t+q\delta)-b
 =\sum_{n\ge2}c_{T,A}(n)e^{-i(t+q\delta)\log n}
   +O(e^{-\pi A})+o_A(1). \tag{9}
$$

Here the constant in the first error is independent of $A$.

**Proof.** Put $s=\sigma+i(t+q\delta)$, $d=L/2+1-2\pi$ and take $T$ large. Mellin inversion and absolute convergence give

$$
 \sum_{n\ge1}a_T(n)n^{-s}W_A(\log n/L)
   =\frac1{2\pi i}\int_{\Re z=d} K_A(z)G(s+z/L)\,d z .
$$

Truncate at $|\Im z|=TL/2$ and shift to $\Re z=-\pi$. In the rectangle, all heights are comparable to $T$ and $\Re(s+z/L)\ge\tfrac12+\pi/L$. No pole or zero of $\zeta$ lies there under RH. The only residue is $G(s)$ from $z=0$. The bound on $F_y$ and the gamma and rational factors give $|G|\ll1$ throughout. On the entire initial line the absolute Euler series gives the same bound. Integration by parts yields

$$
 |K_A(z)|\le C_j |z|^{-j-1}
 \exp(A\Re z+\max(\Re z,0)).
$$

For fixed $A$, choosing $j>A+3$ makes the tails and both horizontal integrals $o_A(1)$, while the new vertical integral is $O(e^{-\pi A})$. Finally $F_\delta(t+q\delta)=bG(s)+O(1/L)$ by Stirling. This proves (9).

**Signed identity.** Write $d=q\delta$ now and set

$$
 J_{T,d}(v)=\frac{\sin((2T+d)v)-\sin((T+d)v)}{Tv},\qquad J_{T,d}(0)=1 .
$$

With $c=c_{T,A}$, $D_{T,A}=\sum_n c(n)^2$ and $O_{T,A}=\sum_{m\ne n}c(m)c(n)J_{T,d}(\log m-\log n)$ over ordered pairs, expansion and (9) give

$$
 E_T(q)=D_{T,A}+O_{T,A}+O(e^{-\pi A})+o_A(1). \tag{10}
$$

The error follows by bounding the difference of the two squared moduli using (9) and $|F_\delta-b|\le 1+b$. No positivity is imposed on the pair sum.

By (5), for each fixed $A$,

$$
 \lim_T D_{T,A}=e^{-1}\left(\int W_A(x)^2e^{-4\pi x}\,d\mu(x)-1\right)
 \ \xrightarrow[A\to\infty]{}\ D_\infty=e^{-1}\big(e^{1/(16\pi^2)}-1\big).
$$

Consequently (10) gives the equivalence

$$
 \boxed{\displaystyle E_T(q)\to E_* \iff
 \lim_{A\to\infty}\limsup_{T\to\infty}
 \left|{O_{T,A}-(E_*-D_\infty)}\right|=0 .} \tag{11}
$$

One may also take $A=A(T)$ increasing sufficiently slowly. For sufficiently large integers $j$, choose increasing cutoffs $T_j\ge j$ so that the fixed-$j$ error in (9) and the error in the diagonal limit are at most $1/j$ for every $T\ge T_j$. Use $A=j$ on $[T_j,T_{j+1})$. For any such choice the uniform approximation error tends to zero and the diagonal tends to $D_\infty$.

## 6. Why a zero off-diagonal limit cannot suffice

Put $f=-P$, $m=1-e^f$. Use $\mathcal F f(t)=\int f(x)e^{-2\pi i tx}\,d x$. The sine Laplace determinant is $\det(I-\sqrt m S\sqrt m)$ for the sine projection $S$. Exchanging the two Hilbert--Schmidt factors in its band representation gives the determinant on $[0,1]$ with subtracted kernel $\mathcal F m(x-y)$, after translating the unit band. Apply Basor--Chen [1] with symbol $m(\xi/(2\pi))$. Its complement is positive, bounded away from zero and of index zero. Here $\mathcal F f(t)=-e^{-2\pi|t|}$, so $\mathcal F m$ is integrable with exponential weights of rate below $2\pi$ by the convolution series. The log factors $f_\pm$ obtained by Fourier splitting vanish at infinity and $f_--f_+=i x/[\pi(1+x^2)]$. Since $\int f=-1$, the formula yields

$$
 D_{\rm sine}=e^{-1+1/(16\pi^2)}\det(I-HH^*),\qquad
 H(x,y)=h(x+y),\quad x>1,\ y>0 ,
$$

where the $L^2$ transform is $h=\mathcal F[\exp(i x/(\pi(1+x^2)))-1]$. The exponent correction is $\int_0^\infty t e^{-4\pi t}\,d t$. The operator maps $L^2(0,\infty)$ into $L^2(1,\infty)$. Its norm is at most $1/(2\pi)$ by the Fourier multiplier bound and $|e^{i u}-1|\le |u|$.

For $t>0$, splitting the exponential into its two one-sided factors and using convolution gives

$$
 h(t)=U(t)+\int_0^\infty U(t+r)V(r)\,d r,\qquad
 \binom{U(t)}{V(t)}=e^{-2\pi t}\sum_{j\ge0}
 \frac{t^j}{j!(j+1)!}\binom{1}{(-1)^{j+1}} .
$$

Indeed the $k$-fold convolution of the positive exponential density $e^{-2\pi t}\mathbf1_{t>0}$ is $e^{-2\pi t}t^{k-1}/(k-1)!$ on $t>0$. Both exponential series converge absolutely in the convolution algebra after the constant term is separated.

The series gives $|V|\le U$ and $U(t+r)\le U(t)e^{-(2\pi-1/2)r}$, since the logarithmic derivative of the power series in $U$ is at most $1/2$ by coefficient comparison. It follows that

$$
 \left(1-\frac1{4\pi-1}\right)U(t)\le h(t)\le
 \left(1+\frac1{4\pi-1}\right)U(t).
$$

Thus $0<\int_1^\infty(t-1)|h(t)|^2\,d t=\|H\|_{\rm HS}^2<\infty$. The positive trace-class operator $HH^*$ is nonzero with norm below one, so its Fredholm determinant lies strictly between zero and one. In particular

$$
 \boxed{\displaystyle E_*-D_\infty
 =e^{-1+1/(16\pi^2)}\big(\det(I-HH^*)-1\big)<0.}
$$

One can quantify this gap. Put $\alpha=4\pi$, $C=e^{-1+1/\alpha^2}$ and

$$
 a=\left(1-\frac1{\alpha-1}\right)^2\frac{e^{-\alpha}}{\alpha^2},
 \qquad c=\left(1+\frac1{\alpha-1}\right)^2\frac{e^{-(\alpha-1)}}{(\alpha-1)^2}.
$$

Since $e^{-2\pi t}\le U(t)\le e^{-(2\pi-1/2)t}$, the trace lies in $[a,c]$. The eigenvalue product lies between one minus the trace and the exponential of its negative. Thus

$$
 C(1-e^{-a})\le D_\infty-E_*\le Cc.
$$

The bounds are approximately $6.82\cdot10^{-9}$ and $3.10\cdot10^{-8}$. In fact $0<E_*-B<e^{-\alpha}(1-M)$. To check this, keep $k=1$ for a lower bound on $D_\infty-B$ and majorize the density in (5) by $e^x$ for an upper bound. Then

$$
 Cc<e^{-1-\alpha}(\alpha+1)/\alpha^2\le D_\infty-B\le e^{-\alpha}/(\alpha-1)
 <e^{-\alpha}(1-M),
$$

using $12<\alpha<13$ and $M\le e^{-1}\cosh 1$.

## 7. A compact moment problem

Push $|\widehat g_0(\lambda)|^2\mathbf1_{\lambda>L}\,d\lambda$ forward by
$z=e^{-4\pi\lambda/L}$. The resulting positive measure $\nu_T$ on $[0,e^{-4\pi}]$ has mass $1-M+o(1)$ and first moment $R_T$. Compactness gives subsequential limits. The repository's uniform Mellin approximation theorem [2], applied to $f(z)=\log(1+z)$ at the complex frequency $i$, puts $1+z$ in the uniform closed span of

$$
 (1+z)^{-i\gamma},\qquad \gamma>H_0
$$

for genuine positive zeta ordinates above any fixed $H_0$. Indeed, approximating $1+z$ within $\eta$ gives at most $\eta$ integration error since $\nu_T$ has mass at most one. Thus equal samples force equal first moments. The mass alone leaves many possible first moments, and the approximation does not evaluate the samples.

**Outstanding estimate.** One must prove the tail moment in (8), or equivalently the signed limit (11). No step uses a GUE hypothesis. The GRH bounds on individual Dirichlet character sums have not supplied the required estimate for pairs of long coefficients at logarithmic separation of order $1/T$.

[1] E. L. Basor and Y. Chen, [A Note on Wiener–Hopf Determinants and the Borodin–Okounkov Identity](https://arxiv.org/abs/math/0202062), (1.3)–(1.6), footnote 3.

[2] [OrdinateTailApproximation.lean](Analysis/OrdinateTailApproximation.lean), `mellinPhase_mem_tail`.
