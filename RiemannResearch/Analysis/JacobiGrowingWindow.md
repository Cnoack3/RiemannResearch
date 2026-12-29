# The Jacobi major arcs on growing Mellin windows

This paper proof extends [fixed capture](JacobiFixedCapture.md) and connects
the actual complementary energy in [JacobiMinorEnergy](JacobiMinorEnergy.lean)
to the signed quantity in [JacobiTwinSurplus](JacobiTwinSurplus.lean).
Strict positivity of that quantity along a subsequence remains open.

## Statement

Use [JacobiMellinArcs](JacobiMellinArcs.lean) with $R_X$ satisfying
`Recovered X (R X)` eventually. For the actual rows
$R_X=\mathrm{read}(X,\eta_X,\Pi_X)$ this follows from RH and the eventual
positive-radius `Near` condition by `uniform_ball`.
Assume Dirichlet GRH. Write
$$
 L=\log X,\quad Y=2X+2,\quad Q=\lfloor X^{1/4}\rfloor,\quad
 T=X^\theta,\quad 0<\theta<1/4,\quad a_X=L^2/X .
$$
The intended choice is $\theta=1/8$. Put $e(v)=\exp(2\pi i v)$,
$F(t)=\int_1^2u^{it}\,du$, and
$S=S_2=2\prod_{p>2}(1-(p-1)^{-2})$, the product over primes.

Let $A_X,N_X$ be $a_X$ times the complex `arc` with the Mellin test
on `majorSet X Q` and its complement, respectively. Restrict both
functions to $[-T,T]$ and extend by zero. With
$\mathcal P_X=\{p:X<p\le 2X,\ p,\ p+2\text{ prime}\}$, define
$$
 B_X(t)=1_{[-T,T]}(t)a_X\sum_{p\in\mathcal P_X}(p/X)^{it}.
$$
Then $A_X+N_X=B_X$ by `arc_split`. In particular $\|N_X\|_2^2$
is exactly the `scaledArc` of the complement at $T$.

We prove
$$
 \|A_X-SF\|_{L^2(\mathbb R)}=O_\theta(L^{-1}), \tag{1}
$$
and, with $W_X=\mathrm{firstWeight}(X)$ and
$P_X(T)=\mathrm{sincCost}(X,T)$,
$$
 \|N_X\|_2^2
   =3\pi S^2-2\pi\big(2S W_X-P_X(T)\big)+O_\theta(L^{-1}). \tag{2}
$$
Thus `MinorSaving` at $3\pi S^2$ holds **if and only if**
$\limsup_X(2S W_X-P_X(T))>0$. The quantifier in `MinorSaving`
is a fixed strict threshold attained on arbitrarily late blocks.

## 1. Only the untwisted progression discrepancy is needed

All estimates below hold for sufficiently large $X$. Let $q\le Q$,
$B_q=Q/(qX)$ and write $\alpha=a/q+\beta$ on a reduced arc,
$|\beta|\le B_q$. Different reduced centers have circle distance
at least $1/(qq')$. Their radii sum to $Q(q+q')/(Xqq')<1/(qq')$.
Normalized Haar measure pulls back to $d\beta$ on each arc, including
the one at $0/1$, up to null endpoints.

For $\sigma=\pm1$ put
$$
 P_t^\sigma(\alpha)=\sum_{X<p\le Y}(p/X)^{it}e(\sigma p\alpha),
 \qquad V_t^\sigma(\beta)=\int_X^Y (x/X)^{it}e(\sigma\beta x)\frac{dx}{\log x}.
$$
Here $p$ runs over primes. The two real channels are combined after
conjugation. Hence, on $[-T,T]$,
$$
 A_X(t)=a_X\int_{\mathfrak M} e(-2\alpha)P_t^-(\alpha)P_0^+(\alpha)\,d\alpha .
$$
The padded endpoint $Y$ is used in both waves.

For each unit $r\bmod q$ let
$$
 D_r(y)=\#\{p:X<p\le y,\ p\equiv r\bmod q\}
    -\frac{1}{\varphi(q)}\int_X^y\frac{dx}{\log x}\qquad(X\le y\le Y).
$$
Take $D_r=0$ for nonunits. The bound
$\|D_r\|_\infty\ll\sqrt X L$ follows from
[progression_error](../NumberTheory/GRHProgressions/Progression.lean).
Indeed the discrepancy for the von Mangoldt sum is $O(\sqrt X L^2)$
on this interval after taking integer parts and subtracting the value at
$X$. Higher powers contribute $O(\sqrt X L)$ by counting powers per
prime base. Partial summation with $1/\log x$ gives the stated bound.

Define $U^\sigma_{r,t}(\beta)=\int_{(X,Y]}(x/X)^{it}e(\sigma\beta x)\,dD_r(x)$.
On reduced arcs the model and error are
$$
 M_t^\sigma=\frac{\mu(q)}{\varphi(q)}V_t^\sigma(\beta),\qquad
 E_t^\sigma=P_t^\sigma-M_t^\sigma
    =\sum_{r\bmod q} e(\sigma ar/q) U^\sigma_{r,t}(\beta).
$$
This uses $p>q$ and the reduced-exponential sum $\mu(q)$.

For the untwisted wave, integration by parts gives
$$
 U^+_{r,0}=e(\beta Y)D_r(Y)-2\pi i\beta\int_X^Y e(\beta x)D_r(x)\,dx .
$$
Fourier Plancherel applied to $D_r$ extended by zero gives
$$
 \int_{-B_q}^{B_q}|U^+_{r,0}|^2\,d\beta
 \le 4B_q|D_r(Y)|^2+8\pi^2 B_q^2\int_X^Y |D_r|^2
 \ll L^2\big(Q/q+(Q/q)^2\big).
$$
Extending only the error transform to all numerators and applying finite
Parseval costs $q$ times the sum over $r$. Thus
$\|E_0^+\|_{L^2(\mathfrak M)}^2\ll L^2\sum_{q\le Q}(qQ+Q^2)\ll Q^3L^2$.

## 2. The asymmetric expansion

Keep the identity
$$
 P_t^-P_0^+-M_t^-M_0^+=P_t^-E_0^++E_t^-M_0^+ .
$$
Write $R_1,R_2$ for the corresponding normalized signed integrals over
the major arcs, restricted to $[-T,T]$. Circle Parseval gives
$\|P_t^-\|_{L^2(\mathbb T)}\le\sqrt{Y-X}$ for all $t$. Hence
$$
 \|R_1\|_2\ll T^{1/2}X^{-1/8}L^3. \tag{3}
$$
In $R_2$ sum over the numerators **before** taking norms. The lag and
the negative wave give the exact identity
$$
 R_2(t)=a_X\sum_{q\le Q}\frac{\mu(q)}{\varphi(q)}
 \int_{-B_q}^{B_q}e(-2\beta)V_0^+(\beta)
 \sum_{r\bmod q}c_q(-r-2)U^-_{r,t}(\beta)\,d\beta
 \quad (|t|\le T).
$$
Here $c_q(k)=\sum_{a\bmod q}^*e(ak/q)=\sum_{d\mid(q,k)}d\mu(q/d)$.
Summing this divisor formula in absolute value gives
$\sum_r|c_q(-r-2)|\le q\tau(q)$, where $\tau$ counts divisors.

For fixed $r,\beta$, integration by parts gives
$$
 U^-_{r,t}(\beta)
 =(Y/X)^{it} e(-\beta Y)D_r(Y)
 +2\pi i\beta\int_X^Y D_r(x)(x/X)^{it}e(-\beta x)\,dx
 -it\int_X^Y D_r(x)(x/X)^{it}e(-\beta x)\,\frac{dx}{x}.
$$
The first two terms together have modulus $\ll\sqrt X L(1+X|\beta|)$.
The integral in the last term has squared $L^2(dt)$ norm exactly
$2\pi\int_X^Y |D_r(x)|^2\,dx/x\ll X L^2$, by the substitution
$y=\log(x/X)$ and Plancherel. Thus
$$
 \|U^-_{r,\cdot}(\beta)\|_{L^2[-T,T]}
 \ll\sqrt X L\big(\sqrt T(1+X|\beta|)+T\big).
$$
Using $|V_0^+(\beta)|\ll X/(L(1+X|\beta|))$ by integration by parts,
Minkowski's inequality gives
$$
 \|R_2\|_2\ll
 \frac{L^2}{\sqrt X}\sum_{q\le Q}\frac{q\tau(q)}{\varphi(q)}
 \left(\sqrt T\,Q/q+T\log(1+Q/q)\right)
 \ll X^{-1/4}T L^6 . \tag{4}
$$
For the last bound use $T\ge1$, $\log(1+s)\le s$,
$q/\varphi(q)\le\tau(q)$ and
$\sum_{q\le Q}\tau(q)^2/q\le(1+\log Q)^4$. The latter follows by
$\tau(q)^2\le\tau_4(q)$ prime power by prime power, with $\tau_4$
counting ordered four-factor decompositions. Both (3) and (4) are
$o_\theta(1/L)$ throughout the stated range.

## 3. The signed model in the full Mellin norm

Let $g_X(u)=L/\log(Xu)$ on $[1,2+2/X]$ and zero elsewhere,
$g=1_{[1,2]}$. Let $\widehat f(v)=\int f(u)e(-uv)\,du$.
For $q\le Q$ put
$$
 H_{X,q}(s)=\int_{-Q/q}^{Q/q}\widehat g_X(v)e(vs)\,dv,\qquad
 d_q=\frac{\mu(q)^2 c_q(-2)}{\varphi(q)^2}.
$$
With $v=X\beta$, the normalized model on $[-T,T]$ is
$\sum_{q\le Q}d_q J_{X,q}(t)$, where
$$
\begin{aligned}
 J_{X,q}(t)
 &=\int_{-Q/q}^{Q/q}e(-2v/X)
    \left(\int g_X(u)u^{it}e(-uv)\,du\right)\widehat g_X(-v)\,dv\\
 &=\int_0^\infty g_X(u)H_{X,q}(u+2/X)u^{it}\,du .
\end{aligned}
$$
The second equality uses Fubini and $v\mapsto-v$. In particular the
spatial shift is forward.

We have $\|g_X-g\|_2\ll L^{-1}$ and $0\le g_X\le1$. Fourier projection is
contractive. Since $|\widehat g(v)|\ll(1+|v|)^{-1}$, its discarded tail
has norm $O(\sqrt{q/Q})$. Also $\|g(\cdot+2/X)-g\|_2\ll X^{-1/2}$.
Consequently
$$
 \|H_{X,q}(\cdot+2/X)-g\|_2\ll L^{-1}+\sqrt{q/Q}+X^{-1/2}.
$$
As $g^2=g$, the same bound holds for
$\|g_X H_{X,q}(\cdot+2/X)-g\|_2$. The difference is supported on $[1,3]$.
For such a function $f$, Mellin Plancherel gives
$$
 \int_{\mathbb R}\left|\int_0^\infty f(u)u^{it}\,du\right|^2dt
   =2\pi\int_0^\infty u|f(u)|^2\,du .
$$
This bounds $\|J_{X,q}-F\|_2$ by the same order, uniformly in $q\le Q$.

The coefficients $d_q$ are multiplicative, with $d_2=1$,
$d_p=-(p-1)^{-2}$ for odd primes and $d_{p^k}=0$ for $k\ge2$.
In particular $\sum_q\sqrt q\,|d_q|<\infty$ by the absolutely convergent
Euler product, and $\sum_q d_q=S$. The triangle inequality, including
$q>Q$, gives
$$
 \left\|\sum_{q\le Q}d_q J_{X,q}-SF\right\|_{L^2(\mathbb R)}
 \ll L^{-1}+Q^{-1/2}.
$$
Now $F(t)=(2^{1+it}-1)/(1+it)$, so its discarded tail has norm
$O(T^{-1/2})$. Combining with (3) and (4) proves the more explicit bound
$$
 \|A_X-SF\|_2\ll L^{-1}+Q^{-1/2}+T^{-1/2}
       +T^{1/2}X^{-1/8}L^3+TX^{-1/4}L^6 ,
$$
which gives (1).

## 4. A uniform bound for the actual twin wave

For completeness we prove the elementary upper sieve needed to control
squared norms. An interval of length $H$ contains $O(H/\log^2 H)$ twin
starts whose smaller prime exceeds $z=H^{1/12}$, for $H$ sufficiently
large, with an absolute constant independent of the location.

For squarefree $d$ write $\rho(d)$ for the number of solutions of
$n(n+2)=0\bmod d$. By CRT it is multiplicative with $\rho(2)=1$ and
$\rho(p)=2$ at odd primes. Write $f(d)=\rho(d)/d$ and
$h(d)=\prod_{p\mid d}\frac{f(p)}{1-f(p)}$, with empty product 1.
In this sieve calculation the indices $d,e,r$ are positive, squarefree and at most
$z$. For real coefficients with $\lambda_1=1$, the sum over the interval of
$(\sum_{d\mid n(n+2)}\lambda_d)^2$ majorizes the required count.
Counting residues gives the main term
$$
 H\sum_{d,e}\lambda_d\lambda_e f([d,e])
  =H\sum_r\frac{y_r^2}{h(r)},\qquad
 y_r=\sum_{r\mid d}\lambda_d f(d),
$$
with error $O(\sum_{d,e}|\lambda_d\lambda_e|\rho([d,e]))$.
Here $[d,e]$ is the least common multiple, and the equality follows from
$1/f((d,e))=\sum_{r\mid(d,e)}1/h(r)$.

Choose $G=\sum_r h(r)$ and $y_r=\mu(r)h(r)/G$. Inverting the finite
divisor sums gives $\lambda_1=\sum_r\mu(r)y_r=1$ and
$|\lambda_d|\le1/f(d)\le d$. The bound is $H/G+O(z^6)$.
For odd squarefree $r$, $h(r)\ge 2^{\omega(r)}/r$, where $\omega$
counts prime factors. Thus $G$ dominates the sum of $1/(ab)$ over odd
$a,b\le\sqrt z$ with $ab$ squarefree. The unrestricted odd sum is
$\gg\log^2 z$. The fraction lost by forbidding $p^2\mid a$, $p^2\mid b$
or $p\mid a,\ p\mid b$ for any odd prime is at most
$3\sum_{p>2}p^{-2}\le3(\pi^2/8-1)<1$, by factoring each divisor
out of the harmonic sum. This proves the interval bound.

Set $H=X/T$. Apply the bound to $(X,2X]$ with length $X$, and to
subintervals of length at most $H$ by enclosing them in intervals of
length $H$ (count only starts $>X$). We obtain
$|\mathcal P_X|\ll X/L^2$ and local counts $\ll_\theta H/L^2$.
The Gaussian Fourier integral now gives
$$
 \|B_X\|_2^2
 \le \exp(1)\sqrt\pi\,T a_X^2
 \sum_{p,q\in\mathcal P_X}\exp\!\left(-\frac{T^2}{4}\log^2(p/q)\right)
 \ll_\theta 1.
$$
Indeed the Gaussian weight $\exp(1-t^2/T^2)$ majorizes the frequency
indicator. For fixed $p$, split $q$ into the two sides of
$kH\le|p-q|<(k+1)H$, $k\ge0$. As $|\log(p/q)|\ge |p-q|/(2X)$, each
piece costs $O_\theta(\exp(-k^2/16)H/L^2)$. Summing in $k$ gives the assertion.

## 5. Polarization and the remaining strict estimate

For $s=\log u\in[0,\ell]$, $\ell=\log 2$, put
$$
 K_T(s)=\frac{1}{2\pi}\int_{-T}^T \exp(its)\overline{F(t)}\,dt
     =\frac1\pi\int_0^\ell \exp(y)\frac{\sin(T(s-y))}{s-y}\,dy .
$$
Subtract $\exp(s)$ from the amplitude inside the latter integral.
The resulting quotient $(\exp(y)-\exp(s))/(s-y)$ has uniformly bounded
value and first derivative, by the integral mean value formula for the
exponential. Integration by parts therefore bounds the remainder by
$O(1/T)$. The constant-amplitude term is
$\exp(s)(\mathrm{Si}(Ts)+\mathrm{Si}(T(\ell-s)))/\pi$.
The sine integral is uniformly bounded and
$\mathrm{Si}(v)=\pi/2+O(1/v)$ for $v\ge1$ by the Dirichlet integral
and one integration by parts in its tail.

It follows that $K_T=O(1)$ everywhere on the interval and
$K_T(s)=\exp(s)+O(1/(T\delta))$ at distance at least
$\delta=T^{-1/2}$ from its ends. At most $O(X\delta+1)$ integer sites
lie in the endpoint strips. Using even the trivial bound on the number
of interior sites yields
$$
 \frac{1}{2\pi}\int_{\mathbb R} B_X(t)\overline{F(t)}\,dt
 =W_X+O\big(L^2(T^{-1/2}+X^{-1})\big),\qquad
 W_X=a_X\sum_{p\in\mathcal P_X}p/X .
$$
In particular the upper endpoint is included with a controlled error.
By `sincCost_eq`,
$$
 \frac{\|B_X\|_2^2}{2\pi}
 =P_X(T)=\frac{a_X^2}{\pi}
    \sum_{p,q\in\mathcal P_X}
     \frac{\sin(T\log(p/q))}{\log(p/q)}
$$
with diagonal value $T$. Also $\|SF\|_2^2=3\pi S^2$ by Mellin
Plancherel. Retaining the exact remainder $D_X=A_X-SF$,
$$
 \|N_X\|_2^2=\|B_X-SF\|_2^2
     -2\Re\langle B_X-SF,D_X\rangle+\|D_X\|_2^2 .
$$
The last two terms together are $O_\theta(L^{-1})$ by (1) and Section 4.
Expanding the first term gives (2), and hence
$$
 \liminf_X \|N_X\|_2^2
 =3\pi S^2-2\pi\limsup_X\big(2S W_X-P_X(T)\big).
$$
The rightmost limsup is the precise outstanding signed estimate. Empty
blocks give zero surplus. A fixed positive surplus forces a fixed positive
normalized twin count along a subsequence because $0\le P_X(T)$ and
$W_X\le 2a_X|\mathcal P_X|$.

## 6. Why the progression bounds alone cannot give strictness for bounded weights

Here is a limitation of the analytic estimates, outside the binary
hypothesis on the actual Jacobi rows. For primes above 3, all twin edges
are disjoint since one of three odd integers spaced two apart is divisible
by 3. Independently assign weights $(0,2)$ or $(2,0)$, each with
probability $1/2$, on each such edge. Keep unit weight on all remaining
primes and zero on composites.

For a fixed integer cutoff $y\le 2^k$ and residue class modulo
$q\le 2^k$, the change in the count is a sum of at most $2^k$
independent symmetric signs with coefficients in $\{-1,0,1\}$.
The probability that its absolute value exceeds $4\sqrt{k2^k}$ is
at most $2\exp(-8k)$ by the exponential moment bound
$\cosh v\le\exp(v^2/2)$. A union bound over $O(2^{3k})$ choices
and Borel–Cantelli give deterministic orientations with discrepancy
$O(\sqrt{y\log(2y)})$ for all large $y$ and $q\le y$.

These weights retain the required progression bound under GRH. Sections
1–3 still apply to the weighted waves, with at most a factor two change
in the circle norm estimate. But all large lag-two products vanish
identically, so the complementary wave equals the negative major wave
and its energy tends to $3\pi S^2$. This example isolates the need for
additional arithmetic input about the actual prime bits. It says nothing
against a strict saving for the actual recovered packet.

## 7. Binary coefficients with no pairs

Assuming RH and Dirichlet GRH, there exists a single subset
$\mathcal B\subset\mathbb N$ with the following properties.

* No two elements differ by 2.
* For all sufficiently large $X$ and $q\le X^{1/4}$, all elements of
  $\mathcal B\cap(X,2X+2]$ are coprime to $q$.
* Uniformly for such $q$, $(a,q)=1$ and $X\le y\le 2X+2$,
$$
 \#\{n\in\mathcal B:X<n\le y,\ n\equiv a\bmod q\}
  =\frac{1}{\varphi(q)}\int_X^y\frac{dz}{\log z}
       +O(\sqrt X\,\log^C X)
 \tag{5}
$$
for an absolute $C$.

The binary waves of this set have the same major limit and fixed
capture. Their complementary energy tends to $3\pi S^2$ for every
$0<\theta<1/4$. This tests the information supplied by small moduli,
the binary constraint and Mellin uniqueness. The set can contain
semiprimes and does not satisfy the recovery identity for prime bits.

### A smooth character estimate

Let $N$ be a large power of two and $L=\log N$. For a character $\chi$
modulo $q\le(3N)^{1/4}$ let $\delta_\chi$ be 1 for the principal
character and 0 otherwise. On $(2,\infty)$ write
$$
 dP_\chi=\sum_p\chi(p)\delta_p,\qquad
 d\lambda(u)=\frac{du}{\log u},\qquad
 dM_\chi=dP_\chi-\delta_\chi d\lambda .
$$
Here $\delta_p$ is a point mass. For $N^{1/5}\le U\le 4N$,
$|t|\le N^8$ and smooth $W$ supported in $[1/2,2]$ with bounded
derivatives of every fixed order, we have
$$
 \left|\int W(u/U)u^{it}\,dM_\chi(u)\right|
      \ll \sqrt U\,L^3. \tag{6}
$$
The estimate is uniform for families with common derivative bounds.

To see uniformity in $t$, put $\eta=1/L$.
In the half-plane $\Re s>1/2$ the function
$F(s)=L(s,\chi)((s-1)/(s+1))^{\delta_\chi}$ is holomorphic and
nonvanishing by GRH and pole removal, including for imprimitive
characters. Its modulus on $\Re s\ge 1/2+\eta/2$ has a polynomial
bound in $q(2+|\Im s|)$, uniformly in $\eta$. Indeed the partial
sums of $\chi(n)-\delta_\chi\varphi(q)/q$ are $O(q)$ by periodicity,
and the mean contributes a multiple of zeta, for which subtracting
the integral gives the corresponding bound. Use absolute convergence
to the right of $\Re s=2$. The branch of $\log F$ given by the Euler
product and the pole-removing factor is bounded on $\Re s=2$.
On a disk about $2+iv$ of radius $3/2-\eta/2$ its real part is
bounded above by $O(\log(q(2+|v|)))$. Borel–Carathéodory on the
concentric disk of radius $3/2-3\eta/4$, then Cauchy's derivative
estimate, give
$$
 |F'/F(\sigma+iv)|\ll\eta^{-2}\log(q(2+|v|)),
 \qquad 1/2+\eta\le\sigma\le2.
$$
Take $V(w)=W(w)/\log(Uw)$ on its support. Its Mellin transform
decays faster than any fixed inverse power on this strip, uniformly.
By Mellin inversion the corresponding weighted von Mangoldt sum is
$$
 \frac{1}{2\pi i}\int_{(2)}
   \widehat V_{\rm Mel}(s) U^s
      \left(-\frac{L'}{L}(s-it,\chi)\right)ds,
 \qquad
 \widehat V_{\rm Mel}(s)=\int_0^\infty V(w)w^{s-1}\,dw .
$$
Shift to $\Re s=1/2+\eta$. The only possible pole crossed is at
$1+it$, giving exactly $\delta_\chi\int W(u/U)u^{it}\,d\lambda(u)$.
The logarithmic derivative bound and rapid decay justify the shift
and bound the new integral by $O(\sqrt U L^3)$, since $U^\eta=O(1)$.
The rational pole term is bounded on the new line. Removing prime
powers of exponent at least two costs $O(\sqrt U L)$ by counting
bases and exponents. This proves (6).

### A pool of admissible integers

Fix a smooth $0\le h\le1$ compactly supported inside $(1/4,1/2)$ with
$$
 \kappa=\int_{1/4}^{1/2}\frac{h(s)}{s(1-s)}\,ds>1.
$$
Such functions exist since the integral with $h=1$ is $\log 3>1$.
Put $h_N(u)=h(\log u/L)$. In the block $(N,2N]$, give primes
weight 1 and products $pr$ of primes weight $h_N(p)$ for the
smaller factor $p$. Give all other integers weight zero. Call the
weights $b_N(n)$. A factor in the support is strictly below $\sqrt N$
and above $N^{1/4+\epsilon}$ for some fixed $\epsilon>0$. Each
weighted product is counted once, and every supported integer is
coprime to each $q\le(3N)^{1/4}$ for large $N$.

For every subinterval $I\subset(N,2N]$ the twisted sum of these weights is
$$
 \int_I dP_\chi(z)+
 \iint_{ur\in I} h_N(u)\,dP_\chi(u)\,dP_\chi(r).
$$
Expand $P_\chi=M_\chi+\delta_\chi\lambda$. The terms with just
$M_\chi$ in the first integral, or two copies of $M_\chi$ in the
second, are $O(\sqrt N L^C)$ uniformly. To see this, partition the
factors smoothly into dyadic ranges $u\asymp U$, $r\asymp R$,
$UR\asymp N$. There are $O(L)$ relevant rectangles. Smooth the
indicator of $\log(I/N)$ by convolution with a unit-mass smooth bump
of radius $N^{-3}$. Its Fourier transform is bounded by
$$
 O_j\big((1+|t|)^{-1}(1+N^{-3}|t|)^{-j}\big)
$$
by the interval transform and integration by parts. The $L^1$ norm
is $O(L)$. Fourier inversion separates the variables as
$u^{it}r^{it}N^{-it}$. Apply (6) twice on $|t|\le N^8$, absorbing
$h_N$ into the smooth cutoff. The bound on each rectangle is
$O(\sqrt N L^7)$. On the tail, trivial total variations $O(U)$ and
$O(R)$ suffice with $j=4$. The same argument with one variable
bounds the first integral's error. Undoing the smoothing changes
only intervals of length $O(N^{-2})$ at the endpoints. The
prime-prime term has at most one contributing integer per strip with
a unique factorization in the indicated ranges. For a mixed term
with the prime in a range of size $U$, the continuous interval has
length $O(N^{-2}/U)$ per prime. The continuous-continuous case has
the same bound after integration. This proves the asserted uniform
errors irrespective of endpoint conventions.

### Removing the principal bias

Keeping only the continuous-continuous term would give an inadequate
error bound. Retain both first-order terms as well. On our ranges
the principal character's prime measure is exactly the ordinary
prime measure. Write $M=P_1-\lambda$ for its discrepancy. The
remaining density for $N\le z\le2N$ is
$$
\begin{aligned}
 g_N(z)={}&\frac1{\log z}
  +\int\frac{h_N(u)\,du}{u\log u\log(z/u)}
  +\int\frac{h_N(u)}{u\log(z/u)}\,dM(u)\\
  &+\int\frac{h_N(z/r)}{r\log(z/r)}\,dM(r).
\end{aligned}
$$
Indeed $z=ur$ supplies the factors $1/u$ or $1/r$. The last
two integrals and their derivatives under $z\partial_z$ are
$O(N^{-1/10} L^4)$ by (6) at $t=0$. On each dyadic range of scale
$U$ the integrand is a smooth cutoff times $1/U$ with uniformly
bounded rescaled derivatives, including after $z\partial_z$. All
scales are at least $N^{1/5}$ for large $N$. In the second integral
set $s=\log u/L$. It becomes
$$
 \frac{1}{L}\int\frac{h(s)}{s((\log z)/L-s)}\,ds
  =\frac{\kappa+O(1/L)}{\log z}.
$$
Applying $z\partial_z$ to this integral gives a bound of $O(L^{-2})$.
Thus $g_N(z)\log z=1+\kappa+o(1)>2$ uniformly,
and $|g_N'(z)|\ll 1/(NL)$.

Character orthogonality now gives, on each reduced class,
$$
 \sum_{\substack{n\in I\\n\equiv a\bmod q}} b_N(n)
   =\frac{1}{\varphi(q)}\int_I g_N(z)\,dz+O(\sqrt N L^C).
$$
There is no loss in the error from averaging the characters.
The multiplier $1/(g_N(z)\log z)$ has bounded total variation and
supremum less than $1/2$. By partial summation, the numbers
$$
 \pi_n=\frac{b_N(n)}{g_N(n)\log n}
$$
lie in $[0,1/2]$ and satisfy the required progression estimate
with density $1/\log z$ throughout this block.

### Rounding without creating a pair

Set the first and last two probabilities of the block to zero.
This costs at most four in any sum and eliminates edges between
blocks. On the support, join sites at distance two. Each component
is a singleton or a single edge, since none of the sites is a
multiple of three. On an edge $\{m,n\}$ choose just $m$ with
probability $\pi_m$, just $n$ with probability $\pi_n$, or neither
with the remaining probability. Choose singletons with their given
probabilities, independently across components.

For a fixed prefix and residue class the count is a sum of at most
$N$ independent variables in $[0,1]$. The deviation probability at
$4\sqrt{N\log N}$ is at most $2N^{-32}$ by Hoeffding's inequality.
A union bound over at most $O(N^3)$ choices proves the existence
of one successful rounding per sufficiently large block. Use empty
initial blocks. Taking differences of prefixes proves the estimate
on every subinterval. The interval $(X,2X+2]$ meets only a bounded
number of such blocks with $N\asymp X$, and $X^{1/4}\le(3N)^{1/4}$
in each. This proves (5) and the two support properties.

Sections 1–3 use precisely the coprimality on these ranges, the
progression error and the circle norm bound. The extra fixed powers
of $\log X$ in the errors of (3) and (4) are harmless for
$\theta<1/4$. The full lag-two Fourier coefficient is zero
identically, including with the Mellin twist, so the claimed minor
energy follows. Exact reconstruction of a finite row from its Mellin
data would recover this row as well. To prove strict saving for the
actual rows one needs a property that distinguishes them from
this construction.

## 8. What Mellin rigidity decides

For the actual packet, center the phases of $B_X$ by multiplying
by $\exp(-it\log 2/2)$. When $|t|\log 2<\pi$ the real part of every
centered summand is at least $\cos(|t|\log 2/2)>0$. Consequently
for fixed such $t$ and $X$ large enough that $T\ge |t|$,
$$
 \cos(|t|\log 2/2)\, d_X\le |A_X(t)+N_X(t)|\le d_X,
 \qquad d_X=a_X|\mathcal P_X|.
$$
Thus even at one such frequency,
$N_X(t)\to-SF(t)$ if and only if $d_X\to0$. This part is formalized
in [JacobiMinorRigidity](JacobiMinorRigidity.lean). The following
subsequence statement is a paper argument.

Write $\mu_X=a_X\sum_{p\in\mathcal P_X}\delta_{p/X}$ on $[1,2]$.
Along any subsequence we may extract a further subsequence on which
$\mu_X$ converges weakly to $f(u)\,du$ and $P_X(T)$ converges to a
finite $p_*$. Indeed, Section 4 bounds the total masses and energies.
For every fixed relatively open interval $I\subset[1,2]$ of positive
length the sieve gives
$\limsup \mu_X(I)\le C|I|$ with a common absolute constant, by applying
it at length $X|I|$. Weak compactness and the open-set inequality
then imply that the limit has a bounded nonnegative density.

On every compact frequency interval $B_X$ converges uniformly to
$\int_1^2 u^{it}f(u)\,du$, by weak convergence and the uniform
Lipschitz bound $(\log 2)d_X$ there. By Mellin Plancherel,
$$
 e_* = p_*-\int_1^2 u f(u)^2\,du
 = \lim_{H\to\infty}\lim_{X\to\infty}
      \frac1{2\pi}\int_{H<|t|\le T}|B_X(t)|^2\,dt \ \ge 0 ,
$$
where the inner limit uses this subsequence. As $W_X\to\int_1^2 uf(u)\,du$,
equation (2) gives the exact limit
$$
 \lim \frac{\|N_X\|_2^2}{2\pi}
   =\int_1^2 u(f(u)-S)^2\,du+e_* .
$$
Strict saving is therefore equivalent to the existence of such a
subsequence with
$$
 e_* < \int_1^2 u f(u)(2S-f(u))\,du .
$$
For necessity extract from a subsequence below the fixed threshold.
For sufficiency take a threshold strictly between the limiting energy
and $3\pi S^2$. This displays the separate roles of the limiting
twin density and energy outside every fixed frequency window. In
particular weak convergence to $S\,du$ alone does not evaluate $e_*$.
