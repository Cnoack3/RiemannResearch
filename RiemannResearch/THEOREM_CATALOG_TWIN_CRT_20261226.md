# The first Fourier character and the inverse limit for twin primes

The source is the user-provided note *Twin primes and the infinite CRT* (26 December 2026).
Write $S=2C_2$ and $e(t)=\exp(2\pi i t)$. All named declarations below are in
$\texttt{RiemannResearch.TwinCRT}$. The fixed-gap lower bound remains open.

## Established identities and criteria

* [TwinCRTFourier](Analysis/TwinCRTFourier.lean) proves character orthogonality
  for signed differences, expands the squared modulus times the cosine and
  separates the zero lift in `split_sample` for arbitrary real weights.
* [TwinCRTWindow](Analysis/TwinCRTWindow.lean) specializes to the actual prime
  weights and the exact factorial grid. `moduli_eventually` proves the row
  set is eventually nonempty. In the notation of the source, let
  $I=(X,2X]$, $P=I\cap\mathbb P$, $d=r-p-2$. Then
  $$
  U_X=\frac1{NX}\sum_{q\in Q}\sum_{\substack{p,r\in P\\d\ne0,\ q\mid d}}
      \log p\log r\,\cos\left(\frac{2\pi d}{Kq}\right),
  \qquad \mathcal R_X=T_X+U_X.
  $$
  The signed nonzero sum is `offZero`. The equality is `R_exact`.
  The unconditional equivalence `infinite_iff_strict` requires only a strict
  excess $\mathcal R_X>U_X$ cofinally. This is still an arithmetic condition.
* [TwinCRTConstant](Analysis/TwinCRTConstant.lean) computes the normalized
  unit-pair counts at two and at odd primes, proves convergence of the product
  over odd primes and proves `S_pos`.
* [TwinCRTTopology](Analysis/TwinCRTTopology.lean) works with compatible
  residues at **every positive modulus**. `infinite_iff_compatible_lifts`
  is the infinite CRT criterion with actual twin starts in every cylinder.
  `both_prime_closures` computes the two separate closures, including the
  exceptional point 1. `escaping_lifts` allows arbitrarily large ordinary
  gaps in all admissible cylinders. `finite_test` proves the finite
  square-root test for $X<n\le2X$ and the pair $n,n+2$. The Fourier window
  additionally requires $n+2\le 2X$.
* [TwinCRTFejer](Analysis/TwinCRTFejer.lean) proves the finite triangular
  identity `geom_square` and its interpolated version `missing_zero`,
  with the exact subtraction of one.
* [TwinCRTLifts](Analysis/TwinCRTLifts.lean) proves `signed_lifts`, the
  signed sum over $0<|k|<K$ of equation (1), and `lift_unique` for $k\ne0$.
  Here $B_k$ sums over $q$ with $r-p-2=kq$. The uniqueness gives the
  equivalent description by a congruence and an interval in the paper.

## Conditional research reduction

**Open in Lean.** The hypothesis `LiftEstimate` is $U_X+S=O(X^{-9/40})$.
This is the paper's nonzero-lift estimate with $\varepsilon=1/40$.
Its analytic proof uses the GRH inputs below. The remaining estimates,
including the passage from residue-class errors to the uniform sum over
lifts, are not certified here. A hypothesis of this type is not a formal
definition of GRH.

**Open in the arithmetic argument.** Prove $\mathcal R_X\ge -S+X^{-1/5}$
for arbitrarily large integers $X$ without assuming positivity of the
twin mass. From these two hypotheses, `margin_forces_count` gives
$$
T_X\ge \tfrac12 X^{-1/5},\qquad
M_X\ge\frac{X^{4/5}}{2\log^2(2X)}
$$
on every sufficiently large successful window. `infinite_of_margin` gives
infinitude and `compatible_of_margin` gives a compatible family approached
by actual twins. With just the first hypothesis, `lower_bound` gives
$\mathcal R_X\ge -S-\tfrac12 X^{-1/5}$ eventually.
The opposite sign in the last term is essential. Under the same nonzero-lift
hypothesis, `count_iff_signed` equates the dyadic Hardy–Littlewood limit
for the normalized unweighted count with convergence of the signed
observable to zero.

## Analytic checks on the paper argument

The following sections are mathematical arguments on paper.
They do not supply Lean declarations for the analytic inputs.

For $m,h\le X$, [Goldston and Yıldırım (1998), (1.1)–(1.4)](https://doi.org/10.4153/CJM-1998-031-9)
record Prachar's GRH bound for the variance of short-interval sums of
$\Lambda$ over the reduced classes modulo $m$. The sum of the integrals
over $[X,2X]$ is $O(Xh\log^2 X)$. For prime weights in $(X,2X]$, the
total weight of proper powers is $O(\sqrt X\log X)$. Squaring their
window sums and integrating costs at most $h$ times the square of this
total, so the bound persists for prime weights on interior windows.
[Gao and Zhao, Lemma 2.2, (2.3)](https://arxiv.org/pdf/2104.09909)
gives the corresponding GRH estimate with error $O(\sqrt X\log^2 X)$
for a primitive character. Inducing a character changes no prime term
in $(X,2X]$ since $m\le X$. Character orthogonality therefore bounds the
sum of squared errors over all reduced classes in each clipped interval
by $O(X\log^4 X)$.

### A finite version of the quadratic step

Write $L=\log X$ and extend the centered class errors $E_b$ by zero.
These inputs give, over integer window origins $y$ and reduced $b$,
$$
\sum_{b,y}|W_hE_b(y)|^2\ll hXL^4,\qquad
W_hf(y)=\sum_{y<n\le y+h} f(n).
$$
Indeed interior windows are covered by the variance integral since the
summands are constant on each unit interval. At most $2h$ other windows
meet the support. For $h>X$ only the clipped estimate is needed.

Set $\tau_h(j)=(1-|j|/h)_+$ and $R_h(j)=\min(1,\max(0,j/h))$.
The identity $R_h(j)-R_{2h}(j)=\tau_h(j-h)/2$ telescopes. For integer
$j\le M=2^a$ it gives
$$
1_{j\ge1}=\tau_M(j-M)+\tfrac12\sum_{i<a}\tau_{2^i}(j-2^i).
$$
For a difference interval clipped to $[-X,X]$, subtract two such
identities with $M\ge2X+1$. Each translated tent pairing equals
$$
\frac1h\sum_{b\in A_m,y}W_h E_b(y)\,W_h E_{b+2}(y+d)
$$
by counting the intersection of two sets of integer window origins.
By Cauchy–Schwarz and injectivity of translation, its absolute value
is $O(XL^4)$. This proves the $O(XL^5)$ quadratic bound for each
nonzero lift without a continuous Fourier estimate. Applying the same
bound at the zero lift would multiply the error by $N$ before normalization.

### Linear terms and normalization

Let $m=|k|W$, $H=X/K^2$, $N=H/W+O(1)$, as in the source.
For each difference the allowed interval is an intersection of two
translates. Inclusion-exclusion for the shifted unit condition involves
only odd $d\mid m$ and a PNT error in the reduced class $-2$ or $2$.
The summed main term uses
$\sum_{d\mid m,\,d\ {\rm odd}}\mu(d)/\varphi(d)=|A_m|/\varphi(m)$.
The linear terms therefore cost at most a constant times
$(|k|H+1)\tau(m)\sqrt X L^2/\varphi(m)$. Their total after division
by $NX$ is $O(K X^{-1/2} L^5)$, since
$$
\sum_{k<K}\frac{k\tau(k)}{\varphi(k)}
\ll K\log(2K)\sum_{d\ge1}\frac{\mu^2(d)\tau(d)}{d\varphi(d)}
\ll K\log(2K).
$$
Here expand $k/\varphi(k)$ over its squarefree divisors, use
$\tau(dj)\le\tau(d)\tau(j)$, and use $\tau(W),W/\varphi(W)\le W\le L$.
The Euler product for the last series has factors $1+2/(p(p-1))$.
The normalized quadratic term is $O(WK^3 L^5/X)$.

### The sign after completing the triangular sum

For each $0<|k|<K$, switching from $q$ to the difference requires
$r-p\in2+kJ$ and $r-p\equiv2\bmod |k|W$. For fixed $k\ne0$ and a
given pair, $q$ is then unique. The constant contribution is
$$
\frac{|A_m|}{\varphi(m)^2}\sum_{j\in(2+kJ)\cap\mathbb Z}(X-|j|)_+
=\frac{S_mX}{W}\int_J(1-|2+kq|/X)_+\,dq+O(X).
$$
The error follows from total variation, including the endpoints.
The prime-power lifts of one allowed residue modulo $p$ give
$p^{a-1}$ residues modulo $p^a$, so $S_m$ is the product of the local
ratios over $p\mid m$. In particular $S_m\le2$. Replacing $NW$ by $H$
and omitting the 2 inside the tent cost $O(WK^3/X+K/X)$.
For $u=X/q$ one has $K-2<u<K$ eventually. Expand
$$
S_{|k|W}=S_W\sum_{\substack{d\mid k\\(d,W)=1}}\frac{\mu(d)}{\varphi(d)^2}.
$$
For $j=\lfloor u/d\rfloor$, $s=u/d-j$, $t=d/K$, the completed tent is
$$
A_d=\frac{(1-s)|D_j(t)|^2+s|D_{j+1}(t)|^2}{j+s},\qquad
D_n(t)=\sum_{i=0}^{n-1}e(it).
$$
For $d\le K/2$, both numerators in the geometric-sum sine ratios are
$O(d/K)$ since $|1-jt|,|1-(j+1)t|\le(2+d)/K$.
The common denominator is $\sin(\pi d/K)\ge2d/K$.
For $d>K/2$ there are at most three tent terms. Thus $A_d\ll d/K$
uniformly. Removing zero gives $A_d-1$ for each $d$.
Expanding $(d/\varphi(d))^2$ over squarefree divisors bounds its mean by
$\prod_p(1+(2p-1)/(p(p-1)^2))<\infty$. Dyadic summation bounds
$\sum_{d<K}d/\varphi(d)^2\ll\log(2K)$ and
$\sum_{d\ge K}1/\varphi(d)^2\ll 1/K$. Hence the signed main term is
$$
-S_W\prod_{p\nmid W}(1-(p-1)^{-2})+O(\log(2K)/K)
=-S+O(\log(2K)/K).
$$
Combining all terms gives $U_X=-S+O(X^{-1/4}L^6)$ on GRH for the
paper's parameters, which implies the rate in the Lean hypothesis.
This calculation has no lower bound on the mass of the omitted lift.

## A bound on the original sampled frequencies

This removes an explicit set of frequencies at a cost smaller than the
requested margin. Put $B=\lfloor\sqrt{X/W}\rfloor$, $D=BW$,
$P_B(t)=B^{-1}\sum_{j=0}^{B-1} e(jWt)$. On GRH,
$$
\frac1{NX}\sum_{q\in Q}\frac1q\sum_{a<q}
 |F_X(t_{q,a}) P_B(t_{q,a})|^2
 \ll X^{-1/4}(\log X)^{5/2}.
$$
Consequently the contribution to $\mathcal R_X$ from
$\|Wt_{q,a}\|_{\mathbb R/\mathbb Z}\le1/(2B)$ has absolute value
$o(X^{-1/5})$, since $|P_B|\ge 2/\pi$ there. The sign on the complement
is still needed.

To prove it, write $g(n)$ for the coefficients of $F_XP_B$ and
$\rho(n)=1_I(n)1_{(n,W)=1} W/\varphi(W)$. The prime variance estimate gives
$$
\sum_n |g(n)-\rho(n)|^2\ll XL^2/B+DL^2 .
$$
Indeed for $X+D\le n\le2X-W$ in a reduced class $b$, the sum of prime
weights in that class on $(y,y+D]$ is $B g(n)$ throughout
$[n-D,n-D+W)$. These intervals have disjoint interiors for fixed $b$.
Integrate the squared deviation from $D/\varphi(W)$ and divide by $WB^2$.
Unreduced classes contribute zero. At the two ends $O(D)$ coefficients
are each $O(L)$.

For any finite coefficient sequence $c$, orthogonality gives
$$
\frac1q\sum_{a<q}\left|\sum_n c(n)e(nt_{q,a})\right|^2
=\sum_{b\bmod q}\left|\sum_{n\equiv b\bmod q}c(n)e(n/(Kq))\right|^2.
$$
For $c=g-\rho$, each inner sum has at most $K+O(1)$ possible indices,
since $D=o(q)$. Apply Cauchy–Schwarz. For $\rho$, exactly
$q\varphi(W)/W$ classes are eligible. Each contains $K-2$, $K-1$ or
$K$ consecutive terms of a complete period, whose phase sum has modulus
at most 2. After division by $X$ and averaging, the estimate is
$$
\ll \frac{W}{K\varphi(W)}
       +K L^2\left(\frac1B+\frac{BW}{X}\right)
\ll X^{-1/4}L^{5/2}.
$$

## What the inverse limit does yield under GRH

For $T_X(h)$ replace $p+2$ by $p+h$ in the weighted count. There is an
absolute $A>0$ such that, with $J_0=\lceil A L^2\rceil$ and $D=WJ_0$,
for every large $X$ at least $\gg\log X$ distinct positive shifts satisfy
$$
D<h<3D,\qquad h\equiv2\pmod W,\qquad T_X(h)\ge S/2.
$$
Any such choices of $h$ converge to 2 in the inverse limit, while tending
to infinity in the ordinary integers.

For $b$ reduced modulo $W$, let $A_b(y)$ be the prime log weight in
that class on $(y,y+D]$, $\mu=D/\varphi(W)$ and $f_b=A_b-\mu$.
Integrate $\sum_{b\in A_W}A_b(y) A_{b+2}(y+2D)$ on
$Y=[X,2X-3D]$. The main term is $(X-3D)D^2 S_W/W$.
For either $a=0,2D$, integrating $f_b(y+a)$ over $Y$ gives
$O(D\sqrt X L^2)$ by writing the integral as the difference of two
length-$D$ integrals of the progression counting function and applying
GRH. Thus the total linear contribution is $O(D^2\sqrt X L^2)$.
Cauchy–Schwarz and the variance estimate bound the quadratic term by
$C_0 XD L^2$ for an absolute $C_0$.

Each pair of difference $h$ contributes at most its weight times
$(D-|h-2D|)_+$. For $h\equiv 2\bmod W$ these tent coefficients total
exactly $D^2/W$ by counting ordered pairs of integers from two length-$D$
intervals, each containing $J_0$ of every residue. Hence their normalized
weighted mean of $T_X(h)$ is at least
$$
(1-3D/X)S_W-C_0L^2/J_0-O(WL^2/\sqrt X).
$$
Use $S_W\ge S$ and $A>4C_0/S$ to get at least $3S/4$ eventually.
Each normalized coefficient is at most $1/J_0$ and $T_X(h)\le2L$
eventually by the prime number theorem. At least $S J_0/(8L)$ shifts
must reach $S/2$. Taking $J_0=\lceil L^2\log L\rceil$ instead yields
a maximum at least $S-o(1)$. All these shifts are outside the fixed-gap
test once $D>2$.

## Why the two mean-square inputs cannot by themselves force the margin

There exist fixed nonnegative weights on the primes, bounded by $2\log p$,
that vanish at at least one endpoint of every twin pair above 3 and
preserve the orders of the two GRH estimates used above. This statement
is about these estimates as inequalities on weights. The modified weights
have no asserted Euler product or GRH of their own.

On primes greater than 3 the edges $\{p,p+2\}$ form a matching, since one
of $p,p+2,p+4$ is divisible by 3. Assign one independent fair sign to
each edge. Replace its two weights by
$(1+\epsilon)\log p$ and $(1-\epsilon)\log(p+2)$ respectively.
Leave isolated primes unchanged. Denote the resulting weights by $w'$.

For a subinterval of $I$ and any complex coefficients $c_p$ with
$|c_p|\le1$ supported on $n$ primes there, the perturbation of the linear
sum is a Rademacher sum $\sum_e a_e\epsilon_e$ with
$\sum_e |a_e|^2\le 2n\log^2(2X)$. This bound includes edges crossing the
endpoints by taking the outside coefficients to be zero. From
$\cosh u\le\exp(u^2/2)$, applied to real and imaginary parts, the chance
of absolute perturbation greater than $C\sqrt{n L^3}$ is
$\ll X^{-c C^2}$ for an absolute $c>0$. Zero support gives zero error.
There are $O(X^4)$ interval and test combinations formed by all integer
endpoints and either single reduced classes or characters of moduli
$m\le X$. Taking $C$ large, the union of the failure probabilities is
summable over integer $X$, so one fixed realization works for all large
$X$.

By the prime number theorem the character perturbation is $O(\sqrt X L)$.
For single classes the squared perturbation is $O(n L^3)$. Summing over
classes and length-$h$ windows, each prime occurs in exactly $h$ windows,
so the total is $O(hXL^2)$. The linear and quadratic bounds above survive
with the same orders. The constant term is unchanged. Hence on GRH this
weighting has $T'_X=0$ and
$\mathcal R'_X=-S+O(X^{-1/4}L^6)$ for all large $X$.
In particular it fails the proposed positive margin eventually.

The expected signed average also has a direct exact description. For
$q>4$, the surviving phase requires $q\mid r-p-2$. This excludes the
diagonal and the reverse ordering of a twin. Distinct nonadjacent primes
have independent adjusted weights, and the forward edge product vanishes.
Thus $\mathbb E\mathcal R'_X=U_X$ once all the moduli exceed 4.
A proof for the original weights must use further information about how
the endpoints are coupled. This example does not imply that RH and GRH
are logically insufficient for the original assertion.
