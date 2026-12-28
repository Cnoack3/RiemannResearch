# Linear conductor and logarithmic Dirichlet zero height

TP-06, continuing [the block Gram argument](THEOREM_CATALOG_DIRICHLET_BLOCK_GRAM_20261227.md)
and [the height-one calculation](THEOREM_CATALOG_DIRICHLET_HEIGHT_ONE_20261227.md).
[Lean module](Analysis/DirichletLogHeight.lean) in
`RiemannResearch.Analysis.DirichletLogHeight`.

**Conditional research reduction.** The paper proof below gives exact recovery
under Dirichlet GRH. The Lean theorem `logarithmic_recovery` takes GRH and
`BandFormula`, and holds for all sufficiently large blocks. The proof of
`cofinal_iff` uses GRH and eventual `ExplicitAt`. The latter is **open in Lean**,
with the specialization on paper below. **TP-06 remains open** even on paper.

## The two entries of the sampling vector

Let $X$ be integral, $L=\log X\ge32$, $N=2X+2$, $M=\lfloor e^6X\rfloor$,
$T=L/4$. Take a prime $M+N<Q\le4e^6 X$, available by Bertrand.
The original range $2e^6 X<Q<4e^6 X$ works too.
For all odd characters modulo $Q$, take the $(2,1)$ entry of

$$
 \sum_{|\gamma|\le T}m_\chi(\gamma)H_T(\gamma)
 \begin{pmatrix}1\\e^{iL\gamma}\end{pmatrix}
 \begin{pmatrix}1&e^{-iL\gamma}\end{pmatrix},\qquad
 H_T(t)=\frac{\cos^2\sqrt{t^2-T^2}}{\cosh^2 T}
            \left(\frac{\sin t}{t}\right)^4.
$$

Use distinct nontrivial ordinates with their orders, and the continuous sinc
value at zero. GRH puts all the arguments of the explicit formula on the real
axis and the window is nonnegative there. Write $Z_\chi$ for this entry,
$W_\chi$ for its full sum, and set

$$
 B_T(u)=\frac1{2\pi}\int_{\mathbb R}H_T(t)e^{-iut}\,dt,\qquad
 b_m=B_T(\log m-L)/\sqrt m .
$$

There is no vertical integral among the input data.

## The Fourier band and response

The even cosine series removes the square root branch. At $z=x+iy$,
$|\Im\sqrt{z^2-T^2}|^2\le y^2+T^2$ by the triangle inequality.
The sinc factor before taking powers is at most
$2e^{|y|}/(1+|z|)$ in modulus, using the integral of $\cos(rz)$ over
$0\le r\le1$ for small $z$. Thus
$|H_T(z)|\le64e^{6|y|}/(1+|z|)^4$.
Shift to $\Im z=-\operatorname{sgn}(u)Y$ in the Fourier integral.
The vertical ends vanish at each fixed $Y$ and the new integral is
$O(e^{-(|u|-6)Y})$. This proves support in $[-6,6]$.

The limiting transform is the density of four independent uniforms on
$[-1,1]$. Inclusion-exclusion on the cube gives

$$
 f(u)=\big((4-|u|)_+^3-4(2-|u|)_+^3\big)/96.
$$

For $|u|\le2$ this is $1/3-u^2/8+|u|^3/32$.
The derivative of the normalized cosine square in $w=t^2$ has modulus at
most $\tanh(T)/T$. Below the cutoff use that $\sinh(2r)/(2r)$ increases
for $0\le r=\sqrt{T^2-w}\le T$. Above the cutoff use $|\sin x|\le |x|$.
The factor equals one at zero. The sinc fourth power has finite second
moment, which divided by $2\pi$ equals $-f''(0)=1/4$. Hence

$$
 \|B_T-f\|_\infty\le\tanh(T)/(4T),\qquad
 B_T(u)>1/8\quad (|u|\le\log3,\ T\ge3),
$$

since $f(11/10)>2/9$. This is uniform in both the site and the conductor.

## The exact projection and the remainder

The primitive Guinand–Weil formula
([Chirre, Pereira Júnior and de Laat, (2.1)](https://arxiv.org/pdf/2005.02393#page=3))
applies to $h(t)=H_T(t)e^{iLt}$ by the strip bound.
At frequency $\pm\log m/(2\pi)$ the Fourier transform is
$2\pi B_T(\pm\log m-L)$. The negative branch vanishes. All odd characters
are primitive, with the same conductor and gamma terms. Therefore

$$
 W_\chi=c-\sum_{2\le m\le M}\chi(m)b_m\Lambda(m),\qquad
 D_n(V)=\frac1{Q-1}\sum_{\chi\bmod Q}
     (\overline{\chi(-n)}-\overline{\chi(n)})V_\chi.
$$

Here $c=\log(Q/\pi)B_T(-L)+(2\pi)^{-1}\int h(t)
\Re(\Gamma'/\Gamma)(3/4+it/2)\,dt$.
The even coefficients vanish, so values on even characters are immaterial.
For $n\in J=(X,N]\cap\mathbb N$ neither $n$ nor $-n$ represents one.
Orthogonality removes $c$ and the only contributing lift is $m=n$,
since $0<n+m<Q$. This gives exactly

$$
 \Re D_n(Z)=b_n\Lambda(n)+\Re D_n(Z-W).
$$

The normalized absolute row mass is one. For $u\ge4,\log Q\ge16$,
[Bennett, Martin, O'Bryant and Rechnitzer, Corollary 1.2](https://arxiv.org/pdf/2005.02989#page=2)
gives $N_\chi(u)\le u\log(Qu)/2$ counting both signs and multiplicity,
since $1/\pi+0.298/4+4.358/64<1/2$. The identity

$$
 \sum_{|\gamma|>T}\frac{m_\chi(\gamma)}{|\gamma|^4}
 =4\int_T^\infty\frac{N_\chi(u)-N_\chi(T)}{u^5}\,du
 \le\frac{2(\log(QT)+1/3)}{3T^3}
$$

keeps the boundary mass at the cutoff in the reading. On this tail
$H_T(t)\le4e^{-2T}|t|^{-4}$. Since $\log(QT)+1/3\le3L/2$ for
$4\le T\le L/2$ and the stated range of $Q$, at $T=L/4$ we have

$$
 |Z_\chi-W_\chi|\le E=\frac{8e^{-2T}(\log(QT)+1/3)}{3T^3}
 \le\frac{256}{\sqrt X L^2}<\frac{L}{32\sqrt{3X}}\le b_n\log n/4.
$$

Thus $y_n=\Re D_n(Z)/(b_n\log n)$ exceeds $3/4$ precisely at primes,
since $\Lambda(n)/\log n\le1/2$ at composites. Taking the three shifts
$0,1,2$ over $(X,2X]$ gives the entire exact Gram. The total number of
zeros is at most $(Q-1)T\log(QT)/4=O(XL^2)$.

## Optimization and the two-point test (paper)

* Holding the type and phase fixed, compare $E(T,Q)$ with
  $L/(32\sqrt{3X})$. The ratio decreases in $T$ on $[4,L/2]$. The
  sufficient cutoff is the unique root (with strict inequality above it)
  $L/4-(3/2)\log L+\tfrac12\log(16384\sqrt3/3)+o(1)$ for $Q\asymp X$,
  by substitution. The minimum of $L/4$ and $L/4-(3/2)\log L+6$ always
  works. The latter lies between $L/8$ and $L/2$ and gives
  $E\le2048e^{-12}L/\sqrt X$. This only optimizes the absolute estimate.
* For $T=cL$, $a=1/(4c)$ and $4b=\tfrac12\log2+\eta$ with fixed
  $c,\eta>0$, multiply the square-root argument and the cosh argument
  by $a$ and replace sinc by $\operatorname{sinc}(bt)$. The radius
  becomes $2a+4b$. The transform differs from $f(u/b)/b$ by at most
  $a\tanh(aT)/(4Tb^3)$ by the same derivative proof. Center at
  $Y=\sqrt{XN}$, using $\log Y$ in place of $L$ in the phase.
  The frequencies stay strictly inside the limiting spline, and
  $E$ changes by replacing $e^{-2T}$ by $e^{-2aT}/b^4$.
  Thus any prime above $N+Ye^{2a+4b}$ of order $X$ works eventually.
  The cutoff divided by $X$ tends to $2(1+e^{1/(2c)+\eta})$.
  As $\eta$ decreases to zero this approaches the infimum for the
  conditions of full separation, a positive limiting spline across the
  block and the displayed absolute envelope. Indeed $Ye^{4b}\ge N$
  asymptotically and that comparison requires $2ac\ge1/2$.
* At the original cutoff let $a_m=\Lambda(m)/\log m$. Parseval and
  $J\cap(-J)=\varnothing$ modulo $Q$ give
  $2\sum_J|D_n(Z-W)|^2\le4\sum_{\chi\ {\rm odd}}|Z_\chi-W_\chi|^2/(Q-1)
  \le2E^2$. Therefore $\|y-a\|_2\le\varepsilon=2048\sqrt3/L^3$.
  Put $v(t)=\min(1,\max(0,2t-1))$, $P(t)=3v(t)^2-2v(t)^3$.
  On composites $v(y_m)\le2|y_m-a_m|$, and on primes
  $1-v(y_m)\le2|y_m-a_m|$. Hence the absolute error from a prime bit
  is bounded by $12|y_m-a_m|^2$. The sum of products of two shifted
  smooth readings differs from the corresponding Gram entry by at most
  $24\varepsilon^2\le9/32$, since both factors are in $[0,1]$.
  In particular its $(0,2)$ entry exceeds $1/2$ exactly on blocks with
  a twin start.

## A quadratic recovery with growing bandwidth (paper)

For $L\ge256$ put $s=L/2+1$, $T=\sqrt{8L}$, $b=1/8$, $R=1+\cosh(sT)$.
Use positions $0,s$ and the window

$$
 H(t)=R^{-1}(1+\cos(s\sqrt{t^2-T^2}))\operatorname{sinc}^4(bt).
$$

The shifted band is $[-1/2,L+5/2]$ and excludes $-\log2$ and all
smaller frequencies. Take $M=\lfloor e^{5/2}X\rfloor$ and a prime
$M+N<Q\le4e^{5/2}X$. Use the same inversion for every $2\le m\le N$.
Here $B$ is the transform of $H$ and $b_m=B(\log m-s)/\sqrt m$.

The inverse transform of the cosine consists of two endpoint masses
$1/2$ at $\pm s$ and the density on $|v|<s$

$$
 \frac{sT^2}4 F(T\sqrt{s^2-v^2}),\qquad
 F(z)=\sum_{k\ge0}\frac{(z^2/4)^k}{k!(k+1)!}\ge\cosh(z/2).
$$

For a direct proof, differentiate in $s$ the identity

$$
 \frac{\sin(s\sqrt{t^2-T^2})}{\sqrt{t^2-T^2}}
 =\frac12\int_{-s}^s e^{itv}
 \sum_{k\ge0}\frac{(T^2(s^2-v^2)/4)^k}{(k!)^2}\,dv .
$$

Expand the series, uniformly convergent with derivatives on compact sets.
The half-integral of $v^{2j}(s^2-v^2)^k$ is
$s^{2j+2k+1}(2j)!4^kk!(j+k)!/(j!(2j+2k+1)!)$ by the beta integral,
giving the identity. The inequality follows from $(2k)!\ge k!(k+1)!$.

Convolve the measure, augmented by a unit atom at zero and divided by
$R$, with $f_b(u)=f(u/b)/b$. For $x=\log m-s$ and $v\in[x,x+1/4]$,
$|v|\le s-1/2$, $s^2-v^2\ge L/2$ and $f_b(x-v)\ge2/3$. Thus
$B(x)\ge sT^2 X/(48R)\ge L^2 X/(24R)$.
The tail is bounded by $2/(Rb^4t^4)$, giving
$|Z_\chi-W_\chi|\le8192L/(RT^3)$.
Parseval now yields $\|y-a\|_2\le24000/(\sqrt X L^{5/2})$.

For every site use the **linear** map
$u_n=\sum_{m^d=n,\ m\ge2}\mu(d)y_m/d$. Applied to $a$, this is exactly
the prime indicator, since on $p^k$ it gives $k^{-1}\sum_{d\mid k}\mu(d)$.
Each power map is injective. The resulting error norm is at most
$\eta_X=24000(1+\log(2L))/(\sqrt X L^{5/2})$. Therefore the purely
quadratic statistic $K_X(r,h)=\sum_{X<n\le2X}u_{n+r}u_{n+h}$ recovers
the integer Gram by rounding. Indeed, writing $A_r$ for the prime column
and $e_r$ for its error, the difference is exactly

$$
 \langle A_r,e_h\rangle+\langle e_r,A_h\rangle+\langle e_r,e_h\rangle
$$

of absolute value at most $2\sqrt X\,\eta_X+\eta_X^2<1/2$. This uses
$O(XL^{3/2})$ zeros and has much smaller absolute response than the
fixed-band design. A proof of $K_X(0,2)>1/2$ cofinally still needs a
signed lower bound. Positive definiteness permits disjoint nonzero masks.

## A smaller level with two parities (paper)

For fixed $0<\delta<1/4$ take $b=\delta/8$, $s=(L+\log2+\delta)/2$,
$T=3\sqrt{2L/\delta}$ in the preceding window. The shifted band is
$[-\delta/2,L+\log2+3\delta/2]$. Set $M=\lfloor2e^{3\delta/2}X\rfloor$.
By the prime number theorem take $e^{2\delta}X<Q<e^{3\delta}X$ prime
for large $X$, so $M+1<2Q$. For $x=\log n-s$, $2\le n\le N$,
eventually $|x|\le s-3\delta/4$. In $|v-x|\le\delta/4$ the spline
has mass at least $1/3$ and $s^2-v^2\ge\delta L/2$. The preceding
density proof gives $B(x)\ge sT^2 X^{3/2}/(24R)$.

Use both parities, omitting the principal character. Even targets are
composite and $Q$ itself is prime. For every other odd target $n\in J$
project by $(\overline{\chi(15)}-\overline{\chi(n)})/(Q-1)$. The missing
principal coefficient is zero. The common terms cancel separately because
neither odd site represents $\pm1$ for large $X$. The full projection is
the sum of $b_m\Lambda(m)$ over $m\equiv n$ minus the sum over
$m\equiv15$ in $[2,M]$. The odd lifts are $n$ and $15$, and
$\Lambda(15)=0$. Subtract the signed contributions of even lifts using
$\Lambda(2^k)=\log2$, with zero for other even lifts. This needs no list
of unknown primes. The row mass is at most two, so the truncation error
is $O_\delta(L/(RT^3))$ against signal $\gg_\delta L^3X/R$.
This allows $Q/X$ arbitrarily near one in leading constant, without
asserting optimality over arbitrary decoders.

## Verification scope

* `DirichletHeightOne.finite_envelope` supplies a general GRH bound over
  all finite sets of zeros with bucket index at least a prescribed integer.
  The original `finite_tail` is its height-one case. The separation
  hypothesis of `sites` now uses $M+N<Q$.
* `positive`, `window_le`, `core_bound`, `inner_integral`, `outer_integral`
  and `transform_lower` give a direct, more conservative lower bound.
  For $T\ge8$, $|u|\le6/5$, the losses in the three factors on $0<t\le1$
  are at most $t^2/4,2t^2/3,18t^2/25$. Their product is at least
  $1-5t^2/3$. Its integral is at least $4/9$, and the absolute integral
  beyond one is at most $1/3$. This gives $B_T(u)\ge1/36$.
* `oscillation_bound` and `zero_tail` prove absolute summability and the
  bound $4D\log(2Q(k+1))/(T^2\cosh^2 T\,(k+1))$ with $k=\lfloor T\rfloor$
  and some absolute $D>0$ under GRH. `conductor_log`, `calibrated_budget`
  and `response_lower` give the sixteenth-response bound for $L\ge32$
  and $T^3\ge55296D$ if $Q\le2000X$. This explains the eventual quantifier.
* `admissible` supplies a prime by Bertrand under the specialized identity
  `ExplicitAt`. `logarithmic_recovery` proves simultaneous accuracy and
  exact shifted Gram recovery. `cofinal_iff` identifies strict positivity
  on unbounded admissible blocks with infinitely many twin primes.
  The numerical cutoff in the paper, Fourier support, specialized explicit
  formula, aggregate refinements and alternate designs are not formalized.
  The open arithmetic obligation is cofinal positivity.
