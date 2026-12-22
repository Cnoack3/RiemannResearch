# Binomial majority in a fixed Mellin window

This extends the [Mellin window calculation](MOBIUS_MELLIN_WINDOWS.md)
and the [polynomial refinement](Analysis/MellinWindowRefinement.lean)
from [3487ccdc](https://github.com/Cnoack3/RiemannResearch/commit/3487ccdc44389319fe480b42d7420234359b329f).
The starting proposal was the user's odd binomial polynomial.
The [Lean module](Analysis/MellinWindowMajority.lean) treats finite recovery,
the explicit degree, the signed finite expansion and the iterated box integrals.
The improved row estimate, Fourier norm asymptotics and lower bounds below are paper
arguments. No distributional assumption on primes is used for recovery.

## 1. Exact signed error and absolute recovery

Let $X>2$, $0\le\eta\le1/8$ and let $P$ be any subset of the primes
in $[X,X(1+\eta)]$. Write $w_p=\log p$, $M=\sum_P w_p$, $D=\sum_P w_p^2$.
All pairs are ordered. Set

$$
u_{pq}=X\log(q/p),\quad s(v)=\operatorname{sinc}^4(\pi v/2),\quad
r_{pq}=s(u_{pq}-2),\quad A_{pq}=\mathbf1_{q=p+2},
\qquad \operatorname{sinc} z=\frac{\sin z}{z},\quad\operatorname{sinc}0=1.
$$

For $d=2m+1$ define
$$
B_d(r)=\sum_{j=m+1}^d {d\choose j}r^j(1-r)^{d-j},\qquad
E_d=\sum_{p,q\in P}w_pw_q B_d(r_{pq}),\qquad
T=\sum_{p,q\in P}w_pw_q A_{pq}.
$$
The polynomial acts before summation. Reflection $j\mapsto d-j$ and the
binomial theorem give $B_d(1-r)=1-B_d(r)$. With $e_{pq}=|r_{pq}-A_{pq}|$,
$$
E_d-T
=\sum_{p,q}w_pw_q(B_d(r_{pq})-A_{pq})
=\sum_{p,q}w_pw_q(1-2A_{pq})B_d(e_{pq}). \tag{1}
$$
This retains both false positives and attenuation of genuine twins.

For $0\le r\le1/6$, bounding the power of $r$ by $r^{d/2}$ gives
$0\le B_d(r)\le 2^d r^{d/2}\le (2/3)^{d/2}$.
The committed estimates `pair_le` and `twin_loss` give respectively
$e_{pq}\le(4\eta)^4\le1/16$ off the target and $e_{pq}\le7\eta^2\le7/64$
on it. Hence
$$
|E_d-T|\le M^2(2/3)^{d/2}.
$$
In the full window $P=[X,9X/8]\cap\mathbb P$, the trivial bounds
$\#P\le2X$, $w_p\le2X$ give $M^2\le(2X)^4$. Taking logarithms yields
the requested sufficient degree
$$
d\ge y_0=\frac{8\log(2X)+2\log3}{\log(3/2)}. \tag{2}
$$
Indeed $4\log(2X)-(d/2)\log(3/2)\le-\log 3$.

**A stronger certificate.** On the majority range $2^d\le4^j$.
Summing the enlarged binomial gives
$B_d(r)\le ((1+3r)/2)^d$ for $0\le r\le1$. In particular (1) gives
$$
|E_d-T|\le M^2(85/128)^d,\qquad
d\ge y_1=\frac{4\log(2X)+\log3}{\log(128/85)}
\quad\Longrightarrow\quad |E_d-T|\le1/3. \tag{3}
$$
The last implication uses the full-window bound. We have $y_1<y_0$
since $(128/85)^2>3/2$. For either $y$ use $2\lceil(y-1)/2\rceil+1$,
which lies in $[y,y+2)$. An unrestricted choice much larger than $y$
need not have logarithmic degree.

For $\log X\ge2$, one twin contributes at least $4$ to $T$. Consequently
$$
T=0\ \Longrightarrow\ E_d\le1/3,\qquad
T>0\ \Longrightarrow\ E_d\ge11/3.
$$
Thus $E_d>1$ is exact detection. The mass itself is approximated to
absolute error $1/3$. The unweighted count can instead be recovered
by using weights $1$ and rounding. For error tending to zero in (3)
add any diverging amount to $y_1$ before rounding. For any qualifying
degree rule, crossings on an unbounded sequence of full windows are
equivalent to infinitely many twins. One direction uses $p\ge X$,
the other $X=p$ for twins with $p\ge16$.

## 2. A smaller degree by summing the gaps

For $0\le e\le1/2$ every term without its binomial coefficient is at most
$e^{m+1}(1-e)^m$. The upper half of the coefficients sums to $4^m$. Thus
$$
 B_{2m+1}(e)\le e[4e(1-e)]^m. \tag{4}
$$
For $h=q-p$, $u_{pq}$ has the same sign and
$8|h|/9\le|u_{pq}|\le|h|$. Only even gaps occur.
At $h=2$, $|u_{pq}-2|\le2/9$. Since $1-\operatorname{sinc} z\le z^2/6$
by integrating $1-\cos(tz)$ for $0\le t\le1$, the error here is
$\le 2\pi^2/243<1/12$. The diagonal vanishes. For $h=2k$, $k\ge2$,
the distance to $2$ is at least $14(k-1)/9$. For $h=-2k$, $k\ge1$,
it is at least $14k/9$. Bounding the sine by one therefore gives
$$
\max_{p,q}e_{pq}\le1/12,\qquad
\max\left\{\sup_p\sum_q e_{pq},\sup_q\sum_p e_{pq}\right\}
\le \frac1{12}+2\left(\frac9{7\pi}\right)^4\zeta(4)<\frac16.
$$
These estimates also hold vacuously for empty windows. Each row or column
has at most one entry per oriented gap. Now $4e(1-e)\le11/36$ and
$2w_pw_q\le w_p^2+w_q^2$. Equations (1) and (4) imply
$$
\boxed{\quad |E_{2m+1}-T|\le\frac D6(11/36)^m.\quad} \tag{5}
$$
In particular, using only the window endpoints one can take
$$
D_0=(X/8+1)\log^2(9X/8),\qquad
m=\left\lceil\frac{\log\max(1,D_0/2)}{\log(36/11)}\right\rceil.
$$
This gives error at most $1/3$ with leading degree
$2\log X/\log(36/11)+O(\log\log X)$. For example, at
$X=10^{12}$ the sufficient odd degrees from (2), (3) and (5) are
$565$, $281$ and $55$, respectively.

## 3. The signed Fourier formula

Use $\widehat f(\xi)=\int f(v)e^{-2\pi i\xi v}\,dv$ and put
$b=2\mathbf1_{[-1/4,1/4]}$. The inverse transform of $b$ is
$\operatorname{sinc}(\pi v/2)$. Define $K_d=B_d\circ s$ and
$H_d=\widehat K_d$. Expanding $(1-r)^{d-j}$ gives
$$
 B_d(r)=\sum_{j=m+1}^d\sum_{\ell=0}^{d-j}
 (-1)^\ell{d\choose j}{d-j\choose\ell}r^{j+\ell}
 =\sum_{k=m+1}^d c_k r^k,
\qquad
 c_k=(-1)^{k-m-1}{d\choose k}{k-1\choose m}.
$$
Indeed the coefficient equals $\binom dk\sum_{j=m+1}^k
(-1)^{k-j}\binom kj$ and Pascal's identity telescopes the sum.
In particular the degree is exactly $d$. Thus
$$
 H_d(\xi)=\sum_{k=m+1}^d c_k b^{*4k}(\xi),\qquad
 \widehat{K_d(\cdot-2)}(\xi)=e^{-4\pi i\xi}H_d(\xi). \tag{6}
$$
All convolutions have integral one. The term with index $k$ is supported
on $[-k,k]$. Only $k=d$ contributes on $d-1<|\xi|<d$, where its spline
is strictly positive before multiplication by $c_d$. Hence the bandwidth
is exactly $d$. For $F(t)=\sum_{p\in P} w_p p^{it}$ set
$S(\xi)=F(2\pi X\xi)$ and $W_d(\xi)=H_d(\xi)\cos(4\pi\xi)$. Inversion and
evenness give the exact identities
$$
\begin{aligned}
 E_d&=\int_{-d}^d W_d(\xi)|S(\xi)|^2\,d\xi
     =\int_{-d}^d W_d(\xi)(|S(\xi)|^2-D)\,d\xi\\
 &=\frac1{2\pi X}\int_{|t|\le 2\pi Xd}
 H_d\left(\frac{t}{2\pi X}\right)\cos(2t/X)(|F(t)|^2-D)\,dt .
\end{aligned} \tag{7}
$$
Indeed $\int W_d=K_d(-2)=0$. The phase is essential. The signed
multiplier has both signs even for $d=1$. For $m\ge1$, $H_d$ itself has
both signs, since $K_d(v)=1-O(v^{2m+2})$ near zero, $\int H_d=1$, and
$\int \xi^{2j}H_d(\xi)d\xi=0$ for $1\le j\le m$ by differentiation.
The angular Mellin cutoff is $O(X\log X)$ with the stated degree choices.

## 4. Coefficient norms and the actual Fourier norm

The exact monomial budget is
$$
 L_d=\sum_k |c_k|=(-1)^{m+1}B_d(-1)
 \le\sum_{j=m+1}^d {d\choose j}2^{d-j}\le3^d .
$$
All collected monomial terms at $-1$ have the same sign. The original
binomial terms alternate, so their absolute sum only gives an upper
bound (for instance $5<7$ at $d=3$). Direct differentiation telescopes to
$$
 B'_d(r)=A_m[r(1-r)]^m,\qquad A_m=(2m+1){2m\choose m}.
$$
Consequently $L_d=A_m\int_0^1 [t(1+t)]^m dt
\sim 4\cdot8^m/(3\sqrt{\pi m})$. For the asymptotic apply Stirling and
substitute $t=1-z/m$. After factoring $2^m/m$, the integrand converges
to $e^{-3z/2}$ and is dominated by this exponential on $0\le z\le m$.
The Bernstein coefficients are zeros and ones.

Let $a\in(0,2)$ be the solution of $s(a)=1/2$. Then
$$
\boxed{\quad
\|H_d\|_1=\frac{2}{\pi^2}\log d+O(1),\quad
\|H_d\|_\infty=2a+O(d^{-1/2}),\quad
\|H_d\|_2^2=2a+O(d^{-1/2}).\quad} \tag{8}
$$
These norms are unchanged by the complex phase in (6) and bound the
corresponding norms of $W_d$. The $L^1$ norm is also invariant under
the physical change of variables with its Jacobian.

**Proof.** The sinc is strictly decreasing from 1 to 0 on $[0,\pi]$
by differentiating $\sin x-x\cos x$. Thus $s$ crosses $1/2$ once on
$[0,2]$ with nonzero derivative. By compactness,
$|s(v)-1/2|\ge c|v-a|$ there for some $c>0$.
For $r\le1/2$, $B_d(r)\le [4r(1-r)]^{d/2}$ by bounding each term
without its coefficient by $[r(1-r)]^{d/2}$. Using reflection, the
error from the step at $1/2$ is at most $\exp(-2d(r-1/2)^2)$.
For $|v|\ge2$, $s(v)\le\pi^{-4}$ and $s(v)\ll |v|^{-4}$.
There the integrated error is exponentially small by extracting one
factor $4s(v)$ from $(4s(v))^{d/2}$ for $d\ge3$. Hence
$$
\|K_d-\mathbf1_{[-a,a]}\|_1\ll d^{-1/2}.
$$
This proves the last two statements of (8) by nonnegativity, $K_d\le1$
and Plancherel.

For the first, $\|K_d''\|_1\ll\sqrt d$. Indeed $s''\in L^1$,
$s'\in L^\infty\cap L^2$, and $\max_{[0,1]} B'_d=A_m4^{-m}\ll\sqrt d$.
This bounds the term $B'_d(s)s''$. For $B''_d(s)(s')^2$ on $[0,2]$,
change variables through $s$ and bound by
$\|s'\|_\infty\int_0^1|B''_d(r)|dr\le2\|s'\|_\infty\max B'_d$
using unimodality. Reflect on $[-2,0]$. Outside, $|B''_d(r)|$ is
uniformly bounded for $0\le r\le\pi^{-4}$ by the differentiated
formula and geometric decay. Two integrations by parts now give
$|H_d(\xi)|\ll\sqrt d/\xi^2$. For $|\xi|\le\sqrt d$ replace $H_d$ by
$\sin(2\pi a\xi)/(\pi\xi)$ with uniform error $O(d^{-1/2})$.
The total replacement cost and the omitted tail each have bounded
$L^1$ norm. The mean of $|\sin|$ is $2/\pi$, so integration against
$1/|\xi|$ up to $\sqrt d$ gives (8).

## 5. What remains under RH

Take the full window, $Y=X/8$, $I(t)=\int_X^{X+Y}x^{it}dx$, and
a qualifying degree $d\to\infty$. Consider the signed residual
$$
 \mathcal R_X=\frac1{2\pi XY}\int_{|t|\le2\pi Xd}
 W_d(t/(2\pi X))|F(t)-I(t)|^2\,dt .
$$
Writing $I_X(\xi)=I(2\pi X\xi)$, the starting equality is
$$
 E_d=Y\mathcal R_X+2\Re\int W_d S\overline{I_X}\,d\xi
                         -\int W_d |I_X|^2\,d\xi .
$$
With the RH estimate $\vartheta(x)=x+O(\sqrt x\log^2x)$
([Schoenfeld, 1976, Theorem 10](https://doi.org/10.1090/S0025-5718-1976-0457374-X)),
one obtains
$$
 \frac{E_d}{Y}=\frac{17}{16}H_d(0)+\mathcal R_X
                +O(X^{-1/2}\log^2 X)
              =\frac{17a}{8}+\mathcal R_X+o(1). \tag{9}
$$
Only the prime number theorem is needed for the last equality.

To verify uniformity in $d$, set $J(v)=(K_d(v-2)+K_d(v+2))/2$.
The inequality $B_d(r)\le2r$ follows by bounding the indicator of
$j>d/2$ by $2j/d$ and summing. Thus $J(v)\ll(1+|v|)^{-4}$ uniformly,
and $\int J=H_d(0)$. For $X\le z\le X+Y$, change variables $x=z e^{v/X}$
to get
$$
 \int_X^{X+Y} J(X\log(x/z))\,dx
 =\frac zX H_d(0)+O\left(X^{-1}+(1+\rho(z))^{-3}\right),
\quad \rho(z)=\min(z-X,X+Y-z).
$$
The first error uses the finite first absolute moment, the second
the two omitted tails, since $X|\log(x/z)|\ge8|x-z|/9$ on the window.
Integrate against $dz$ for the continuum term and $d\vartheta(z)$ for
the mixed term. The errors are $O(1)$ and $O(\log X)$ by integer spacing.
Partial summation replaces $\int (z/X)d\vartheta(z)$ by
$\int(z/X)dz=17Y/16$ at RH cost $O(\sqrt X\log^2X)$, including endpoints.
This avoids any frequency-uniform twisted prime number theorem.

Equation (9) gives $\liminf\mathcal R_X\ge-17a/8$ by nonnegativity.
A strict $\limsup\mathcal R_X>-17a/8$ would give positive normalized
twin mass along a subsequence. It is stronger than mere infinitude.
Indeed $\mathcal R_X=T/Y-17a/8+o(1)$. For sparse twins retain the
exact threshold in (7). No $o(1)$ estimate for $E_d/Y$ alone can
resolve that unit threshold.

### How much cancellation occurs for the actual primes?

Writing $x_\pm=\max(\pm x,0)$, we have
$$
 \int |W_d|\,|S|^2\,d\xi\sim\frac{4}{\pi^3}D\log d,\qquad
 \int (W_d)_\pm |S|^2\,d\xi\sim\frac{2}{\pi^3}D\log d. \tag{10}
$$
Here $X,d\to\infty$ with an error budget at most $1/3$.
They measure the cancellation cost before diagonal subtraction.

**Proof.** Let $T_L(\xi)=(1-|\xi|/L)_+$ for $L\ge1$. For fixed
$\beta\in\mathbb R$ expand
$$
 \int T_L(\xi)e^{2\pi i\beta\xi}|S(\xi)|^2d\xi
 =L\sum_{p,q} w_p w_q
   \operatorname{sinc}^2(\pi L(\beta+u_{pq})).
$$
For $\beta=0$ this equals $LD+O(D/L)$ by gap spacing, summing
$1/h^2$ over nonzero gaps and using $2w_pw_q\le w_p^2+w_q^2$.
In particular $\int_{-L}^L |S|^2\ll LD$ by comparison with $2T_{2L}$.
For fixed $\beta\ne0$ the integral is $o(LD)$ jointly as $X,L\to\infty$.
Indeed the same summable bound handles $|h|>3|\beta|+3$.
For each remaining $h\ne0$ use $u_{pq}=h/(p/X)+O_h(1/X)$.
For fixed small $\delta>0$ the possible $p/X$ with
$|\beta+u_{pq}|\le\delta$ lie in an interval of length $O_h(\delta)$
for large $X$. Their total product weight is
$O_h(\delta D)+o(D)$ by the prime number theorem and $D\sim Y\log X$.
Outside, the square costs $O((L\delta)^{-2})$. The zero gap is
nonresonant. Let $\delta\downarrow0$.

The number $a$ is irrational. Otherwise $\sin(\pi a/2)$ would be
algebraic and the defining equation would make $\pi$ algebraic.
Uniform approximation on the two-torus by trigonometric polynomials
therefore yields, for $f(\xi)=|\sin(2\pi a\xi)\cos(4\pi\xi)|$,
$$
 \int T_L f |S|^2\sim(4/\pi^2)LD.
$$
Only the constant Fourier mode survives. Put $R=\sqrt d$. By the two
estimates for $H_d$ in the proof of (8) and the interval bound above,
$$
 \int |W_d| |S|^2
 =\frac1\pi\int_{1\le|\xi|\le R}\frac{f(\xi)|S(\xi)|^2}{|\xi|}d\xi+O(D)
 =\frac2\pi\int_1^R\left(\int T_L f |S|^2\right)\frac{dL}{L^2}+O(D).
$$
The tail beyond $R$ costs $O(D)$ by dyadic summation. For the second
equality $2\int_1^R T_L(\xi)dL/L^2=1/|\xi|-2/R+|\xi|/R^2$ on the annulus,
and the contribution from $|\xi|<1$ is $O(D)$. Integrating the joint
asymptotic gives the first claim of (10). Finally $T\le D$ by the
two-square inequality and at most one partner in each direction,
so the signed difference is $O(D)$, proving the second.

### A limitation of the one-variable estimate

Give mass $6$ to each integer $1\bmod 6$ in the window. Its summatory
function is $x+O(1)$, its support is odd and it has no pairs at
distance two. The recovery and mixed-term arguments still apply
with these weights, so $\mathcal R_X\to-17a/8$. This only tests
deductions from a summatory bound. It is not a model of every
arithmetic consequence of RH.

## 6. A one-sided test with bandwidth proportional to X

There is a way to reduce the bandwidth further when only a sufficient
condition is sought. All non-target pairs have $u\le0$ or $u\ge32/9$.
Set $A=16/9$, fix $\tau>9/32$, and put
$$
 g(\xi)=\frac{\pi}{2\tau}\cos(\pi\xi/\tau)\mathbf1_{|\xi|\le\tau/2},
 \qquad f(v)=\int g(\xi)e^{2\pi i\xi v}d\xi
             =\frac{\cos(\pi\tau v)}{1-4\tau^2v^2},\qquad
 L(v)=(1-v^2/A^2)f(v)^2 .
$$
Use the continuous values at the two removable singularities.
Since $g$ is a probability density, $|f|\le1$. Hence
$L(u_{pq}-A)\le A_{pq}$, including the diagonal where $L(-A)=0$.
Its replacement energy $E_L$ satisfies $E_L\le T$. Thus $E_L>0$
suffices in a single window, but negative sidelobes can mask twins.

The continuous compactly supported $g$ has distributional second
derivative $-(\pi/\tau)^2g$ plus two atoms of mass $\pi^2/(2\tau^2)$
at the endpoints. Consequently
$$
 \widehat L=g*\left(g+\frac{g''}{4\pi^2 A^2}\right)\ge0,\qquad
 \|\widehat L\|_1=1,\quad
 \widehat L(0)=\frac{\pi^2}{8\tau}\left(1-\frac1{4A^2\tau^2}\right)>0.
$$
Indeed the coefficient of $g$ in parentheses is positive and the atoms
do not contribute at zero after convolution. The support is $[-\tau,\tau]$.
The actual real multiplier is $\widehat L(\xi)\cos(2\pi A\xi)$,
with zero integral. For $\tau=1/3$ the cutoff is $2\pi X/3$.
Formula (9) holds with $\widehat L(0)$ and the new residual, since
$L(v)\ll_\tau(1+|v|)^{-2}$. In the mixed-term proof the pointwise
error becomes $O_\tau(X^{-1}\log X+(1+\rho(z))^{-1})$, costing
$O_\tau(\log^2 X)$ against prime weights. Thus even for this fixed
band the open sufficient inequality is
$$
\limsup_{X\to\infty}\mathcal R_{X,L}>-\frac{17}{16}\widehat L(0).
$$
The constant $9/32$ is a barrier for continuous minorants nonpositive
outside $(0,32/9)$ with quadratic decay and positive integral. Indeed
periodize such a function with period $32/9$. If its continuous Fourier
transform is supported in $[-9/32,9/32]$, all nonconstant Fourier
coefficients of the periodization vanish, including the support endpoints.
At zero all summands are nonpositive. This forces a nonpositive integral.
The argument concerns this geometric class of minorants only.

## 7. Trading bandwidth for residue classes

One may also keep two-sided recovery and split the spectrum by an even
modulus $B$ with $2<B<X$. Retain
only $q\equiv p+2\bmod B$, and use
$K_d(2(u_{pq}-2)/B)$ as the new response. No target is lost.
A twin has $|(u_{pq}-2)/B|\le2/(9B)\le1/9$. For a retained non-twin
$h=2+jB$, $j\ne0$, the gap bounds give
$|(u_{pq}-2)/B|\ge8/9-2/(9B)\ge7/9$.
Thus before applying majority the twin loss is at most $2\pi^2/243$
and the off-target value is at most $(9/(7\pi))^4$. The same certificate
(3) holds, with the omitted pairs contributing zero to the error.

Let $F_a(t)$ denote the restriction of $F$ to $a\bmod B$ and
$\mathcal A_B=\{a\bmod B:(a(a+2),B)=1\}$. Denote the new energy by
$E_{d,B}$. By (6),
$$
 \frac{E_{d,B}}Y=\frac{B}{4\pi XY}\int_{|t|\le4\pi Xd/B}
 H_d\left(\frac{Bt}{4\pi X}\right)
 \Re\left(e^{-2it/X}\sum_{a\in\mathcal A_B}
 \overline{F_a(t)}F_{a+2}(t)\right)dt . \tag{11}
$$
There is no same-prime diagonal for $B>2$.

**A positive low band with polylogarithmic cutoff per progression.**
Take $Q=X/\log^2X$, $U=(\log X)^{1/6}$, $d\asymp\log X$ satisfying (3).
There exists an even $B\in[Q,2Q]$ for which the contribution of
$|t|\le U$ to (11) equals
$$
 \frac{17}{16}\,a_*\,\frac{B|\mathcal A_B|}{\varphi(B)^2}+o(1),
 \qquad s(a_*)=1/2,\quad 0<a_*<2 . \tag{12}
$$
Here $a_*$ denotes the crossing $a$ of Section 4. The arithmetic factor is
$2\prod_{\ell\mid B,\ \ell>2,\ \ell\ {\rm prime}}(1-1/(\ell-1)^2)$
by the Chinese remainder theorem, uniformly bounded away from zero.
The cutoff in (11) is $O(\log^3 X)$ per progression.

**Proof.** Use the Barban–Davenport–Halberstam theorem in Gallagher's
form, as stated in [C. Hooley, ICM Vancouver 1974, vol. 1, §3, Theorem 2,
p. 360](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1974.1/ICM1974.1.ocr.pdf#page=416).
For $y$ between $X-1$ and $9X/8$, it gives
$$
 \sum_{B\le2Q}\sum_{a\bmod B}^*
 |\vartheta(y;B,a)-y/\varphi(B)|^2\ll X Q\log X .
$$
The star restricts to reduced classes. Use the left limit at $X$ to
include the first endpoint. Partial summation with $x^{it}$ and the
triangle inequality in the joint Euclidean norm over $(B,a)$ bound the
same sum for $F_a(t)-I(t)/\varphi(B)$ by $O((1+|t|)^2 X Q\log X)$.
The derivative costs at most $|t|\int_X^{9X/8}dx/x$. Integrate in $t$
and average over the $\gg Q$ even moduli in the interval to select
one with
$$
 \frac{B}{XY}\int_{-U}^{U}\sum_a^*
 |F_a(t)-I(t)/\varphi(B)|^2dt
 \ll\frac{B U^3\log X}{X}\ll(\log X)^{-1/2}.
$$
On the admissible classes the analogous normalized squared norm of
$I/\varphi(B)$ is bounded by the arithmetic factor and
$\int |I|^2dt=2\pi(17/16)XY$ by Plancherel in $\log x$. Therefore
Cauchy–Schwarz and (8) permit both replacements in (11) with total
cost $o(1)$. Uniformly on the low band, the phase tends to one
and $H_d(Bt/(4\pi X))=2a_*+o(1)$ by the uniform box approximation.
The omitted continuum tail is $O(X^2/U)$ by explicit integration of
$I$. This proves (12).

The saving comes with a growing family of progressions. Their signed
shifted products above $U$ remain uncontrolled. The variance estimate
used in (12) alone gives no strict margin there. This illustrates why
a smaller frequency interval, even with a positive low band, still
leaves a two-prime problem.

## Formal scope

The finite results use no RH. In the namespace
`RiemannResearch.Analysis.TwinMellinWindow` the declarations
`majority_complement`, `majority_tilt`, `majority_error` and
`majority_sixth` give the scalar inequalities. The signed discrepancy is
`majorityEnergy_error_identity`. The estimates `majorityEnergy_error`,
`majority_full_error`, `majority_degree_comparison`, `odd_degree_exists` and
`majority_detection` give (2)–(3) and the unit threshold. The finite
sum `signedLift` represents the uncollected expansion leading to (6).
`majority_synthesis` accepts the power energies as inputs over exactly
$d/2<k\le d$, and `signedLift_bound` and `liftMass_le` control their
absolute coefficient budget. The unconditioned identity
`majority_box_integral` realizes those inputs by iterating the cosine
integral over $4k$ independent box coordinates, using `boxCos_eval`.
Collecting into one spline density, the asymptotic norm estimates,
and the lower-bound analysis are paper proofs.
The open step is an independent lower bound on unbounded windows.
