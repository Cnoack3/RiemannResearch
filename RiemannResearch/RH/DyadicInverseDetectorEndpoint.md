# A longer inverse prefix and a weaker condition for the slope-two detector

Fix the smooth flat Möbius mollifier $M$ and the finite inverse $Q$ of the [dyadic Ingham argument](../INGHAM_DYADIC_ONE_LOG_20261125.md). Write $S$ for the height, $L=\log S$, $J_S=[2S/3,3S]$, $m_n=\mu(n)f(\log n/L)$, and $Q_U(s)=\sum_{n\le U}q_n n^{-s}$. The taper $f$ is one through exponent $\lambda>0$ and zero beyond $\nu<1/22$. All constants below can depend on the fixed taper. Bounds for varying $U$ use the same inverse coefficients at that $S$.

On the critical line the actual product through $U$ satisfies
$$
  \int_{J_S}|\zeta M Q_U-1|^2\,dt\ll S,\qquad
  U\le S^\kappa,\quad \kappa+\nu<207/389.
  \tag{1}
$$
This paper deduction uses Corollary 1.3 of Pascadi’s November 2026 preprint. The peer-reviewed Bettin–Chandee–Radziwiłł theorem gives (1) with $\kappa+\nu<17/33$. A small fixed $\nu$ may be chosen by performing the original flat-mollifier construction in a small compact subinterval of $(0,1/22)$. The parameter restricted by the twist theorem is the **total length exponent** $\kappa+\nu$. The $O(S)$ bound is uniform in $U$ after fixing that margin. [Pascadi, Corollary 1.3](https://arxiv.org/html/2611.34917v1#S1.SS2) · [Bettin–Chandee–Radziwiłł, Theorem 1](https://arxiv.org/pdf/1411.7764) · [Baluyot, Theorem 1.3](https://sieg-baluyot.github.io/criticalline.pdf#page=4)

## The arithmetic term for the actual inverse

Let $b=m*q_{\le U}$ be the coefficients of $B=M Q_U$, where $*$ denotes Dirichlet convolution, let ${\bf1}(n)=1$, let $Dc(n)=c(n)\log n$, and write $b'=Db/L$. Both sequences have a fixed divisor-function majorant for $1\le U\le S$. We first show, for each fixed $C\ge 1$,
$$
 E_c(S^C):=\sum_{n\le S^C}\frac{|({\bf1}*c)(n)|^2}{n}\ll_C1
 \qquad(c=b,b').
 \tag{2}
$$
For $b$ factor ${\bf1}*b=({\bf1}*m)*q_{\le U}$. For $b'$, the logarithmic derivative of convolution gives
$$
 {\bf1}*b'=({\bf1}*(Dm/L))*q_{\le U}
             +({\bf1}*m)*(Dq_{\le U}/L).
$$
The first factor in the first term uses the taper $x f(x)$, which has a smooth compactly supported extension. Its Fourier density is Schwartz. The Fourier expansion of the divisor sum against $\mu$ produces the same prime-power majorant $\prod_{p\mid n}|1-p^{it/L}|$ as for $f$. In the second term $|Dq_{\le U}(n)|/L\le |q_{\le U}(n)|$. In each convolution, dropping the sharp cutoff after taking absolute values gives a finite mixture of fixed convolutions of the positive multiplicative majorants in the dyadic note. Their squared reciprocal sums on $n\le S^C$ are bounded by a polynomial in the Fourier parameters. Minkowski and the Schwartz weights give (2). This argument holds through $U=S$. [Dyadic note, coefficient bounds](../INGHAM_DYADIC_ONE_LOG_20261125.md#3-coefficient-energy-including-the-sharp-inverse-cutoff)

Put $[d,e]=\operatorname{lcm}(d,e)$ and define
$$
 G(c,h)=\sum_{d,e}\frac{c_d\overline{h_e}}{[d,e]},\qquad
 K(c)=\sum_{d,e}\frac{c_d\overline{c_e}\log[d,e]}{[d,e]}.
$$
Because $(d,e)=\sum_{r\mid d,e}\varphi(r)$, $G(c,h)$ is the inner product of the vectors $(\sqrt{\varphi(r)}\sum_{r\mid d}c_d/d)_r$ and the corresponding vector for $h$. In particular $G(c,c)\ge0$ and Cauchy–Schwarz applies. If $Y$ exceeds all the lcms, expanding (2) and evaluating each harmonic sum gives
$$
 E_c(Y)=(\log Y+\gamma)G(c,c)-K(c)
      +O\!\left(Y^{-1}\Big(\sum_d|c_d|\Big)^2\right).
 \tag{3}
$$
Here $\gamma$ denotes Euler’s constant. The error follows from
$H_{\lfloor Y/[d,e]\rfloor}=\log(Y/[d,e])+\gamma+O([d,e]/Y)$.
The length of $c$ is at most $S^{1+\nu}$ even for the full inverse, and $|c_d|\ll_\epsilon d^\epsilon$. Taking $Y=S^5$ and $Y=S^6$ in (3) therefore gives bounded errors. Subtracting the two evaluations and using (2) yields
$$
 G(c,c)\ll L^{-1},\qquad |K(c)|\ll1,\qquad |G(b',b)|\ll L^{-1}.
$$
For the second inequality substitute back into (3). For the third use the positive semidefinite form $G$.

The explicit integrand in the main term of the twisted second moment is
$$
 \begin{aligned}
 \mathcal M_b(t)
 &=\sum_{d,e}\frac{b_d\overline{b_e}}{[d,e]}
       \left(\log\frac{t(d,e)^2}{2\pi de}+2\gamma\right)\\
 &=(\log(t/(2\pi))+2\gamma)G(b,b)+2L\,\Re G(b',b)-2K(b).
 \end{aligned}
$$
The equality uses $(d,e)[d,e]=de$. Each term in the last line is $O(1)$ for $t\asymp S$. This signed arithmetic estimate is uniform through $U=S$.

## An elementary head bound from fourth moments

The same coefficient argument gives a second proof through
$X=\lfloor\sqrt S\log S\rfloor$, for any fixed admissible taper.
Put $a=q\mathbf1_{n\le X}$ and $c=a*a$. Inserting the divisor
count $\tau(n)$ in the positive reciprocal-energy argument multiplies
each prime-power local bound by $e+1$ at $p^e$. The bounded Euler
product and prime-power dyadic estimate persist: the factors have
polynomial growth in $e$, the single-prime-power bound for $e=1$
changes by a constant, and the sum for $e\ge2$ converges.
Consequently $\sum \tau(n)|a_n|^2/n\ll1$. For $\sqrt X<n\le X$
the log-weighted dyadic bound gives $\sum_{N<n\le 2N}\tau(n)|q_n|^2
\ll N/\log N$. This use on shorter blocks follows from the same
$\log n=\sum_{p^e\parallel n} e\log p$ proof, valid through $2N\le S^C$
with its prime-power supremum uniform in the dyadic scale. Up to
$\sqrt X$ the reciprocal estimate costs $O(\sqrt X)$.
Thus $\sum \tau(n)|a_n|^2\ll X/\log X$ at this cutoff.

Cauchy--Schwarz on each product fiber and $\tau(ij)\le\tau(i)\tau(j)$
give $\sum_k|c_k|^2\le (\sum_n\tau(n)|a_n|^2)^2$.
Applying the same inequality to $a_n/\sqrt n$ gives
$\sum_k|c_k|^2/k\ll1$.
The Montgomery--Vaughan bound for $Q_X^2$ now yields
$$
  \int_{J_S}|Q_X|^4\,dt\ll S+(X/\log X)^2\ll S.
$$
Baluyot’s mollified fourth moment, transferred to the flat taper by the
dyadic note, gives the centered mixed second moment by Cauchy--Schwarz.
[Montgomery and Vaughan, Hilbert’s Inequality](https://doi.org/10.1112/jlms/s2-8.1.73) · [Finite mean-square estimate](../Analysis/InghamCoefficientMeanSquare.lean)

## The final inverse coefficients also satisfy the strong bound

Let $\sqrt S\le H\le S/2$ and let $R_H=Q_S-Q_{S-H}$. Shiu's short-interval theorem gives the local estimates
$$
 \sum_{S-H<n\le S}|q_n|^j\ll H/L\qquad(j=1,2).
$$
Here is the uniformity needed to apply it to this height-dependent inverse. Each positive Fourier majorant $h=b_{t_1}*\cdots*b_{t_k}$ in the original coefficient proof is multiplicative, with $b_t(p^e)=|1-p^{it/L}|\le2$ for $e\ge1$. Consequently $h\le d_{2k}$ and $h^2\le d_{(2k)^2}$. The latter inequality follows prime by prime by pairing two ordered factorizations using a nonnegative integer matrix with their prescribed row and column sums and choosing one such matrix for each pair. Put $\tau=1+\max |t_i|$. At primes, $h(p)\ll_k\min(1,\tau\log p/L)$. For $j=1,2$, splitting at $\exp(L/\tau)$ and applying Chebyshev’s estimate below the split and Mertens’ prime reciprocal estimate above it gives $\sum_{p\le S}h(p)^j/p\ll_k 1+\log(2+\tau)$. In Shiu’s inequality with modulus one, the $-1$ in the prime sum supplies $1/L$. Its constant depends only on the fixed divisor majorant and the lower power bound for $H$. The remaining polynomial in $\tau$ is integrable against the Schwartz transforms. Triangle inequality for $j=1$ and Minkowski in the finite $\ell^2$ sum for $j=2$ give the displayed estimates. [Shiu, *A Brun–Titchmarsh theorem for multiplicative functions*](https://doi.org/10.1515/crll.1980.313.161) · [Koukoulopoulos, Theorem 20.3](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

Since $n\asymp S$ in this interval,
$$
 \sup_t |R_H(1/2+it)|\ll \frac{H}{\sqrt S\,L},\qquad
 \int_{J_S}|R_H|^2\,dt\ll H/L.
$$
The first bound is the coefficient triangle inequality. For the second, Montgomery–Vaughan gives $\ll\sum_{S-H<n\le S}(S+n)|q_n|^2/n$. Multiplying the second estimate by the square of the first and using Cauchy–Schwarz with $\int_{J_S}|\zeta M|^4\ll S$ yields
$$
 \int_{J_S}|R_H|^4\,dt\ll \frac{H^3}{S L^3},\qquad
 \boxed{\int_{J_S}|\zeta M R_H|^2\,dt\ll (H/L)^{3/2}.}
$$
In particular the last $H=\lfloor S^{2/3}L\rfloor$ coefficients have strong mixed moment $O(S)$, and $H=o(S^{2/3}L)$ in the stated range yields $o(S)$. There is also a saving at order $4/3$ on the entire last octave: taking $H=S/2$ and combining the second-moment bound for $R_H$ with the mollified fourth moment gives $\int_{J_S}|\zeta M R_{S/2}|^{4/3}\ll S/L^{2/3}$.

## A short-interval mean square for the terminal coefficients

Put $J=[2S/3,3S]$, $L=\log S$, and $D=S/H$, where $S^\alpha\le H\le S/2$ and $\alpha>0$ is fixed. Write
$$
 R(t)=\sum_{S-H<n\le S}q_n n^{-1/2-it},\qquad
 E_H=\sum_{S-H<n\le S}|q_n|^2.
$$
The short-interval coefficient estimate gives $E_H\ll_\alpha H/L$. The following weighted estimate uses only this second coefficient sum. For integrable $w\ge0$ on $J$, set
$$
 A_w(D)=\sup_{\substack{I\subset J\ \mathrm{interval}\\ |I|\le D}}\int_I w(t)\,dt .
$$
Then
$$
 \int_J w(t)|R(t)|^2\,dt\ \ll\ \frac{E_H}{D}\,A_w(D).
 \tag{C1}
$$

**Proof.** Remove the common oscillation by writing $U(t)=S^{it}R(t)$. Each frequency of $U$ is $\log(S/n)\in[0,2H/S]$. The mean-value inequality for Dirichlet polynomials on $J$ gives
$$
 \int_J |U|^2\ll E_H,\qquad
 \int_J |U'|^2\ll D^{-2}E_H.
$$
Indeed the common factor has unit modulus, the coefficient in $U'$ acquires $i\log(S/n)$, and the mean-value upper bound for either polynomial is $\ll (|J|+S)\sum |a_n|^2/n$ for its respective numerators $a_n$. Here $n>S/2$. [Montgomery–Vaughan, Hilbert's inequality](https://doi.org/10.1112/jlms/s2-8.1.73)

Partition $J$ into $m=\lceil |J|/D\rceil$ equal intervals of length $\delta=|J|/m$, so $D/2\le\delta\le D$. In each interval $I$, choose $t_I$ with $|U(t_I)|^2\le\delta^{-1}\int_I |U|^2$. The fundamental theorem of calculus and Cauchy–Schwarz give
$$
 \sup_I |R|^2=\sup_I |U|^2
 \le 2\delta^{-1}\int_I |U|^2+2\delta\int_I |U'|^2.
$$
Sum over the partition and multiply by $A_w(D)$ to obtain (C1).

Take $w(t)=|\zeta(1/2+it)|^2$. Bourgain and Watt's Theorem 3 gives $\int_{t-V}^{t+V}w\ll_\varepsilon V\log t$ for $V=t^{\theta+\varepsilon}$, where $\theta=1273/4053$. For $t\in J$, these radii are comparable to $S^{\theta+\varepsilon}$. Any $I\subset J$ of length $\le D$ can be covered by $O_\varepsilon(1+D/S^{\theta+\varepsilon})$ such intervals, with centers in $I$. Positivity therefore gives $A_w(D)\ll_\varepsilon (D+S^{\theta+\varepsilon})L$. [Bourgain–Watt, Theorem 3](https://arxiv.org/html/1505.04161v1#S1)

For the detector's fixed smooth mollifier $M$, with coefficients bounded by the fixed taper norm and support $n\le S^\nu$, we have $\|M(1/2+i\,\cdot)\|_\infty\ll_f S^{\nu/2}$. Applying (C1) gives
$$
 \int_J |\zeta(1/2+it)M(1/2+it)R(t)|^2\,dt
 \ll_{\alpha,\varepsilon,f}
 S^\nu\big(H+H^2 S^{\theta+\varepsilon-1}\big).
 \tag{C2}
$$
In particular the contribution is $o(S)$ for $S^\alpha\le H\le S^h$ and every fixed $h<1-(\theta+\nu)/2$, since $\nu<1/22<\theta$. If the taper may be chosen for the desired exponent, fix a sufficiently small $\nu>0$ before letting $S$ grow. The proof then covers every fixed
$$
 h<1-\frac{1273}{8106}=\frac{6833}{8106}=0.842955835\ldots .
$$
For a prescribed taper the bound retains its loss $\nu/2$. This estimate controls the indicated terminal interval of the inverse coefficients. The earlier part of the same polynomial still enters the full detector moment.

## The physical interval and the remaining strong estimate

Cover $J_S$ by positive plateaus of finitely many smooth nonnegative weights $w_j(t/T_j)$ supported in $[T_j,2T_j]$, with $T_j\asymp S$. The coefficients satisfy the twist theorem's $d^{o(1)}$ condition uniformly. Extend by zero to a fixed exponent strictly between $\kappa+\nu$ and the paper’s threshold. The integrated arithmetic term is $O(S)$ by (3), and the published error is $O(S^{1-\delta})$ for some $\delta>0$ depending on that margin. Positivity bounds the integral of $|\zeta M Q_U|^2$ on $J_S$; the inequality $|z-1|^2\le 2|z|^2+2$ proves (1).

At full length choose $H=\lfloor S^h\rfloor$ with $1/2<h<1-(1273/4053+\nu)/2$, any admissible prefix $U$ above and put
$$
 F=\zeta M Q_S-1,\quad
 f_0=\zeta M(Q_U+R_H)-1,\quad
 g=\zeta M(Q_{S-H}-Q_U).
$$
For large $S$ the two controlled intervals are disjoint. By the two estimates $\int_{J_S}|f_0|^2\ll S$. Since $F=f_0+g$, the strong estimate $\int_{J_S}|F|^2\ll S$ is equivalent to $\int_{J_S}|g|^2\ll S$ by the triangle inequality in both directions. For example, $\nu=0.001$ allows $U=\lfloor S^{0.53}\rfloor$ and $H=\lfloor S^{0.84}\rfloor$. Only the **middle coefficients** $U<n\le S-H$ occur in this remaining test. The full inverse $Q_S$ is restored before the contour shift, so the gap in $F$ extends through $S$.

Another exact formulation concerns the signed remainder on the sharp interval. With $b=m*q_{\le S}$, define
$$
 \mathcal R_S=\int_{J_S}|\zeta(1/2+it)M(1/2+it)Q(1/2+it)|^2\,dt
                    -\int_{J_S}\mathcal M_b(t)\,dt .
$$
The full strong estimate is equivalent to the one-sided bound $\mathcal R_S\ll S$ (that is, $\mathcal R_S\le CS$). Indeed the explicit subtracted term has absolute value $O(S)$, the square integral is nonnegative, and centering by one preserves an $O(S)$ bound. The same reasoning supplies the lower bound $\mathcal R_S\ge-CS$. This is a definition at full length, so the stated equivalence requires no extrapolation of a published twist formula. Proving the required upper bound at that length is open.

## Absolute contribution at bounded reduced numerator–denominator product

Fix the flat taper of the dyadic detector. Let $I$ be any subset of
$\{1,\ldots,\lfloor S\rfloor\}$, including the full inverse or the actual
middle. Write $J=[2S/3,3S]$, $L=\log S$,
$W=\mathbf1_J|\zeta(1/2+it)M(1/2+it)|^2$ and
$\widehat W(\xi)=\int W(t)e^{it\xi}\,dt$.
The finite expansion of the uncentered mixed moment is
$$
 \int_J|\zeta M Q_I|^2\,dt=
 \sum_{n,m\in I}\frac{q_n\overline{q_m}}{\sqrt{nm}}\,
       \widehat W(\log(m/n)).
$$
For the actual inverse coefficients, uniformly in $I$ at all sufficiently
large $S$, the following estimate holds on paper:
$$
 \boxed{\quad
 \sum_{\substack{n,m\in I\\mn/(m,n)^2\le S L}}
 \frac{|q_n q_m|}{\sqrt{nm}}\,|\widehat W(\log(m/n))|
 \ll_f S .\quad}                                                   \tag{P}
$$
The cutoff applies to the product of the numerator and denominator in lowest
terms. It covers the diagonal and includes large additive shifts. The sum takes
absolute values before grouping repeated frequencies.

### Coefficient bound at a fixed reduced fraction

Use the finite positive mixture $d\sigma(v)$ of multiplicative kernels
from the dyadic inverse coefficient proof, including its atom at the
Dirichlet unit. Thus $|q_n|\le\int v(n)\,d\sigma(v)$ for $n\le S$.
The number of convolution factors is bounded in terms of $f$. For one fixed
divisor function $d_K$, the factorization bound
$v(da)\le d_K(d)v(a)$ holds for every kernel, including the unit. It follows
by splitting weak compositions of each prime exponent. The bound with $a,d$
interchanged also holds. [Coefficient majorants](../INGHAM_DYADIC_ONE_LOG_20261125.md#3-coefficient-energy-including-the-sharp-inverse-cutoff) · [Factorization bound and proof](JointInghamSelbergBounds.md#the-shifted-coefficient-sieve)

Put $F_v(n)=d_K(n)v(n)$ and $A(n)^2=\int F_v(n)\,d\sigma(v)$, with
$A(n)\ge0$. Taking the geometric mean of the two factorization bounds and
applying Cauchy–Schwarz in $v$ gives
$$
 |q_{da}|\le A(d)A(a)\qquad(da\le S).
$$
The kernel at $p$ is $O_f(\min(1,\tau\log p/L))$, where
$\tau=1+\max_j|t_j|$ for the Fourier parameters in $v$.
Multiplication by $d_K$ preserves this prime bound and a fixed polynomial
bound in $e$ at $p^e$. The $e\ge2$ terms therefore have bounded total
reciprocal mass. Splitting the prime sum at $\exp(L/\tau)$, Chebyshev
below the split and Mertens above it give
$\sum_{p\le S^3} F_v(p)/p\ll_f 1+\log(2+\tau)$.
The Euler product bounds $\sum_{n\le S^3} F_v(n)/n$ polynomially in
$2+\tau$. This polynomial is integrable against the fixed Schwartz weights.
In particular $\sum_{n\le S^3}A(n)^2/n\ll_f1$.

For coprime positive $a,b$, the total absolute coefficient of the frequency
$\log(a/b)$ satisfies
$$
 C_{a,b}:=\frac1{\sqrt{ab}}\sum_{da,db\in I}\frac{|q_{da}q_{db}|}{d}
 \ll_f \frac{A(a)A(b)}{\sqrt{ab}} .
$$
Consequently $\sum_{(a,b)=1} C_{a,b}^2\ll_f1$, where only ratios from $I$
are counted. For $2\le Y\le S^2$ there is also the dyadic bound
$$
 \sum_{\substack{(a,b)=1\\Y<ab\le2Y}} C_{a,b}^2\ll_f\frac1{\log Y}.       \tag{D}
$$
Indeed, drop coprimality and integrate the nonnegative convolution
$h=F_v*F_{v'}$ against $d\sigma(v)d\sigma(v')$.
Its reciprocal sum up to $2Y$ is bounded by the product of the two
reciprocal sums. Also $h(p^e)\ll_f(1+e)^{O_f(1)}$, uniformly in both
parameter lists. Hence
$\sup_{y>0}\sum_{y<p^e\le2y}h(p^e)e\log p/p^e\ll_f1$, by dyadic
Chebyshev for $e=1$ and summability for $e\ge2$.
Inserting $\log n=\sum_{p^e\parallel n}e\log p$ in the shell gives
$$
 (\log Y)\sum_{Y<n\le2Y}h(n)/n
 \le \left(\sum_{k\le2Y}h(k)/k\right)
       \sup_{y>0}\sum_{y<p^e\le2y} h(p^e)e\log p/p^e .
$$
Here multiplicativity is applied with $k=n/p^e$ before dropping its
coprimality restriction. Integration proves (D).

### Sampling the actual height weight

For two distinct reduced fractions $a/b,c/d$ with $ab,cd\le H$,
the positive integers $ad,bc$ differ by at least one. The smaller
is at most $\sqrt{abcd}\le H$. Therefore
$$
 |\log(a/b)-\log(c/d)|\ge \log(1+1/H)\ge 1/(H+1).
$$
This statement includes arbitrarily unbalanced fractions. Its first
inequality is formalized as [log_fraction_product_separation](../Analysis/MiddleShiftMoment.lean).

For a finite $\Delta$-separated set of frequencies the Fourier sampling
bound is $\sum |\widehat W(\xi)|^2\ll(S+\Delta^{-1})\int W^2$.
Apply the interval Sobolev inequality on disjoint intervals of length
$\min(1/S,\Delta/2)$ and use Plancherel for $\widehat W$ and its
derivative. The latter costs at most $3S$ in $L^2$.
The fixed taper gives $\int W^2\ll_f S$ on this exact interval.
[Sampling inequality (LS)](JointInghamSelbergBounds.md#sampling-the-weight-at-reduced-fractions) · [Flat-taper deduction from Baluyot, Theorem 1.3](../INGHAM_DYADIC_ONE_LOG_20261125.md#1-a-smooth-flat-mollifier-with-bounded-fourth-moment)

The finite regrouping and Cauchy–Schwarz step is recorded in [grouped_frequency_sampling_sq_le](../Analysis/MiddleShiftMoment.lean). For $ab\le S$, Cauchy–Schwarz with the total squared coefficient bound
gives $\sum C_{a,b}|\widehat W(\log(a/b))|\ll_f S$.
For $Y<ab\le2Y$, $S\le Y\le S L$, (D) and the spacing bound with
$H=2Y$ instead give $O_f(\sqrt{SY/L})$. Take $Y=2^j S$, truncating
the final shell at $S L$. The geometric sum is $O_f(S)$, proving (P).

There is a larger range for comparable indices. Fix $K\ge1$ and restrict
to $K^{-1}\le m/n\le K$. On $Y<ab\le2Y$ both $a$ and $b$ lie
between $\sqrt{Y/K}$ and $\sqrt{2KY}$. Applying the proof of (D) to the
single kernel $F_v$ gives
$\sum_{Z<n\le2Z}A(n)^2/n\ll_f1/\log Z$. Each of the two displayed
cofactor ranges is covered by $O_K(1)$ such dyadic intervals, and their
logarithms are comparable to $\log Y$ for large $Y$. Hence
$$
 \sum_{\substack{Y<ab\le2Y\\K^{-1}\le a/b\le K}} C_{a,b}^2
 \ll_{f,K}(\log Y)^{-2},
$$
with the sum taken over reduced fractions from $I$. Sampling now gives
$O_{f,K}(\sqrt{SY}/L)$ per shell above $S$. Summing geometrically through
$Y\le SL^2$ proves the absolute $O_{f,K}(S)$ budget throughout
$mn/(m,n)^2\le S(\log S)^2$ for this range of ratios. In particular,
one can take $K=2$ for pairs from the last octave that satisfy this cutoff.

### The signed sum still required at full inverse length

For the entire inverse take $I=\{1,\ldots,\lfloor S\rfloor\}$.
The uncentered full moment differs by $O_f(S)$ from
$$
 2\Re\sum_{\substack{n<m,\ n,m\in I\\mn/(m,n)^2>S\log S}}
  \frac{q_n\overline{q_m}}{\sqrt{nm}}\,\widehat W(\log(m/n)).
$$
Centering the detector by one preserves an $O_f(S)$ second-moment bound
by the triangle inequality in both directions. One may instead take $I$
to be the actual middle, using the established prefix and terminal estimates.
In that version the previously bounded short additive shifts may be deleted
as well, because both deleted sets have an absolute budget. A one-sided
$O_f(S)$ upper bound for the complementary signed sum remains open.
The comparable-index estimate also allows deletion of its additional pairs. For distinct primes of order $S$, the reduced product is of order $S^2$
and both inverse coefficients are $-1$. The sampling estimate on a shell
there gives $O_f(S^{3/2}/\log S)$ even with comparable indices.

### Distinct primes in the last octave

Let $\mathcal P\subset (S/2,S]$ be any set of primes and put
$P(t)=\sum_{p\in\mathcal P}p^{-1/2-it}$, $Y=|P|^2$ and
$d=\sum_{p\in\mathcal P}1/p$. At large heights the true inverse coefficients
at these primes are all $-1$. With $W=|\zeta M|^2$ on $J$, their entire
ordered off-diagonal has the exact value
$$
 C_{\mathcal P}(W)=
 2\Re\sum_{p<r\;\in\mathcal P}\frac{\widehat{\mathbf1_J W}(\log(r/p))}{\sqrt{pr}}
 =\int_J W(t)(Y(t)-d)\,dt .
$$
Each coefficient product equals $+1$. For large $S$ every such pair lies
beyond both reduced-product cutoffs above.

**Cancellation over a height interval.** Give each $p$ an integer
$G_p>0$ with $G_p\le |r-p|$ for every other selected prime.
The logarithmic frequencies have local spacing at least $G_p/S$,
by integration of $1/x$ between the two primes. Montgomery–Vaughan,
with the repository's explicit constant, gives, for every $A,B$,
$$
 \left|\int_A^B (Y(t)-d)\,dt\right|
 \le 26\sum_{p\in\mathcal P}\frac{S}{p G_p}
 \le 52\sum_{p\in\mathcal P}\frac1{G_p}.
$$
This applies to empty and singleton sets. Choosing $G_p=1$ and using
Chebyshev gives $\int_JY\ll S/\log S$, uniformly over the selections.
[Lean gap and mean-square estimates](../Analysis/ActualLastOctavePrimeMoment.lean) · [Montgomery–Vaughan](https://doi.org/10.1112/jlms/s2-8.1.73)

There is a stronger unweighted estimate on paper, uniform also in $A,B$.
Take nearest-neighbor gaps when there are at least two primes, and write
$L=\log S$. Gaps exceeding $L$ contribute $O(S/L^2)$ by Chebyshev.
For $h\le L$, the number of gaps equal to $h$ is at most twice the number
of prime pairs with difference $h$ in the octave. The shifted sieve
bound (HS), applied at $S/2$ to the inverse majorant which dominates
$|q_p|=1$, gives $O_f(S D(h)/L^2)$ uniformly here, with
$\sum_{h\le x}D(h)\ll_f x$. Partial summation gives
$\sum_{h\le L}D(h)/h\ll_f\log(2+L)$. Hence
$$
 \sup_{A,B}\left|\int_A^B(Y-d)\right|
       \ll_f S\log(2+L)/L^2 .
$$
In particular this is $o(S/L)$. For any absolutely continuous weight $v$
on $J=[A,B]$, integration by parts with $F(t)=\int_A^t(Y-d)$ gives the
exact expression $v(B)F(B)-\int_A^B v'(t)F(t)\,dt$. Applying this formula
to the physical weight would require control of its signed integral or
its variation. [Shifted sieve estimate (HS)](JointInghamSelbergBounds.md#the-shifted-coefficient-sieve)

**Exact remaining size at prime indices.** For $x_+=\max(x,0)$ the
pointwise inequality
$$
 0\le WY-(W-L)_+(Y-W)_+\le LY+W^2
$$
follows by testing $W\le L$ and $Y\le W$, then expanding in the
remaining quadrant. Thus $\int_J\min(W,L)Y\ll S$ even before using a
mollified fourth moment. Also $d\ll 1/L$, and $\int_J W\ll_f S$ follows
from $\int_J W^2\ll_f S$. The exact off-diagonal identity now gives
$$
 C_{\mathcal P}(W)=\int_J (W-L)_+(Y-W)_+\,dt+O_f(S).
$$
The integrand is positive precisely where $L<W<Y$.
This set has measure $O_f(S/L^2)$ by the fourth moment. Its integrated
product is the unresolved one-sided bound, even for the complete prime
octave. A proof for that octave would still leave the other inverse
indices in the full detector. [Lean clipping and excess estimates](../Analysis/ActualLastOctavePrimeMoment.lean) · [Flat-taper fourth moment](../INGHAM_DYADIC_ONE_LOG_20261125.md#1-a-smooth-flat-mollifier-with-bounded-fourth-moment)

The size estimates alone permit a spike on the same heights. For example,
on a unit subinterval $E\subset J$ take the model functions
$Y_0=1/L+(S/L^2)\mathbf1_E$ and $W_0=1+\sqrt S\,\mathbf1_E$.
The primitive discrepancy of $Y_0$ about $1/L$ is at most $S/L^2$ on
every subinterval, and $\int_J W_0^2\ll S$. Yet their weighted
off-diagonal analogue $\int_J W_0(Y_0-1/L)$ is at least
$S^{3/2}/L^2$. These model functions establish the logical limitation
of combining the two separate estimates. The actual joint excess
requires additional arithmetic information.

If the full prime-sector upper bound is obtained, write $Q_{\rm rest}=Q_S+P$
to delete precisely those inverse terms with coefficient $-1$. The two
triangle inequalities then make the full bound equivalent to
$\int_J|\zeta M Q_{\rm rest}-1|^2\ll_f S$. Once that complementary
moment also has a linear bound, Cauchy–Schwarz controls their cross term.

## A truncated tail condition for the count

Fix $1/2<b_0<1$ and put $K=S^{b_0-1/2}$. For $t\in J_S$ evaluate $g(t)$ as above on the critical line. The following pair of estimates is sufficient for the dyadic one-log slope-two count through $b_0$:
$$
 \begin{aligned}
 |\{t\in J_S:|g(t)|>z\}|&\ll S/z^2 &&(1\le z\le K),\\
 \int_{J_S\cap\{|g|>K\}}|g(t)|\,dt&\ll S/K .
 \end{aligned}
 \tag{4}
$$
The constants are uniform in large $S$ and in the thresholds. The first estimate may be checked on a geometric mesh, adjoining $K$ if needed. Increasing the interval of thresholds to $1\le z\le K^2$ suffices by itself: the dyadic calculation gives $\int_{J_S}|F|^{4/3}\ll S$, hence $\int_{J_S}|g|^{4/3}\ll S$ by the strong bound for $f_0$ and Hölder. Integration of the weak bound over $K\le z\le K^2$ costs $O(S/K)$; the boundary term $K|\{|g|>K\}|$ has the same size. On $\{|g|>K^2\}$, Hölder and the last threshold bound give $O(S^{3/4}(S/K^4)^{1/4})=O(S/K)$. Each assertion in (4) requires work for the actual long inverse.

To see sufficiency, decompose $F=f_0+g$ and split $g$ at $K$. Extend the restrictions to $J_S$ by zero. The controlled part $f_0$ and the truncated part together have weak-square distribution bounded by $CS/z^2$ for all $z>0$, by the bound for $f_0$, (4), the length of $J_S$, and the union bound. The remaining part has $L^1$ norm $O(S/K)$. On the shifted edge $v=1/2+u$, $1/L\le u\le b_0-1/2$, choose $Y=S$ in the original smoothed Perron decomposition. The polynomial part is identically zero because its support is $S<n\le Y$. The shifted kernel has $L^1$ norm $O(S^{-u})$, uniformly in $u$. The translations outside the physical interval and the pole residue contribute $O_A(S^{-A})$ pointwise by the same integration-by-parts estimates as in the dyadic proof.

For a function with tail bound $A/z^2$, every measurable set $E$ satisfies $\int_E|f|\le2\sqrt{A|E|}$ by layer cake. Fubini then gives the tail bound $4A\|k\|_1^2/z^2$ after convolution with $k$. The good part on the shifted edge therefore has tail parameter $O(S^{1-2u})$. For the large part, Young’s $L^1$ inequality gives $O(S^{1-u}/K)\le O(S^{1-2u})$.

Use the analytic detector $H=1-F^4$. Each target zeta zero is a zero of $F+1=\zeta MQ$, and the factor $1-F^4=(1+F)(1-F)(1+F^2)$ retains its multiplicity. With $\Phi(x)=\log(1+x^4)$, the good part $h$ obeys
$$
 \int \Phi(|h|)\le A\int_0^\infty\frac{4z}{1+z^4}\,dz=\pi A
 \quad\text{if }\ |\{|h|>z\}|\le A/z^2 .
$$
The logarithm has a linear perturbation bound
$\Phi(|z+w|)\le\Phi(|z|)+4|w|$, since
$0\le\Phi'(x)=4x^3/(1+x^4)\le4$ for $x\ge0$.
Thus the large part costs at most four times its $L^1$ norm. The negligible error integrates to $O(1)$. Consequently the integral of $\log^+|H|$ over the left edge is $O(S^{1-2u})$.

On $\Re s=4$ the coefficient gap and absolute convergence give $F=O(S^{-2})$, so the integrated right contribution is $O(S^{-7})$. Choose both horizontal edges at regular heights in $(S-1,S)$ and $(2S,2S+1)$. The real-part symmetrization centered at $4$ is $>1/2$ there and has polynomial growth on the radius-five Jensen disk; its poles are outside this disk. Thus both caps cost $O(\log S)$, absorbed in $S^{1-2u}$ for $v\le b_0<1$. For $(\sigma-1/2)L>2$ choose the regular edge in $(\sigma-1/L,\sigma-1/(2L))$. The change of height power costs at most $e^2$, and each counted zero has weight at least $1/(2L)$. For smaller displacements the total zero count suffices. Littlewood's rectangle and geometric dyadic summation now give
$$
 N_+(\sigma;S,2S)\ll_{b_0}S^{2(1-\sigma)}\log S,\qquad
 N_+(\sigma,T)\ll_{b_0}T^{2(1-\sigma)}\log T
 \quad(1/2\le\sigma\le b_0).
$$
The geometric ratio is at most $2^{-2(1-b_0)}<1$. The cap proof, interval support and regular shifts follow the [original detector argument](../INGHAM_DYADIC_ONE_LOG_20261125.md#5-the-optimal-cutoff-and-the-count). This is a conditional paper implication from (4).

## Far-strip assembly and proof scope

There is a published far-strip route. BGSTB, equation (6.5), cites Bourgain for the uniform estimate $N(\sigma,T)=o(T^{2(1-\sigma)})$ on $[25/32+\eta,1]$ for fixed $\eta>0$. For example, taking $b_0=4/5$ gives $K=S^{3/10}$ in (4) and $K^2=S^{3/5}$ in the single-test version. The compact estimate and this far bound give the one-log conclusion on the entire closed strip. [BGSTB, §6, equation (6.5)](https://arxiv.org/html/2306.04799v1#S6.E5) · [Bourgain, IMRN (2000)](https://doi.org/10.1155/S107379280000009X)

For fixed $3/4<b_0\le7/8$, Lewko’s branch $3/(2\sigma)$ in the density coefficient is strictly below $2$ on $[b_0,7/8]$. The fixed overlap permits a common positive margin even after the factor $1-\sigma$ is included. The Huxley and Bellotti–Vinogradov–Korobov estimates cover $[7/8,1]$ with a vanishing normalized bound. This localizes the necessary detector test to any fixed overlap above $3/4$. The project states the Lewko, Huxley and zero-free estimates as explicit source hypotheses. At $\sigma=3/4$, Lewko's $3/(2\sigma)$ branch is open at its left endpoint. [Lewko registration and statement](https://palomar-registry.org/entry?id=PALOMAR-2026-10-11-000010&version=1) · [Repository source interface](../Analysis/ActualLewkoDensity.lean) · [Huxley and the zero-free cap](../Analysis/ActualHuxleyKorobovVinogradov.lean)

The [finite large-values theorem](../Analysis/ActualSlopeTwoFiniteLargeValues.lean) checks the $4/3$ tail calculation, the quartic cost on the physical interval, conversion of a regular-edge weighted excess to the compact count, and dyadic assembly. The actual Dirichlet inverse occurs in both prefixes. The [quartic rectangle proof](../Analysis/QuarticInverseDetectorRectangle.lean) applies the signed four-sided Littlewood identity to $1-(\zeta M Q_S-1)^4$. At a zeta zero its order is exactly $\operatorname{ord}(\zeta)+\operatorname{ord}(M Q_S)$. On the rectangle the multiplier's excess and the weighted contribution of the remaining detector zeros are both nonnegative. The remaining input to `middleQuarticContourComparison_of_boundary` is an upper bound on the signed boundary for regular choices of the caps and left edge. The paper obtains this from the smoothed Perron shift, the pole and the cap estimates. The Lean left-edge inequality pays $8\int|a|^2+16\int|b|^4+4\int|c|$ for the shifted controlled part $a$, truncated middle $b$, and large remainder $c$. On normalized amplitudes $0\le x\le1$ it proves $x^4\le2\log(1+x^4)$. With the smoothed kernel of $L^1$ norm $O(1/V)$, Young's inequalities thus recover the corresponding physical costs. The application of the twisted moment to the actual prefix, the Shiu bound at the terminal coefficients, and the Bourgain–Watt application via (C1) are paper deductions.

For the site's taper, the [shorter finite test](../Analysis/TaperedMiddleLargeValues.lean) uses the checked unweighted fourth moment of zeta and the pointwise coefficient bound for the inverse. These give $\int_{J_S}|g|^4\ll_\lambda S^{3.01}$. Take $Z=S^{0.535}$ and $Y=S^{0.77}$. A weak-square bound through $Z$ pays $Y|\{|g|>Z\}|\ll S^{0.70}$, while above $Y$ the fourth moment pays $Y^{-3}\int_{J_S}|g|^4\ll S^{0.70}$. Both costs fit $S/V$ for every $1\le V\le K=S^{0.30}$. Test amplitudes $z=2^j\le Z$ and physical heights $S=2^n$ suffice. Monotonicity gives a factor of four between consecutive amplitudes. Two neighboring power-of-two windows cover each real-height window $(T/2,T]$. **Open** is this finite-range estimate for the whole middle. The [Ingham–Selberg middle-coefficient test](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/detector.html#tail) uses the original cutoff $S^{3/5}$. The stronger sufficient condition through $S^{107/200}$ applies to that same polynomial. The full mixed second moment and the stronger moving-endpoint count $o(T/e)$ remain open.
