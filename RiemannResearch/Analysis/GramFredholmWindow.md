# Signed variations of Fredholm gaps and moving prime windows

26 December 2026. The starting point is the cofactor argument supplied by the user
and the diagonal recursion in [PrimeGramWindow](PrimeGramWindow.lean).
[GramDetVariation](GramDetVariation.lean) and [GramFredholmWindow](GramFredholmWindow.lean)
give the formal scope specified below. All other arguments here are paper proofs.
The analytic estimates do not resolve the arithmetic limits in §6.

## 1. A signed derivative without an inverse

Write $D(K)=\det(I-K)$. Let $K$ be a positive contraction, $V$ self-adjoint,
and in infinite dimension assume both are trace class on a complex Hilbert space.
One may restrict to the separable closed span of the ranges, since the common
orthogonal complement contributes the factor one. In an orthonormal eigenbasis
of $K$ put
$$
 \lambda_i=\langle e_i,K e_i\rangle,\qquad
 v_i=\langle e_i,V e_i\rangle,\qquad
 c_i=\prod_{j\ne i}(1-\lambda_j),\quad d=D(K).
$$
Include the kernel of $K$. Then
$$
 -\left.\frac{d}{du}D(K+uV)\right|_{u=0}
 =\sum_i c_i v_i
 =d\,\mathrm{Tr}\,V+\sum_i\lambda_i c_i v_i.                 \tag{1}
$$

In a finite matrix, differentiating a column replaces it by the corresponding
column of $-V$. All the other columns are diagonal, so only the matching entry
survives. Equivalently every nonidentity permutation moves at least two indices.
This also works for a non-Hermitian direction in finite dimension.
For each $i$, $c_i=d+\lambda_i c_i$ without division. The weights satisfy
$$
 d+\sum_i\lambda_i c_i\le 1 .
$$
Indeed these are the probabilities of zero and exactly one success among
independent Bernoulli variables with parameters $\lambda_i$. The same proof
works by finite products and passage to the limit using $\sum_i\lambda_i<\infty$.
All sums converge absolutely since $\sum |v_i|\le\mathrm{Tr}|V|$.

If the eigenvalue one is simple with unit eigenvector $e$, the negative
derivative is $\langle e,V e\rangle$ times the product over the remaining
eigenvalues. With multiplicity at least two the derivative vanishes.
In a repeated eigenspace the cofactor is constant, so its contribution is a
trace on that space. No commutation hypothesis occurs.

## 2. Trace-class passage and optimal constants

First work with finite-rank self-adjoint operators in a common finite subspace.
Equation (1) before the splitting applies to every Hermitian base $H$.
Since $|c_i|\le\exp(\|H\|_1)$, integration along a segment gives
$$
 |D(A)-D(B)|\le
 \exp(\max(\|A\|_1,\|B\|_1))\|A-B\|_1 .
$$
Hence there is a unique continuous extension to self-adjoint trace class.
Spectral truncation identifies it with the usual absolutely convergent Fredholm
product. For any increasing finite projections tending strongly to identity,
$P_n H P_n\to H$ in trace norm, by finite-rank density and the ideal inequality.
This also gives continuity for signed perturbations leaving the contraction cone.

Here is a uniform error estimate which justifies differentiation of the limit.
In finite dimension diagonalize **the perturbation** $W$, with signed eigenvalues
$w_i$. Write $C=I-K$ in that basis. Multilinearity gives the exact expansion
$$
 D(K+W)=\sum_J(-1)^{|J|}\left(\prod_{j\in J} w_j\right)
        \det C[J^c,J^c].                                      \tag{2}
$$
The minors have modulus at most one whenever $0\le K\le2I$.
The sum of absolute products at level $r$ is at most $\|W\|_1^r/r!$.
Thus, writing $L_K(W)=\sum_i c_i\langle e_i,W e_i\rangle$ in the
**base** eigenbasis,
$$
 |D(K+W)-D(K)+L_K(W)|\le e^{\|W\|_1}-1-\|W\|_1.             \tag{3}
$$
Compress in that base eigenbasis. The two determinants converge by continuity,
the first-order terms converge by dominated convergence using
$|\langle e_i,W e_i\rangle|\le\langle e_i,|W|e_i\rangle$, and
$\|P_n W P_n\|_1\le\|W\|_1$. This proves (3) in infinite dimension and
Fréchet differentiability on the real space of self-adjoint trace-class
directions, including the singular case. No convergence of derivatives is
inferred from pointwise convergence of functions alone.

For $0\le K\le I$, the signed value $L_K(V)$ belongs to the closed convex
hull of $0,\mathrm{Tr}\,V$ and the $v_i$. Consequently with $V=B-A$,
$0\le A,B\le I$, the mean value theorem gives
$$
 \boxed{|D(B)-D(A)|\le\max\{|\mathrm{Tr}\,V|,\|V\|_{\rm op}\}
                      \le\|V\|_1.}                            \tag{4}
$$
The signed upper bound is $\max(0,\mathrm{Tr}\,V,\sup\sigma(V))$ for
$D(A)-D(B)$ in nonzero dimension, and similarly for $-V$.
The constant one is sharp by a single rank-one change at zero. For
$0\le A,B\le2I$ the last bound by $\|V\|_1$ still holds because $|c_i|\le1$.
When both endpoints lie in this larger interval, differentiating (2) twice
at each point of the segment also gives
$$
 |D(B)-D(A)+L_A(V)|\le \tfrac12(\|V\|_1^2-\|V\|_2^2).
$$
Indeed the second derivative is bounded by $2\sum_{i<j}|w_iw_j|$ in the
direction eigenbasis. Pass the finite estimate to the limit as for (3).
Here $\|\cdot\|_2$ is the Hilbert–Schmidt norm.

**Variational form used in Lean.** For $0\le P\le I$, take the infimum of
$\det(I-E^*PE)$ over finite orthonormal frames $E$, including the empty
frame. For trace-class $P$ this equals $D(P)$. In fact the $j$-th largest
eigenvalue of a compression is at most $\lambda_j(P)$ by the min-max
principle (restrict the competing subspaces to the frame range). Its
determinant is therefore at least the full product. Leading eigenframes
approach the product, including the case of finite rank. In a nuclear
representation $Q-P=\sum_j a_j\otimes b_j^*$ every compression has trace
norm at most $\sum_j\|a_j\|\|b_j\|$ by Bessel and Cauchy–Schwarz in an
eigenbasis of its difference. Taking infima proves (4)'s trace-norm bound
in precisely the norm of [HilbertNuclearNorm](HilbertNuclearNorm.lean).

## 3. Spatial tests and the entire window law

For a bounded nonnegative test $f$, write $h=\sqrt{1-e^{-f}}$ and also use
$h$ for multiplication. Then $D(hKh)$ is the Laplace functional of a
determinantal point process (DPP) with kernel $K$. Taking $h=1_J$ gives the
void probability. Compression preserves the trace-norm bound in (4).
See [Soshnikov, Determinantal random point fields](https://arxiv.org/abs/math/0002099)
for the DPP existence and generating functional results.

In fact on a common window the total variation distance (supremum over events)
of the two DPP laws is at most $\|A-B\|_1$. Here is a proof to specify the
scope. For finite-rank $A,B$ work in the common finite span. For disjoint
measurable cells $J_i$ set $M$ equal to the compression of multiplication by
$1-\prod_i z_i^{1_{J_i}}$. The joint count generating function is
$\det(I-MK)$ by the finite determinant identity. In a unit direction $v$
put $P=vv^*$, $Q=I-P$. Then
$$
 \partial_P\det(I-MK)=\det(I-M(QKQ+P))-\det(I-MQKQ).
$$
In a basis starting with $v$, the derivative replaces the first column
by $-Mv$, making all $Mv$ components of the other columns immaterial.
The two comparison kernels are positive contractions. Extract coefficients
for any count event. The absolute derivative is bounded by one since the
right side is a difference of probabilities. Diagonalize $B-A$, sum with
the signed eigenvalues, and integrate on the segment. For trace-class
endpoints compress both in common finite spaces. The Laplace functionals
converge by (4), hence the joint discrete count laws converge (pointwise
probabilities with total mass one imply convergence in total variation).
The generating algebra of count events generates the configuration
sigma field, so the bound extends by the monotone class theorem.
This conclusion compares **two DPPs**. It gives no coupling to the zeta
zeros without an independent comparison.

## 4. Fourier prime Gram windows, with the endpoint term retained

Use the frequency measure of [PrimeGramJointCDF](PrimeGramJointCDF.lean).
Let $L=\log T$, $A(v)=\sum_{p\le e^v}(\log p)/p$. Take a multiplier
$0\le h\le1$ supported in an interval of length $s$ centered at $a$ and
put $m=\int h^2$. Define
$$
 f_u(x)=h(x)e^{2\pi i(u-1/2)(x-a)},\quad R_u=f_u\otimes f_u^*,\quad
 S_h=\int_0^1 R_u\,du,\quad
 G_h=\frac1L\int_{[0,L]}R_{v/L}\,dA(v),\qquad
 \bar G_h=\frac L{A(L)}G_h .
$$
Thus $S_h=hSh$ for $S(x,z)=\sin(\pi(x-z))/(\pi(x-z))$ with diagonal one.
The choice of $a$ has no effect on a rank-one product. Plancherel gives
$0\le S_h\le I$, and $\|R_u\|_1=m$, $\|R'_u\|_1\le2\pi sm$ by the
product rule and $\|f'_u\|_2\le\pi s\sqrt m$.

### The first-order correction

Under RH, $\theta(x)=x+O(\sqrt x\log^2(2x))$ by
[Schoenfeld, Theorem 10](https://doi.org/10.2307/2005976).
Partial summation gives
$$
 A(v)=v+c+r(v),\qquad r(v)=O((1+v)^2e^{-v/2}),\qquad
 c=-\gamma_{\rm E}-\sum_p\frac{\log p}{p(p-1)}<0 .
$$
Indeed $A(\log x)=\theta(x)/x+\int_1^x\theta(t)t^{-2}\,dt$, which gives
a constant and the displayed remainder. To identify the constant,
$\epsilon\int_0^\infty e^{-\epsilon v}A(v)\,dv$ equals
$-\zeta'/\zeta(1+\epsilon)$ minus the absolutely convergent higher prime
powers. Subtract $1/\epsilon$ and let $\epsilon\downarrow0$.
An integrable remainder tending to zero with the indicated control at $L$
is all this method needs.

Integration by parts in trace norm, keeping the lower endpoint $r(0)=-c$, gives
$$
 \begin{aligned}
 L(G_h-S_h)&=cR_0+r(L)R_1-\int_0^1 r(Lu) R'_u\,du,\\
 A(L)(\bar G_h-S_h)&=c(R_0-S_h)+r(L)(R_1-S_h)-\int_0^1 r(Lu) R'_u\,du.
 \end{aligned}                                                  \tag{5}
$$
In particular
$$
 \|G_h-S_h\|_1\le \frac{m}{L}(|c|+|r(L)|)
             +\frac{2\pi sm}{L^2}\int_0^\infty|r(v)|\,dv .
$$
For the normalized bound replace the first term by $2m(|c|+|r(L)|)/A(L)$
and the second denominator by $LA(L)$. Both errors are $o(1)$ when
$s=o(L)$, uniformly in translations and $h$. Both positive Gram operators
then lie below $2I$ for large $T$. Thus the corresponding absolute
determinant errors are bounded by these same estimates. On fixed windows,
(3) and (5) give the more precise signed formula
$$
 D(\bar G_h)=D(S_h)-\frac{c}{A(L)} L_{S_h}(R_0-S_h)+O_s(L^{-2}).
$$
The trace part of this first-order term vanishes. For the raw kernel
replace $A(L)$ by $L$ and $R_0-S_h$ by $R_0$.

### Sharpness, contraction and probability

Take $h=1_J$ on a full interval of length $s$. If $s\to\infty$ and
$s=o(L)$, the raw error is asymptotic to $|c|s/L$ and the normalized
error to $2|c|s/L$ in trace norm. Indeed $R_0-S_h$ has trace zero, and
on $f_0/\sqrt{s}$ its quadratic form is at least $s-1$, giving
$2(s-1)\le\|R_0-S_h\|_1\le2s$. Conversely if $s\ge b_0 L$ along a
subsequence, compress to a subinterval of length $bL$ for fixed small
$0<b\le b_0$. Test the raw difference on its normalized edge vector
$f_0/\sqrt{bL}$. By (5) the result is $cb+O(b^2)+o(1)$, strictly negative
for sufficiently small fixed $b$. Normalization changes this by $o(1)$
since the compressed raw norm is bounded. Thus in this gauge for either
full-interval model
$$
 \|G-S\|_1\to0\quad\Longleftrightarrow\quad
 \|G-S\|_{\rm op}\to0\quad\Longleftrightarrow\quad s=o(\log T).     \tag{6}
$$
This is a kernel threshold. An absolute difference of two small hole
probabilities can vanish on larger windows.

Even when (6) holds, normalization need not give a contraction. Take
$s=L^{1/3}$ on a centered interval and test on $s^{-1/2}\phi(x/s)$
with a smooth compactly supported unit vector on $(-1/2,1/2)$.
Rapid Fourier decay gives sine mass $1-O_N(s^{-N})$ and edge mass
$O_N(s^{-N})$ for every $N$. The normalized form is
$1-c/L+o(1/L)>1$ by (5). For a DPP on the chosen window use spectral
clipping $\widetilde G=\min(G,I)$. On the spectral subspace where $G>I$,
$\mathrm{Tr}(G-I)_+\le\|G-S\|_1$ by $S\le I$, hence
$\|\widetilde G-S\|_1\le2\|G-S\|_1$. The negative edge test survives
clipping, so (6) still holds. The clipped window laws converge in total
variation by §3. Clipping is local to the window and does not assert
consistency of the clipped kernels on different windows.

### A bound using only the finite CDF estimate

There is also a route to growing **determinant** windows that avoids the
RH error term. Let $\delta$ be the supremum of the normalized frequency
CDF discrepancy on $[0,1]$. The repository proves $\delta\le2/L$
in [normalized_frequency_cdf](PrimeGramJointCDF.lean).
For a unit test vector $\psi$, $F(u)=\langle f_u,\psi\rangle$ has
$\|F\|_{L^2(\mathbb R)}\le1$, $\|F'\|_{L^2(\mathbb R)}\le\pi s$
by Plancherel. Integrating $|F|^2$ against the discrepancy and integrating
by parts gives $\|\bar G_h-S_h\|_{\rm op}\le2\pi s\delta=:q$.

If $q\le1$, then $|D(\bar G_h)-D(S_h)|\le q$. Indeed the two traces equal
$m$. Up to the first time $t_*$ on the segment where its norm reaches one,
(4) bounds the change by $t_*q$. At that time the determinant is zero by
compactness. If the end norm exceeds one, its largest eigenvalue exceeds
one by at most $(1-t_*)q$ and the other factors have modulus at most one.
If the end norm is at most one simply use (4) on the full segment.
Thus the unmodified determinant error is at most $4\pi s/\log T$ for
$s\le(\log T)/(4\pi)$ without a prime number theorem remainder.

### A twin-free comparison at the entire sublogarithmic scale

Delete each prime $p$ for which $p+2$ is prime and renormalize the surviving
frequency measure to mass one. Denote the new Gram operator by $\bar G_h^*$.
The support contains no twin pair. The following estimate applies to ordinary
determinants of the two compressed kernels, with no assumption of a DPP law.

Let $\mu$ be the deleted frequency measure **before** renormalization, in
the raw $1/L$ convention. By the [upper-bound sieve for twins](https://kam.mff.cuni.cz/~klazar/ACNT24lec3.pdf),
the contribution to $\sum(\log p)/p$ from deleted primes with
$j\le\log p<j+1$ is $O(1/(1+j))$. Therefore $\mu([0,1])\ll\log(2+L)/L$,
and for any interval of length $1/s$, $s\ge1$, its mass is
$O(\log(2+L/s)/L)$ by summing at most $2+L/s$ consecutive bins.
Trace norm alone gives an error $O(s\log(2+L)/L)$ for deletion and
renormalization, sufficient for $s=o(L/\log L)$.

For a unit test vector take $F$ as in the CDF argument. Partition the line
into intervals $J$ of length $1/s$. On each,
$\sup_J|F|^2\le s\int_J|F|^2+\int_J|(|F|^2)'|$ by averaging.
Their sum is at most $(1+2\pi)s$. Thus
$$
 \left\|\int R_u\,d\mu(u)\right\|_{\rm op}
 \ll \frac{s}{L}\log(2+L/s).
$$
The change in normalization costs $O(\log(2+L)/L)$ in operator norm
because the raw operator is bounded for $s=o(L)$ and its total frequency
mass tends to one. Consequently $\|\bar G_h^*-S_h\|_{\rm op}=o(1)$
throughout $1\le s=o(L)$. Both traces equal $m$, so the same segment
argument yields $|D(\bar G_h^*)-D(S_h)|=o(1)$ throughout this range.
Thus even this growing-window determinant comparison is compatible with
removing every twin. This is a statement about the information retained
by the limit, not an alternative set of primes satisfying the explicit formula.

## 5. Moving prime-span Mellin projection

Use the actual projection in [PrimeMellinUnfolding, §§1–5](../RH/PrimeMellinUnfolding.md).
To avoid confusing height with cutoff, let $Y$ be uniform on $[T,2T]$,
$B=\log T$, $L=\log X$, and let $H_X$ be the span in $L^2(du)$ of
$$
 h_p(u)=1_{u\ge0}e^{-u/2}\{\lfloor e^u\rfloor/p\},\qquad p\le X.
$$
Write $P_X$ for projection onto this span, $R_X(t)$ for the Riesz vector of
evaluation of $\widehat h(t)=\int h(u)e^{-itu}du$, and
$K_X(t,s)=\sum_j\widehat h_j(t)\overline{\widehat h_j(s)}$ in any orthonormal
basis of the span. For spatial scale $D$, put
$$
 A_{D,Y}(x,z)=D^{-1}K_X(Y+2\pi x/D,Y+2\pi z/D).
$$
This is a projection under the unitary Fourier transform with measure
$dt/(2\pi)$ followed by translation and rescaling. Put $t_x=Y+2\pi x/L$,
$E_t=L^{-1/2}1_{[0,L]}e^{itu}$, and
$S_-(x,z)=e^{-\pi i(x-z)}S(x,z)$. Multiplication by $e^{\pi i x}$ removes
the phase and commutes with $h$. Define the row error
$$
 \delta_I^2=\sup_{x\in I}\mathbb E_Y
    \|R_X(t_x)/\sqrt L-E_{t_x}\|_2^2.
$$
For $0\le h\le1$ supported on $I$ and $m=\int h^2$, Hilbert–Schmidt row
operators $U,V$ with rows $h(x)R_X(t_x)/\sqrt L$ and $h(x)E_{t_x}$ have
$\|V\|_2^2=m$, $\mathbb E\|U-V\|_2^2\le m\delta_I^2$.
With $Z=U-V$, the exact difference is $ZV^*+VZ^*+ZZ^*$. Thus
$$
 \mathbb E|D(hA_{L,Y}h)-D(hS_-h)|
 \le\mathbb E\|h(A_{L,Y}-S_-)h\|_1
 \le m(2\delta_I+\delta_I^2).                                  \tag{7}
$$
At $L=B^2$ the cited note proves $\delta_I=o(1)$ for fixed bounded $I$
under RH, on paper. Its proof uses a preceding prime at exponentially
small distance in log coordinates, a mean square bound on the derivative
of the Mellin multiplier, and Selberg's central limit theorem.

### A quantitative growing regime

Here is another choice giving an explicit rate without a quantitative
central limit theorem. Under RH, for $L=B^4$,
$$
 \delta_I\ll B^{-1/6},\qquad
 \mathbb E\|1_I(A_{L,Y}-S_-)1_I\|_1\ll |I| B^{-1/6}
 \quad\left(I\subset[-TL/(4\pi),TL/(4\pi)]\right).                \tag{8}
$$
In particular the comparison holds for $|I|=o((\log T)^{1/6})$.
These are estimates on the projection's own scale.

**Upper tail of evaluation.** Put $\eta=B^{-1/3}$, $M=e^{(1+\eta)L}$
and $k=\lceil4/\eta\rceil$. For a unit vector in the span write
$f(n)=\sum a_p\{n/p\}$. Integrating over the cells gives
$\sum_{n\ge1}|f(n)|^2/(n(n+1))=1$. Since $a_p=f(1)-f(p)+f(p-1)$,
$\sum|a_p|\ll X^2$. With $b(x)=\{x\}-1/2$,
$$
 f(\lfloor x\rfloor)=c_0+\sum_{p\le X}a_p[b(x/p)-p^{-1}b(x)],
 \qquad c_0=\tfrac12\sum a_p(1-1/p).
$$
Pair the centered part against $x^{-3/2-it}\chi(x/M)\,dx$, where $\chi$
is a nonnegative bump of integral one supported in $[1,2]$, or its primitive
starting at zero. Use a convolution of one uniform probability density of
width $1/2$ and $k+2$ densities of width $1/(2(k+2))$, translated to
$[1,2]$. Differentiating separate narrow boxes as measures bounds derivatives
of the bump by $2(4(k+2))^j$ for $j\le k$. Its primitive has the same bounds.
A mean-zero periodic function has a mean-zero periodic primitive of sup
norm at most twice the period times its sup norm. Integrate by parts $k$
times using these primitives. The boundary terms vanish. Leibniz's rule
and integration from $M$ to infinity bound the pairing uniformly for
$|t|\le3T$ by
$$
 O\left(X^2 M^{-1/2}\big(C(T+k)X/M\big)^k\right)=O(e^{-2L}).
$$
Here $k\eta\ge4$ and $k\log(T+k)=o(L)$. For the bump at $t=0$ the entire
pairing is $O(1)$ by Cauchy–Schwarz in $du=dx/x$, and its constant
coefficient integral is comparable to $M^{-1/2}$. Thus
$|c_0|/\sqrt M=O(1)$, bounding the smooth tail for all these $t$.
The remaining tail between $X$ and $2M$ costs $\sqrt{\log(2M/X)}$.
By duality
$$
 \sup_{|t|\le3T}\|R_X(t)/\sqrt L-P_X E_t\|_2\ll\sqrt\eta .        \tag{9}
$$

**Approximation from inside the prime span.** On the full real line put
$q(u)=e^{-u/2}\{e^u\}$. Then $|q(u)|\le e^{-|u|/2}$ and
$$
 \sqrt p\,h_p=q(\cdot-\log p)-p^{-1/2}q,\qquad
 F(t)=\widehat q(t)=-\frac{\zeta(1/2+it)}{1/2+it}.
$$
The first identity follows from taking integer and fractional parts, the
second from the Mellin integral of $\{x\}$ by partial summation and
continuation. For $0<d<1/4$ one has
$\|q(\cdot+d)-q\|_2^2\ll d(1+|\log d|)$.
Indeed beyond $\log(1/d)$ the squared envelope costs $O(d)$.
Below this level the crossing intervals $[\log n-d,\log n]$ cost
$O(d\sum_{n\le e^d/d}1/n)$, and on smooth pieces the integrated squared
derivative bound costs $O(d^2(1+\int_0^{\log(1/d)}e^u du))$.
By the RH bound for $\theta$ a preceding prime satisfies
$0\le v-\log p(v)\ll e^{-v/3}$ for large $v$, using an interval of
length $e^{2v/3}$. Replacing translations of $q$ in a convolution $q*b$
by $\sqrt{p(v)}h_{p(v)}$ therefore costs $O(\|b\|_1 e^{-\eta L/8})$
in $L^2$ whenever $b$ is supported on $[\eta L,L]$. The replacement lies
in $H_X$ by grouping the finitely many primes.

Let $d_0=\lceil B^{13/12}\rceil$. Convolve $1_{[2\eta,1-2\eta]}$ with
$d_0$ symmetric uniform densities of width $2\eta/d_0$ to get $w$.
It is supported on $[\eta,1-\eta]$, with
$\|w-1_{[0,1]}\|_2\ll\sqrt\eta$ and
$|\widehat w(v)|\le\min(1,d_0/(\eta|v|))^{d_0}$.
The squared tail beyond $B^{3/2}$ is
$\exp(-\Omega(B^{13/12}\log B))$ by integrating this power.

For fixed $x$ in the stated range $t=t_x\in[T/2,3T]$.
Discard heights within $B^{-4/3}$ of an ordinate, of probability
$O(B^{-1/3})$ by the zero count. At the remaining heights
$$
 |F(t)|\ge e^{-O(B\log B)},\qquad
 \sup_{|v|\le B^{3/2}}\left|\frac{F(t+v/L)}{F(t)}-1\right|
       \ll B^{-1/6}.                                           \tag{10}
$$
For details, [Titchmarsh, Theorem 9.6(A), (9.6.1)](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf)
expresses the logarithmic derivative as the nearby zero terms plus $O(B)$
on this strip, with $O(B)$ zeros in a unit neighborhood. Integrate
horizontally from $2+it$ to $1/2+it$. Each term costs $O(\log B)$,
and the Euler product at 2 is bounded away from zero. Include the denominator
in $F$. On a vertical segment of length at most $B^{-5/2}$ the distance
to every ordinate remains at least $B^{-4/3}/2$, so the logarithmic
derivative is $O(B^{7/3})$. This proves (10).

Finally put $b_t(u)=L^{-1/2}w(u/L)e^{itu}$. Plancherel gives
$$
 \|q*b_t/F(t)-b_t\|_2^2
 =\int_{\mathbb R}\left|F(t+v/L)/F(t)-1\right|^2
                    |\widehat w(v)|^2\,\frac{dv}{2\pi}.
$$
The main range is $O(B^{-1/3})$ by (10), and the tail is negligible
since $|F|\le\|q\|_1$. The prime replacement error divided by $|F(t)|$
is negligible as $\|b_t\|_1\le\sqrt L$. Thus
$\mathrm{dist}(E_t,H_X)\ll B^{-1/6}$ on good heights and is at most one
elsewhere. Squaring, averaging and combining with (9) proves (8).
This proof takes a supremum of expectations. It needs no exceptional set
simultaneously valid for all $x$.

### Singular centers and the wrong scale

At a fixed simple critical zero $Y=\gamma$, the local limit after the
phase correction is instead $S(x,z)-S(x,0)S(0,z)$. The feature identity
forces $R_X(\gamma)=0$. In the coordinates $u=Lv$ after demodulation,
(9) kills the constant mode. For fixed smooth $w$ supported in $(0,1)$,
multiply $q*b_\gamma$ by $L$ and use the same prime replacement.
The transformed Fourier multiplier is $L F(\gamma+\xi/L)\widehat w(\xi)$.
It tends in $L^2$ to $F'(\gamma)\xi\widehat w(\xi)$ by boundedness of $F'$
from $u q\in L^1$. Since $F'(\gamma)\ne0$, the approximable modes include
every such $w'$. Their span is dense in mean-zero $L^2[0,1]$ by the
distributional derivative test. Thus the projection on each limiting row
removes exactly the constant component. Dominated convergence and the
factor bound prove the reduced Palm limit on fixed intervals. This use
of simplicity concerns a fixed center, with no uniformity in $\gamma$.

At $D=B$ the situation changes. The common-scale obstruction in
[PrimeMellinUnfolding §5](../RH/PrimeMellinUnfolding.md) rules out
local trace-norm convergence in probability for any deterministic cutoff
under RH. For $X\le T^{400}$ there is also a direct obstruction for a fixed
**conditional void determinant**. Indeed $\sup_n|f(n)|\ll X^2$ for unit
vectors as above. Split the derivative in $x$ of the evaluation functional
at $u=bB$ with fixed $b>1600$. On the first part its norm is at most
$2\pi b^{3/2}/\sqrt3$ by Cauchy–Schwarz. On the rest it is
$O_b(X^2 e^{-bB/2}/\sqrt B)=o(1)$. Thus the unfolded diagonal is bounded
by $C_b^2|x-z|^2$ near any unfolded zero $z$ since every feature vanishes there.
Choose a fixed small $a>0$ with $C_b^2 a^2\le1/4$ and $a\le1$.
The probability of a zero in $(0,1]$ stays bounded below
([zeroHit_positive](MellinMovingHeight.lean)). By subdividing into finitely
many intervals of length at most $a$ and translating the center (cost
$O(1/(TB))$ per shift), the same is true for $(0,a]$. On a hit,
$$
 D(1_{[0,a]}A_{B,Y}1_{[0,a]})\ge 1-a/4,\qquad
 D(1_{[0,a]}S1_{[0,a]})\le e^{-a}\le 1-a/2.
$$
For $X\ge T^{400}$ the separate mass bound in the cited §5 gives trace
at least two on $[0,1]$ with probability bounded below. The two arguments
explain why a common-scale projection estimate cannot supply the transfer.
A failure in probability by itself says nothing conclusive about a signed average.

## 6. What arithmetic is still needed

### GUE in the bulk

For every $f\in C_c^+(\mathbb R)$ the exact remaining comparison is
$$
 \boxed{\mathbb E_Y e^{-\sum_\gamma f(B(\gamma-Y)/(2\pi))}
           -\mathbb E_Y D(h A_{L,Y} h)=o(1),\quad h=\sqrt{1-e^{-f}}.} \tag{11}
$$
One can use $L=B^2$ or $B^4$. By (7), (11) is necessary and sufficient for
the sine process limit in distribution. The same holds on replacing the
second term by the clipped Fourier prime Gram determinant on a fixed window.
The resolutions in (11) are different. At scale $L$ the expected count of
actual zeros on a bounded window is $O(B/L)$ by Riemann–von Mangoldt, so
the zero Laplace functional would tend to one instead. For a nontrivial
sine test the limit is strictly below one.

For the rooted factorial correlation formulation take each $k\ge1$ and
$g\in C_c(\mathbb R^k)$, $x_0=0$. Write $\bar K_T(x-z)$ for the normalized
Fourier Gram kernel in §4 without multipliers. The required signed error is
$$
 \frac1{N(T)}\sum_{\substack{0<\gamma_i,\gamma_{j_l}\le T\\
                   i,j_1,\ldots,j_k\ {\rm distinct}}}
 g\!\left(\left(\frac{B}{2\pi}(\gamma_{j_l}-\gamma_i)\right)_{l=1}^k\right)
 -\int_{\mathbb R^k}g(x)\det[\bar K_T(x_a-x_b)]_{a,b=0}^k\,dx=o(1). \tag{12}
$$
Indeed the second term tends to the corresponding sine integral by uniform
kernel convergence on compact sets (also immediate from (5) entrywise).
Thus (12) is an equivalence for this correlation formulation. It requires
all orders and unrestricted tests. Passing from local weak laws to unbounded
factorial statistics needs uniform integrability, for example bounded
moments one order higher on enlarged compact windows, with the usual
averaging over centers to pass to rooted counts. See
[Arias de Reyna and Rodgers](https://arxiv.org/abs/2311.13441).
A pair test or a gap probability alone does not establish this hierarchy.

### Fixed Hardy–Littlewood patterns

For fixed distinct integer offsets $H$ of size $r\ge1$ let
$L_X=\log X$, $y=\sqrt{L_X}$, $W=\prod_{p\le y}p$, $V=W/\varphi(W)$,
$w(n)=L_X1_{\mathbb P}(n)$, $g(n)=V1_{(n,W)=1}$ and $e=w-g$.
Write $\langle\cdot\rangle_X=X^{-1}\sum_{X<n\le2X}$ for integer $X$.
Let $\nu_p=|H\bmod p|$ and
$\mathfrak S_y=\prod_{p\le y}(1-\nu_p/p)/(1-1/p)^r$.
The exact expansion is
$$
 \left\langle\prod_{a\in H} w(n+a)\right\rangle_X
 =\sum_{J\subseteq H}
   \left\langle\prod_{a\in J}e(n+a)\prod_{b\in H\setminus J}g(n+b)\right\rangle_X .
$$
Here the sum includes the empty set and $H$ itself. There are
$R=\prod_{p\le y}(p-\nu_p)$ allowed residue classes. The all-$g$ term
equals $V^rR/W+O(V^rR/X)=\mathfrak S_y+O(X^{-1+o(1)})$.
For a single $w$ and the remaining $g$'s the prime is greater than $y$
for large $X$, hence the same permitted classes apply. Each becomes a
reduced class at that prime offset. By the
[GRH prime number theorem in progressions](https://arxiv.org/abs/2003.01925)
the contribution is
$$
 V^{r-1}\frac{R}{\varphi(W)}
   \frac{L_X}{X}\int_{X+a}^{2X+a}\frac{dt}{\log t}
   +O_H(X^{-1/2+o(1)})
 =\mathfrak S_y+O_H(1/L_X+X^{-1/2+o(1)}).
$$
Indeed $W\le y^y=X^{o(1)}$ absorbs all class counts and fixed powers of
$V$. For large $p$, $\nu_p=r$ and each factor is $1+O_H(p^{-2})$, so
$\mathfrak S_y=\mathfrak S(H)+O_H(1/y)$. If a local obstruction occurs,
the fixed tuple count is eventually zero. Thus for each fixed admissible
pattern the necessary and sufficient remaining estimate is
$$
 \boxed{\sum_{\substack{J\subseteq H\\|J|\ge2}}
   \left\langle\prod_{a\in J}e(n+a)\prod_{b\in H\setminus J}g(n+b)\right\rangle_X
      =o(1).}                                                   \tag{13}
$$
Only the sum must vanish for this pattern. For $H=\{0,2\}$ it reduces to
$\langle e(n)e(n+2)\rangle_X=o(1)$ with main term
$2C_2=2\prod_{p>2}(1-(p-1)^{-2})$. A limsup strictly above $-2C_2$
suffices for infinitely many twins but is stronger than mere infinitude.
See also [TiltedPrimeOrdinate](TiltedPrimeOrdinate.lean) for the finite
shift-two identities. Neither the operator estimates nor RH, GRH and
simplicity in the arguments here establish (11), (12) or (13).

### Exact recovery in a local Mellin Gram matrix

Here is a way to express (13) directly in prime modes while preserving
the fixed shifts. Translate offsets to start at zero, write $d=\max H$ and
fix $M>d$. For each integer $b$ from $X-M+1$ through $2X+d-1$ take
$I_b=(b,b+M]\cap(X,2X+d]\cap\mathbb Z$ and $y_b=b+(M+1)/2$. Index the
following matrix by **all integers** in $I_b$. Set
$$
 \xi_n=y_b\log(n/y_b),\qquad
 \phi_n(t)=e^{2\pi i t\xi_n},\qquad
 B_b(j,n)=\int_{-1/2}^{1/2}\overline{\phi_j(t)}\phi_n(t)\,dt
         = S(\xi_n-\xi_j).
$$
These distinct exponential functions are linearly independent by the
Vandermonde derivative test. More quantitatively
$\xi_n-\xi_j=(n-j)(1+O(M/X))$, hence each off-diagonal entry is
$O(M/X)$ by the sine zero at the nonzero integer $n-j$.
The diagonal is one, so $\|B_b-I\|_{\rm op}\ll M^2/X$ by the row sums.
Even $M=o(\sqrt X)$ gives a uniformly well-conditioned inverse.

For the observed prime row $U_b=\sum_{p\in I_b\cap\mathbb P}\phi_p$, form
$z_b(j)=\int_{-1/2}^{1/2}\overline{\phi_j}U_b\,dt$.
Then $a_b=B_b^{-1}z_b$ is exactly the prime indicator vector. With
nonzero known prime weights instead, divide the recovered components by
the same weights. Only Mellin heights $|2\pi t y_b|\le\pi y_b$ enter.
Each possible anchor belongs to exactly $M-d$ complete windows, giving
$$
 \frac{(\log X)^r}{X(M-d)}\sum_b
 \sum_{\substack{X<n\le2X\\n,n+d\in I_b}}
 \prod_{j\in H}a_b(n+j)
 =\frac{(\log X)^r}{X}\#\{X<n\le2X:n+H\subset\mathbb P\}.
$$
The required limit of this signed-mode reconstruction is $\mathfrak S(H)$.
This exact readout uses local row data before taking a bulk limit. Its
conditioning does not control correlations between different recovered
entries. Translating a fixed pattern affects the original normalized dyadic
count by $O_H((\log X)^r/X)$ at the endpoints.

## Formal scope

The matrix module proves the real-parameter cofactor identity for arbitrary
directions at Hermitian matrices over the reals or complexes, a signed real
upper estimate, and the spectral trace-norm Lipschitz bound. The Hilbert
module proves the extended nuclear-norm bound for the variational definition
of the gap on positive contractions. Its derivative theorem takes convergence
of the finite determinants, convergence of the signed cofactors and a uniform
quadratic error as hypotheses. The proof of those hypotheses, the equivalence
with the Fredholm eigenvalue product, the sharper maximum bound, the DPP
and kernel applications, and the arithmetic reductions here are paper arguments.
