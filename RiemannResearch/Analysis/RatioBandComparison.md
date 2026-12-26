# How much of the reflected ratio is determined by a short Mellin band?

This continues [(7) and (8) of TwoScaleLaplace](TwoScaleLaplace.md).
Under RH we obtain a signed **near-pair** criterion involving only
finite sums of the actual ratio coefficients. In particular, for one
shift the sum at cutoff $B$ is $-AB/2+O_A(1)$, and moving that cutoff by
$c$ changes it by $-Ac/2+o(1)$. Its constant term is unresolved.
A circular example below measures a strictly positive error in inferring
the missing term from short Fourier data and reflection alone.

## 1. The statistic to test

Set $L=\log T$, $\delta=2\pi/L$, $s=1/2+iY$, with $Y$ uniform on
$[T,2T]$. Fix $A>0$, $a=A/L$, $p=e^{-A}$. Use a nonempty list
$\boldsymbol x=(x_1,\ldots,x_m)$ of rational shifts, with repetitions
allowed. Set $P=p^m$. For a function $f$ write
$f_{\boldsymbol x}(s)=\prod_j f(s+i\delta x_j)$. Put

$$
 H=\xi(s)/\xi(s+a),\qquad Q=\xi(s-a)/\xi(s+a),\qquad
 R=\zeta(s)/\zeta(s+a),\qquad X=H_{\boldsymbol x}/\sqrt P .
$$

The completed function is entire. Take $D,J$ to be the Dirichlet
polynomials of $R_{\boldsymbol x}$ and
$(\zeta(\cdot-a)/\zeta(\cdot+a))_{\boldsymbol x}$ through
$T/L^{20+6m^2}$. Thus $U=X-D$ and $K=Q_{\boldsymbol x}-P J$.
These are exactly the reflected variables of the previous note.
In the real inner product $\Re\mathbb E f\bar g$, (7) supplies
$F,r,d$, the limits of $\|D\|^2+2\langle D,U\rangle$,
$\langle U,K\rangle$ and $\|K\|^2$ respectively. In particular

$$
 \|U-\lambda K\|^2-(W_*-F-2\lambda r+\lambda^2 d)
 =\mathbb E|X|^2-W_*+o(1).                                      \tag{9}
$$

This holds for any fixed real $\lambda$, including $r/d$ when $d>0$
and zero otherwise. Here $W_*=\det(I-\sqrt g S\sqrt g)/P$, with $S$
the unit intensity sine projection and
$g(u)=1-\prod_j \frac{(x_j-u)^2}{(x_j-u)^2+(A/(2\pi))^2}$.

Let $u_n=\log n/L$ and set

$$
 c(n)=\sum_{n_1\cdots n_m=n}\prod_{j=1}^m
  \left(n_j^{-i\delta x_j}\prod_{\ell\mid n_j,\ \ell\ {\rm prime}}(1-\ell^{-a})\right).
$$

These are the coefficients of $R_{\boldsymbol x}$. Write $\tau_m$ for the
ordered factorization count, so $|c(n)|\le\tau_m(n)$.

Choose $B=(4/A)\log L+O(1)$, $k=\lceil4(B+2)\rceil$.
Let $V$ be a sum of $k$ independent uniforms on $[0,1/k]$ and define
$\chi(u)=\Pr(u\le B+V)$. This deterministic piecewise polynomial
equals one up to $B$, vanishes above $B+1$, and has Lipschitz constant
at most $k$ by conditioning on one summand's complement. Define

$$
 \begin{aligned}
 \Phi(u)&=\left|\sum_j e^{-2\pi i x_j u}\right|^2,\quad
 \nu(du)=\Phi(u)(1-e^{-Au})^2\,du/u,\quad
 \mu=\sum_{j\ge0}\nu^{*j}/j!,\\
 \mathcal D_T(B)&=\int_{[0,\infty)}\chi^2\,d\mu,\qquad
 a_n=c(n)\chi(u_n)/\sqrt n,\qquad \Delta_{nl}=\log(n/l),\\
 \mathcal O_T(B)&=2\Re\!\!\sum_{\substack{1\le l<n\le T^{B+1}\\
                          \Delta_{nl}\le L^2/T}}
 a_n\bar a_l\ e^{-3iT\Delta_{nl}/2}
 \operatorname{sinc}(T\Delta_{nl}/2)
 e^{-(T\Delta_{nl}/L)^2/2}.
 \end{aligned}
$$

Here $\operatorname{sinc}(t)=\sin(t)/t$, extended by one, and
convolution is additive with zeroth power $\delta_0$. The measures
live on $[0,\infty)$. The main estimate is

$$
 \boxed{\ \mathbb E|X|^2=\mathcal D_T(B)+\mathcal O_T(B)+o(1).\ } \tag{10}
$$

Only $l\ge(e^{L^2/T}-1)^{-1}\sim T/L^2$ can occur in the signed sum,
since $l+1\le n$. Thus every unequal pair lies beyond the two short
polynomials. The phase uses the exact logarithm. Replacing it by
$(n-l)/l$ term by term would require a separate cancellation argument.

By (9), **(8) is equivalent to**
$\mathcal O_T(B)+\mathcal D_T(B)\longrightarrow W_*$. By the
determining family in Section 2 of the previous note, proving this
for every such list at a common $A$ would give the sine point-process
limit for the unfolded zeros. In particular, (10) makes no use of an
assumed equality in law between a Mellin projection and those zeros.

## 2. Proof of (10)

### Mellin inversion at growing length

Uniformly for $T/2\le Y\le 3T$,

$$
 X=R_{\boldsymbol x}(s)+O(1/L)
   =\sum_{n\le T^{B+1}} a_n n^{-iY}+O(1/L).                       \tag{11}
$$

Constants here and below may depend on the fixed list and $A$.
In the strip $-A/2\le\Re z\le L/2+1$, $|\Im z|\le TL/4$,
the product $R_{\boldsymbol x}(s+z/L)$ is bounded. Indeed the RH paired
product for $\xi$ contracts for each quotient when the real part of
its numerator argument is at least $(1-a)/2$. The denominator is
zero-free and the imaginary parts are comparable to $T$. Uniform
Stirling for the elementary factors gives $H/R=\sqrt p(1+O(1/L))$
by continuation across numerator zeros. This also proves the first
equality in (11).

For $b=L/2+1$, the polynomial on the right of (11) equals

$$
 \frac1{2\pi i}\int_{b-i\infty}^{b+i\infty}
 R_{\boldsymbol x}(s+z/L)\,e^{Bz}
  \left(\frac{e^{z/k}-1}{z/k}\right)^k\frac{dz}{z}.
$$

Indeed the multiplier divided by $z$ is the bilateral Laplace transform
$\int_{\mathbb R}\chi(u)e^{zu}\,du$ by integrating to $B+V$.
Inversion is absolute and the Dirichlet series is absolutely bounded
by $\zeta(1+1/L)^m\ll L^m$. The multiplier in modulus, including
$1/z$, is at most

$$
 |z|^{-1}e^{(B+1)\max(0,\Re z)}\min(1,2k/|z|)^k .
$$

Truncate at heights $\pm TL/4$ and move to $\Re z=-A/2$. The tails
and horizontals together cost
$O((1+L)^{m+1} e^{(B+1)b}(8k/(TL))^k)=o(T^{-1})$.
Only $z=0$ contributes a residue, namely $R_{\boldsymbol x}(s)$.
The left integral costs $O_A(e^{-AB/2}\log(2k))=o(1/L)$ by splitting
at $|z|=4k$. This proves (11) without a Dirichlet expansion on the
critical line.

### Exact Fourier localization

Call the polynomial $S_T(Y)$. It is bounded on $[T/2,3T]$ by (11),
and everywhere by
$\sum |a_n|\ll T^{(B+1)/2}(1+(B+1)L)^m$, by summing the factorization
count and partial summation. In particular $(\sum |a_n|)^2\le e^{L^2/4}$
for all sufficiently large $T$. Add independent centered Gaussian
noise of standard deviation $T/L$ to $Y$. The change in its density in
$L^1$ is at most $2\mathbb E|\mathcal N(0,1)|/L$ by translation of an
interval. Applied to $|S_T|^2$ inside $[T/2,3T]$ this costs $O(1/L)$.
Outside this interval the smoothed probability is $O(e^{-L^2/8})$,
and the sharper polynomial bound $e^{O(L\log L)}$ for the square
makes the contribution negligible.

The characteristic function of this smoothed height at $-\Delta$
is exactly the three factors in $\mathcal O_T$. The discarded pairs
with $|\Delta|>L^2/T$ cost at most $e^{-L^2/2}(\sum|a_n|)^2$.
Thus (11) gives (10) with $\sum |a_n|^2$ in place of $\mathcal D_T$.
All expansions here are finite. One may realize both height laws in a
single real Hilbert space using the uniform and Gaussian random
variables on a fixed product probability space.

### The diagonal on a growing interval

Let $R_0=B+1$, $f(u)=\Phi(u)(1-e^{-Au})^2$. The arithmetic diagonal
satisfies

$$
 \sum |a_n|^2=\mathcal D_T(B)+
 O\!\left((2+R_0)^{C_m}/L\right).                               \tag{12}
$$

Here and below $C_m$ can be increased to absorb polynomial factors.
We give details because weak convergence on a fixed compact set alone
does not justify the claimed absolute error.

Use only primes $\ell$ with $u_\ell\le R_0$. In the positive convolution
product of the measures
$\delta_0+\sum_{j\ge1}|c(\ell^j)|^2\ell^{-j}\delta_{ju_\ell}$,
the integral of $\chi^2$ equals the exact sum. At a prime the squared
coefficient is $f(u_\ell)$. At a positive power,

$$
 |c(\ell^j)|\le {j+m-1\choose m-1}\min(1,A u_\ell),
$$

since every ordered factorization has a positive exponent and all
phases are unimodular. Replacing each local measure by the convolution
exponential of $f(u_\ell)\ell^{-1}\delta_{u_\ell}$ costs in total
variation at that prime $O_m(\min(1,A^2u_\ell^2)/\ell^2)$.
This follows by summing the terms of degree at least two, using
$\ell\ge2$. The sum of these errors is $O(1/L^2)$.

Set $\nu_T=\sum_{\ell} f(u_\ell)\ell^{-1}\delta_{u_\ell}$ with the same
prime restriction. Both $\nu_T$ and $\nu|_{[0,R_0]}$ have mass
$O_m(\log(2+R_0))+O_{A,\boldsymbol x}(1)$. More precisely, for a bounded
Lipschitz test $\psi$ on $[0,\infty)$,

$$
 \left|\int\psi\,d(\nu_T-\nu|_{[0,R_0]})\right|
 \ll (1+R_0)(\|\psi\|_\infty+\operatorname{Lip}\psi)/L.
$$

Indeed Mertens' first theorem for primes gives
$\sum_{u_\ell\le v}(\log\ell)/(\ell L)=v+O(1/L)$ uniformly for
$v\ge0$. Integrate by parts with $\psi(u)f(u)/u$. The factor $f(u)/u$
extends smoothly by zero in value at the origin and has bounded
derivative on the positive half-line. The mass bound follows as well
by taking $\psi=1$, since $R_0=O(\log L)$.

Telescoping the prime product now costs at most the sum of local
errors times $\exp(\|\nu_T\|+O(1/L^2))$, by multiplication of total
masses. To replace $\exp_*(\nu_T)$ by $\exp_*(\nu|_{[0,R_0]})$,
telescope each convolution power, applying the Lipschitz estimate to
translates of $\chi^2$ which have Lipschitz constant at most $2k$.
If $M$ is the larger mass the extra factor is at most
$\sum_{j\ge1} jM^{j-1}/j!=e^M$. No mass above $R_0$ affects this test.
This proves (12), hence (10).

For example the continuous counterterm for any list can also be
calculated by partial fractions. For $\Re z>0$ and
$\omega_{ij}=2\pi(x_i-x_j)$ its measure has transform

$$
 \int e^{-zu}\,d\mu(u)=
 \prod_{i,j}\frac{(z+i\omega_{ij}+A)^2}
 {(z+i\omega_{ij})(z+i\omega_{ij}+2A)} .
$$

Expand $\Phi$, integrate the two exponential differences by the
Frullani formula, and exponentiate. Equivalently integrate
$e^{-(z+i\omega)u}(1-e^{-Au})/u$ by writing its second factor as
$\int_0^A e^{-tu}\,dt$, and subtract the translate by $A$.

## 3. What cancels, and what is still needed

Since $|X|\le P^{-1/2}$, the signed sum is
$-\mathcal D_T(B)+O(1)$ for every fixed list. For two allowed cutoffs,

$$
 \mathcal O_T(B_2)-\mathcal O_T(B_1)=
 -(\mathcal D_T(B_2)-\mathcal D_T(B_1))+o(1).                     \tag{13}
$$

The common height statistic cancels even if it has no limit.

For **one shift**, the transform is
$1+(A/2)(1/z-1/(z+2A))$, hence
$\mu=\delta_0+(A/2)(1-e^{-2Au})\,du$.
For independent copies of $V$,

$$
 \int_0^\infty\chi^2\,du
 = B+\mathbb E\min(V_1,V_2)=B+1/2+O(k^{-1/2}).
$$

Indeed $\operatorname{Var} V=1/(12k)$, and the mean absolute difference
is at most $\sqrt{2\operatorname{Var}V}$. The exponentially weighted
integral is $1/(2A)+O_A(e^{-2AB})$ by the plateau. Consequently

$$
 \begin{aligned}
 \mathcal D_T(B)&=3/4+(A/2)(B+1/2)+o(1),\\
 \mathcal O_T(B+c)-\mathcal O_T(B)&=-Ac/2+o(1).
 \end{aligned}
$$

This determines the signed contribution of the change of cutoff,
including all its cross terms. By the one-shift determination of
$W_*=1+A/2$ in the preceding note, the remaining test is exactly

$$
 \boxed{\ \mathcal O_T(B)+AB/2\ \longrightarrow\ (1+A)/4.\ }     \tag{14}
$$

In fact, the difference of the two sides in (14) is
$\|U-\lambda K\|^2-G(p)+o(1)$, where
$G(p)=(1-p)^4(1+4p+p^2)/(36(1-p^4))$.
By (5) and (6) of the preceding note its lower limit is at least
$-G(p)$ and its upper limit at most $(1-p^2)/4$.
The error in just this one equation is a bounded, order-one issue.
Even (14) alone would not settle the joint tests.

## 4. A test of Fourier rigidity

We now show why even exact short coefficient Grams and the pointwise
reflection identities leave a gap. The lattice idea is related to
[Lagarias and Rodgers, Theorem 4.7](https://arxiv.org/abs/1905.12123)
and their [work on band-limited mimicry](https://arxiv.org/abs/1907.03391).
We calculate an explicit finite ratio moment.

### Two circular laws with the same short Grams

In this section alone let $N$ be the number of points, $J=qN$ for a
fixed integer $q\ge1$, and $M=N+J$. Use the density
$|\det[\lambda_i^d]_{1\le i\le N,\,0\le d<N}|^2/N!$ against either
independent uniform circle points or independent uniform $M$th roots
of unity. In the second law also rotate the whole sample by one
independent uniform angle. Both samples are simple, and normalization
follows by expanding the determinants and using orthogonality.

In each coordinate the exponents in a Vandermonde times an analytic
polynomial of total degree at most $J$ lie between $0$ and $M-1$.
In that box the two monomial Gram matrices coincide by character
orthogonality. Thus the expectations of products of any two such
polynomials, with the second conjugated, agree exactly. Rotation
preserves this identity and also kills unequal homogeneous degrees
of any size.

Write $\rho=e^{-A/N}$, so $p=\rho^N$, and use

$$
 R(z)=\prod_{i=1}^N\frac{1-z\lambda_i}{1-\rho z\lambda_i},
 \qquad Q(z)=p\prod_{i=1}^N\frac{1-z\lambda_i/\rho}{1-\rho z\lambda_i},
 \qquad H(z)=\sqrt p\,R(z).
$$

For $|z|=1$, $|Q|=1$, $H\bar Q=\bar H$, and $|H|\le1$ pointwise.
Take products at $ze^{-2\pi i x_j/N}$. The Taylor coefficient of degree
$d$ in $z$ is homogeneous of degree $d$ in the points. Therefore
short Grams agree for every list, even for distinct choices of list
and of numerator. A full ratio paired with a degree $\le J$ polynomial
sees only these same short coefficients by rotation.

To check the precise link with (7), for $v=h$ use the product of
$R$ and for $v=k$ the product of $Q/p$, with
$h(u)=1-e^{-Au}$, $k(u)=e^{Au}-e^{-Au}$.
Their logarithms in a neighborhood of zero have coefficient at
degree $l$ equal to
$-v(l/N)\sum_j e^{-2\pi i x_j l/N}\operatorname{Tr}(\Lambda^l)/l$,
where $\Lambda=\operatorname{diag}(\lambda_i)$.
In the continuous model the Diaconis–Shahshahani identity
([Rodgers, Theorem 4.7](https://arxiv.org/abs/1502.05658))
then gives the degree $d\le N$ cross Gram as

$$
 [z^d]\exp\!\left(\sum_{l=1}^N
    \Phi(l/N)v(l/N)w(l/N)\frac{z^l}{l}\right).
$$

Indeed distinct partitions are orthogonal and a partition with
multiplicities $a_l$ has squared power-sum norm $\prod_l l^{a_l}a_l!$.
Summing through degree $N$ converges to $\mu_{vw}([0,1])$ of the
preceding note. Each fixed convolution order is a Riemann sum over
a simplex, the density extends continuously at zero, and the tail
is bounded uniformly by an exponential series. Rotation gives mean
one for the unscaled products, and reflection supplies the remaining
full cross entry. This proves (7) for both laws with degree $N$ heads.
It does not identify either model with the primes.

### The full ratio moment differs

For one shift set $\sigma(t)=(1-t)/(1+t)$ and $w=\rho^J=p^q$.
Then

$$
 \begin{aligned}
 E_{\rm circ}|R|^2&=1+N\sigma(\rho),\\
 E_{\rm grid}|R|^2&=1+
 \frac{N\sigma(\rho)(1-w^2)+w^2(1-p)^2}{1-p^2w^2}.              \tag{15}
 \end{aligned}
$$

To see this, put $e_d=(\lambda_i^d)_i$. Multiply the Vandermonde
by $R(z)$ by multiplying its rows. From each column except the last
subtract $\rho z$ times the next column in ascending order of index.
The first $N-1$ columns become $e_d-ze_{d+1}$, and the last becomes

$$
 e_{N-1}-(1-\rho)\sum_{i\ge0}\rho^i z^{i+1} e_{N+i}.
$$

Expansion gives the original determinant and, for each $0\le d<N$,
$i\ge0$, the determinant with column $d$ replaced in place by $e_{N+i}$,
times $-(1-\rho)\rho^i z^{N+i-d}$. Indeed omitting $d$ requires the
$N-1-d$ successive shifted columns, whose signs cancel the permutation
moving the last column into position $d$. This expansion converges
absolutely for each $N$ on the circle.

In the continuous case all those exponent sets are different, with
squared determinant norm $N!$. Summing the geometric squares gives
the first line of (15). On the grid reduce exponents modulo $M$
before the common rotation. For $0\le i<J$ these sets still give
distinct orthogonal determinants, contributing
$N\sigma(\rho)(1-w^2)$. For $J\le i<M$ a column repeats unless
$i=J+d$. All these surviving terms have degree $M$ and the original
determinant, with combined amplitude
$-\sum_{d<N}(1-\rho)\rho^{J+d}=-w(1-p)$.
Every subsequent block of $M$ indices repeats this calculation with
amplitude multiplied by $\rho^M=pw$ per block. Different blocks
are orthogonal by rotation since their degree intervals are disjoint.
This proves the second formula. Already at degree $J+j$, $1\le j<N$,
the lost squared mass is $w^2\sigma(\rho)(1-\rho^{2j})$.

Subtracting in (15) gives

$$
 \frac{w^2(1-p^2)}{1-p^2w^2}
 \left(N\sigma(\rho)-\sigma(p)\right)
 \ \longrightarrow\
 \frac{w^2(1-p^2)}{1-p^2w^2}
 \left(\frac A2-\tanh(A/2)\right)>0.                              \tag{16}
$$

The limit uses the derivative of the exponential at zero. Strict
positivity follows also by differentiating
$t(1+e^{-t})+2e^{-t}-2$, whose derivative is $1-(1+t)e^{-t}>0$ for
$t>0$. The continuous mean tends to $1+A/2$ as required. The same
gap (16) persists in the reflected residual for **any** fixed real
weight, since all other terms in its expansion agree at finite $N$.

For example on the $2N$ grid the degree $2N$ amplitudes of $R$ and $Q$
relative to the original determinant are $-p(1-p)$ and $-p(1-p^2)$.
For $Q$ the first columns use $z/\rho$ instead of $z$, and the
replacement coefficient including $p$ becomes
$-(1-\rho^2)\rho^{i+d}$. Summing at $i=N+d$ gives the stated return.
At the fitted weight $\lambda=2(1-p^3)/(3(1-p^4))$ this frequency
alone contributes $p^2(1-p)^6/(9(1+p^2)^2)$ to the squared residual.

The obstruction concerns **fixed finite multiples** of the known
degree range. It vanishes as $q$ grows without bound. Uniqueness
of a function from its whole Mellin or Fourier transform is consistent
with (16). Neither circular law is a counterexample to any theorem
about $\zeta$ under RH or GRH. The unresolved input is signed arithmetic
information in (10) at order one for the actual coefficients.

## 5. Verification boundary

[RatioLongBand.lean](RatioLongBand.lean) proves the finite diagonal
and pair split, the Gaussian bound under the stated coefficient
majorant, the spacing inequality, the prime-power tuple bound, the
one-shift transform algebra and diagonal limit with its two integral
inputs, stability of squared norms, cutoff subtraction and the
conditional equivalence with (8).
[RatioAlias.lean](RatioAlias.lean) proves character orthogonality in
the box, the missing geometric sum, first block, return and repeated
block calculation for $2N$, the general formula for the difference
given the two means, its limit and strict positivity, and reflection
algebra. The contour, smoothing law, prime summation, integral inputs,
determinant expansion and probability arguments are paper proofs.
Neither file asserts the signed limit or GUE. Neither GRH nor
simplicity is needed in these partial results.
