# A one-sided Fourier test for the Vandermonde law

[Lean finite comparison and actual ordinate sums](Analysis/VandermondeFejer.lean)

## Which law is at issue?

We take RH, GRH, ERH and simplicity as inputs. Only RH is needed for the
restricted correlation results used below. Simplicity lets us identify
occurrences with distinct ordinates. GRH and ERH have not supplied the missing
estimate. The finite comparisons apply even with repeated heights.

Put $y_j=\gamma_j\log|\gamma_j|/(2\pi)$ for the positive ordinates.
For each $k\ge1$ use ordered distinct labels $j_0,\dots,j_k$ through $T$,
$x_i=y_{j_i}-y_{j_0}$, and write
$$
\mu_T=\frac{1}{N(T)}\sum_{j_0,\ldots,j_k}^{*}\delta_x,\qquad
\rho(x)=\det[S(x_i-x_j)]_{0\le i,j\le k},\qquad x_0=0,
\quad S(v)=\frac{\sin\pi v}{\pi v},\quad S(0)=1.
$$
We seek vague convergence to $\rho(x)\,dx$ at every order. The fixed
configuration has no joint Lebesgue density. The distribution above comes
from averaging over the anchor. The order $k+1$ determinant is also the
order $k$ reduced sine Palm determinant by the Schur complement at $0$.

The finite circular model on a circle of length $n$ with $n$ points has
ordered-label density
$$
\frac1{n!\,n^n}\prod_{i<j}|e^{2\pi i z_i/n}-e^{2\pi i z_j/n}|^2.
$$
Indeed this is the squared determinant of the $n$ orthonormal Fourier
columns divided by $n!$. Integrating out labels by orthogonality gives
the correlation determinant of $n^{-1}\sum_{r=0}^{n-1}e^{2\pi i r(x-y)/n}$.
Removing row and column phases gives the real kernel
$\sin(\pi v)/(n\sin(\pi v/n))\to S(v)$. Thus the bulk target is a local
correlation limit of a Vandermonde-squared law. It does not assert that
each fixed-rank marginal equals a bare Vandermonde square.

## A result for the actual zeros on restricted tests (paper)

Use cycles in the Fourier support condition and radians in the cosine
tests below. Set $L(\eta)=|\sum_i\eta_i|+\sum_i|\eta_i|$. If $f$ is
Schwartz on $\mathbb R^k$ with compact Fourier support in $L<2$, then
under RH
$$
\mu_T(P f)\ \longrightarrow\ \int P f\,\rho
$$
for **every fixed polynomial** $P$. This includes all powers of the
squared Vandermonde in $(0,x_1,\ldots,x_k)$. Polynomial multiplication
only differentiates the Fourier transform.

Here are details for the anchor and cutoff conventions. Use
[Lagarias and Rodgers, Theorems 2.3, 2.4 and 3.1](https://arxiv.org/pdf/1905.12123)
for the density, restricted correlations (Montgomery, Hejhal and
Rudnick–Sarnak), and the obstruction. In their averaged formula use
$\chi(z_0)(P f)(z_1-z_0,\ldots,z_k-z_0)$, with $\chi$ nonnegative,
Schwartz, of integral one and sufficiently small compact Fourier support.
The frequency at the anchor is the frequency of $\chi$ minus the sum of
the other frequencies, so this test is admissible. Integration in the
anchor on the right gives the displayed integral. On the left we may
replace the smoothed restriction of $y_{j_0}$ to $[U,2U]$ by the sharp one
and restrict the other labels to the same interval, with $o(U)$ total
error before normalization. Indeed, each unit bin at height $v$ contains
$O(\log(2+|v|))$ entries by Riemann–von Mangoldt. The error of smoothing
decays faster than any power of distance to the nearest endpoint. For a
tuple crossing an endpoint, some gap is at least the anchor's distance
to that endpoint. Summing the Schwartz tails over unit gap bins leaves
$O_{f,P,k}(\log^{k+1}(2+U))$ per cut. The same bounds cover the finitely
many low entries. Dyadic summation up to $Y=T\log T/(2\pi)$ costs only
a further logarithmic factor in the cut errors. Summing the $o(U)$
terms gives $o(Y)$ and $N(T)\sim Y$. This also gives the corresponding
formula with all positive labels through $T$.

Taking $f$ nonnegative and nonzero, one can even normalize
$\Delta^{2m}f\,\mu_T$ to a probability measure and obtain convergence of
all its polynomial moments. The half-lattice example in Theorem 3.1 has
the same moments and misses all gaps in $(0,1/2)$. The same cutoff
argument applies to it by separation. Thus these moments cannot identify
the desired distribution.

## The one-sided comparison

Let $g=x_1$, $a=e_1$, $b\ge0$ integrable, $w=b\,\mathrm{sinc}^2(g/2)$,
where $\mathrm{sinc}(r)=\sin(r)/r$ has value one at zero. Define
$$
 A_T(v)=\mu_T(w\cos(v\cdot x)),\quad
 B(v)=\int w\rho\cos(v\cdot x)\,dx,\quad E_T(v)=[A_T(v)-B(v)]_+ .
$$
Write $q=b\rho/g^2$ with value zero at a tie, $W=\int |q|$ and
$C(v)=\int q(x)\cos(v\cdot x)\,dx$. The density is the determinant
of the positive semidefinite matrix $K_{ij}=S(x_i-x_j)-S(x_i)S(x_j)$.
Scaling the first row and column by $1/g$ bounds its new first diagonal
by $\pi^2/3$ and the others by one. Thus
$0\le\rho/g^2\le\exp(\pi^2/3)$ by $\det R\le\exp(\mathrm{tr}(R-I))$.
At a tie the original determinant vanishes. In particular $W<\infty$.
The identity $w\rho=(2-2\cos g)q$ gives exactly
$$
 B(v)=2C(v)-C(v+a)-C(v-a).
$$
Define the unnormalized sum
$$
 P_m(F;u)=\sum_{i,j=0}^{m-1}
 \left[F((i-j)a)+F(u+(i-j)a)\right].
$$
For actual tuples this equals the integral against $\mu_T$ of
$w(1+\cos(u\cdot x))|\sum_{j=0}^{m-1}e^{ijg}|^2$, hence is nonnegative.
For the comparison it is exactly
$$
 P_m(B;u)=\sum_{v\in\{0,u\}}^{\rm list}
 [2C(v)-C(v+ma)-C(v-ma)]\le8W,
$$
where both terms count even for $u=0$. With $D_T=[B-A_T]_+$ we get
$$
 P_m(D_T;u)=P_m(E_T;u)+P_m(B;u)-P_m(A_T;u).
$$
The $m$ diagonal terms in the shifted sum therefore give
$$
 \boxed{m|A_T(u)-B(u)|\le8W+P_m(E_T;u).}
$$
The estimate holds at every height and does not require a minimum gap.
It suffices to bound positive excess on just the two indicated progressions
for each target mode. A uniform upper error $\epsilon$ on those finitely
many modes costs at most $8W/m+2m\epsilon$ after division. For convergence
one can take $T\to\infty$ first at fixed $m$, then $m\to\infty$.

## A single weight per order suffices (paper)

For clarity, the open inequality is
$$
 \tag{H} \limsup_{T\to\infty} A_T(v)\le B(v).
$$
We need it only at rational radian vectors $v$ outside the region covered
below. No sine-mode inequalities are required.

Choose a strictly positive even Schwartz function $b_0$ with Fourier
support in $L<1/4$, invariant under the involution
$Jx=(-x_1,x_2-x_1,\ldots,x_k-x_1)$ which exchanges the anchor and first
label. Such a function exists. Square the inverse transform of a nonzero
real even smooth bump of sufficiently small support, then average over
translations in the unit ball. Strict positivity follows from real
analyticity of the inverse transform. Add its composition with $J$ and
use $L(J^t\eta)=L(\eta)$. Set
$$
 b(x)=b_0(x)(1+\tfrac12\sin(g/2)),\qquad w_0=b_0\,\mathrm{sinc}^2(g/2).
$$
Thus $w$ is nonnegative, but distinguishes the two orientations of a
gap. Its Fourier support lies in $L\le R=1/4+3/(2\pi)<2$. The restricted
theorem already proves equality for $L(v/(2\pi))<2-R$.

Here is the full recovery argument.

1. For every compact set the masses of $\mu_T$ are bounded for large $T$,
   by positivity of $b_0$ and convergence of $\mu_T(b_0)$. Take any vague
   subsequential limit $\nu$. The second moments $\mu_T(|x|^2 b_0)$
   are bounded by the same restricted theorem, so the $w$-weighted cosine
   integrals pass to the limit. The comparison proves that the even part
   of $w(\nu-\rho\,dx)$ is zero, by continuity from rational frequencies
   and uniqueness of the Fourier transform of a finite measure.
2. Put $\sigma=\nu-\rho\,dx$. Both measures are $J$-invariant by label
   exchange, with $|\det J|=1$. The involution commutes with reflection.
   Applying it gives the same vanishing for $(w\circ J)\sigma$. Adding
   and subtracting, the even parts of $w_0\sigma$ and
   $\sin(g/2)w_0\sigma$ vanish. The first signed measure is odd. The
   second is therefore even and must be zero.
3. Outside $g\in2\pi\mathbb Z$ these factors are nonzero, so $\nu=\rho\,dx$
   there. The exceptional hyperplanes have zero target mass. Positivity
   and $\nu(b_0)\le\liminf_T\mu_T(b_0)=\int b_0\rho$ along the subsequence
   exclude any extra mass on them. Thus every vague limit agrees with
   the sine correlations, including the diagonals.

This proves the all-order anchored correlation criterion. To pass from
compact tests to Schwartz tests, one can first dominate the Schwartz tail
by positive restricted tests as explained below.

Indeed, for a Schwartz test $F$ take $c_n=\sup_{n+[0,1]^k}|F|$
on integer cubes. The sum of $c_n b_0(x-n)$ over the exterior cubes,
divided by the minimum of $b_0$ on $[0,1]^k$, is a Schwartz majorant on
that tail with the same spectral restriction. Its limiting integral
tends to zero by $\rho\le1$ and summability of $c_n$. For an ordinary
order $k+1$ Schwartz test $\Phi$, integrate out the common shift to get
$F(x)=\int\Phi(t,t+x_1,\ldots,t+x_k)\,dt$. Subtract the cumulative
anchored sums at unfolded cutoffs $2U$ and $U$, divide by $U$ and use
the same endpoint estimates as above. This gives the translation-averaged
GUE correlation formula of Lagarias and Rodgers, Conjecture 2.1.
Conversely that formula applied to the anchored test gives (H).

## How far the known estimates reach

Put $D=\{v:L(v/(2\pi))<2-R\}$. For any even integer $n\ge2$ and
$v_0\in\overline D$, Taylor's formula gives the actual bound
$$
 \limsup_T |A_T(v)-B(v)|
 \le \frac{2}{n!}\int |(v-v_0)\cdot x|^n w(x)\rho(x)\,dx .
$$
First take $v_0\in D$. All Taylor coefficients cancel in the limit by
the polynomial version of the restricted theorem, including those with
sine. The two integral remainders use the unmodulated even moment,
whose convergence is known. Now approach the boundary. This gives
arbitrary algebraic order at the edge of $D$ with constants depending
on $n$. It does not justify sending $n$ to infinity at a fixed exterior
frequency. In fact the same argument applies to the half-lattice model.

For $v$ sufficiently far out $B(v)=0$. Expanding the determinant in
permutations and using the Fourier representation of $S$ shows that
each coordinate of the frequency of $\rho$ lies in $[-1,1]$ in cycles,
before convolution with the compact support of $\widehat w$. The
unresolved comparison there is simply $\limsup_T A_T(v)\le0$.
Between the proven region and that exterior one must retain the signed
$B(v)$. Establishing these inequalities for the zeros is open in this work.

This detects the half-lattice obstruction directly. At $v=4\pi e_1$,
the model coefficient vanishes because its first frequency in cycles
is 2, while the support is bounded by $1+R/2<2$. On the half-lattice
$\cos(v\cdot x)=1$ identically, so the coefficient tends to
$\int w\rho>0$ by the restricted theorem. The same strict failure persists
at some rational vector by the uniform first moment bound and continuity.
Thus even the first missing sign is substantive.

## Exact finite trace form of the remaining bound (paper)

There is a way to state the arithmetic target without a provisional point
process. Define $Z_T(s)=\sum_{0<\gamma_j\le T} e^{isy_j}$ and
$\widehat w(\eta)=\int w(x)e^{-2\pi i\eta\cdot x}dx$. Put
$t=v+2\pi\eta$ and $t_0=-\sum_{i=1}^k t_i$. Then
$$
 A_T(v)=\frac{1}{N(T)}\Re\int \widehat w(\eta)
 \sum_{\mathcal P}\prod_{D\in\mathcal P}
 \left[(-1)^{|D|-1}(|D|-1)!\,
 Z_T\Big(\sum_{j\in D}t_j\Big)\right]\,d\eta .
$$
Here $\mathcal P$ runs over all partitions of $\{0,\dots,k\}$. Fourier
inversion gives the phases. For each block, identify its labels and sum
over the single remaining occurrence. The displayed coefficients remove
coincident labels by Möbius inversion. To check them directly, for a
given equality class of size $r$, sum over its partitions and equip each
block with a cyclic order. This sums the signs of all permutations on
$r$ letters, giving zero for $r>1$ and one for $r=1$.

For pairs this becomes the weighted power $|Z_T(t_1)|^2-N(T)$.
For triples the integrand before multiplication by $\widehat w$ is
$$
 Z_T(t_0)Z_T(t_1)Z_T(t_2)-\sum_{i=0}^2 |Z_T(t_i)|^2+2N(T).
$$
The skew part of the chosen weight can make its Fourier transform complex.
Take the real part only after multiplication. Dropping the lower-order
terms or replacing the integrand by its modulus would change the target.

## Verification boundary

The Lean declarations `band_diff`, `signed_balance`, `comparison`,
`actual_packet`, `quotient_bound`, `sine_diff` and `actual_sine_limit`
cover the finite algebra, the actual tuple sums, the integrable primitive
for the sine determinant, and the conditional convergence of cosine modes.
The last theorem assumes vanishing positive excess at every real frequency.
The restricted-support theorem, the rational-frequency reduction,
orientation recovery, trace formula and passage to GUE are paper arguments.
There is no Lean proof of (H) or of unrestricted GUE here.
