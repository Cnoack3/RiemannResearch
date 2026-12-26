# Equal sine pairs can coexist with a strict curvature deficit

This is a statistical counterexample to the inference from pair data to
the point-process conclusion of (22). It concerns simple stationary
point processes. It makes no claim that the alternative process is the
zero set of an $L$-function. See also [MicroscopicPrimePairs](MicroscopicPrimePairs.md).

**Claim.** There exists a stationary simple process of intensity one with
the entire sine two-point density and all the restricted factorial tests
of [Lagarias–Rodgers, Theorem 2.4](https://arxiv.org/pdf/1905.12123),
for which some smooth nonnegative compactly supported $f$ satisfies

$$
 \mathbb E[(t\Xi(f))^2e^{-t\Xi(f)}]
  <\mathbb E[(t\Xi_{\sin}(f))^2e^{-t\Xi_{\sin}(f)}]
 \qquad (0<t<t_0).
$$

The cited theorem specifies the restricted tests. The construction
and the proof below are separate from that theorem.

## 1. A probability density on the circle

On the circle of length $N$ use the rank-$N$ projection

$$
 K_N(x,y)=\frac1N\sum_{r=0}^{N-1}e^{2\pi i r(x-y)/N}.
$$

Take the density $\det[K_N(x_i,x_j)]_{i,j\le N}/N!$ on labelled positions
with respect to Lebesgue measure. Expanding the square of the Fourier
determinant and integrating out labels by orthogonality gives the
factorial densities $\rho_{k,N}=\det[K_N(x_i,x_j)]_{i,j\le k}$.
In particular $0\le\rho_{k+1,N}(x,y)\le\rho_{k,N}(x)\le1$ by the
Gram determinant formula and unit diagonal. The density of all labels
has frequencies of absolute value at most $(N-1)/N$ in each coordinate.
Multiplying rows and columns by inverse phases exhibits local uniform
convergence of each $\rho_{k,N}$ to the sine determinant.

Choose a nonzero nonnegative Schwartz function $\phi$ with Fourier
support in $[-1/10,1/10]$ in cycles per unit length. The squared modulus
of an inverse transform of a smooth bump supported in $[-1/20,1/20]$
works. Set

$$
 w=2\phi,\qquad g(x)=\phi(x)(\cos(8\pi x)+\cos(16\pi x)).
$$

Then $|g|\le w$, $\widehat g$ is supported in radius $1/10$ of the four
frequencies $\pm4,\pm8$, and
$\int g^3=\frac34\int\phi^3>0$. The last identity follows by retaining the
constant coefficient, since $\widehat{\phi^3}$ vanishes at all nonzero
frequencies of this trigonometric cube.

Write $w_N,g_N$ for periodization to length $N$. Independently choose
$U$ uniform on $[0,1]$ and sites $u=U+j\bmod N$, $0\le j<N$. Independently
given the positions and grid, each label at $x$ selects at most one site,
with probabilities $\epsilon w_N(x-u)$, the remaining probability going to
no site. This is possible since
$\sum_u w_N(x-u)=\sum_{j\in\mathbb Z}w(x-U-j)=\int w$ by Poisson summation.
Choose $0<\epsilon\int w<1$.

If exactly three labels selected $u$, let $Z_u$ be the product over their
positions of $g_N(x-u)/w_N(x-u)$, interpreting $0/0=0$. Otherwise set
$Z_u=0$. Multiply the augmented probability measure by
$\prod_u(1+Z_u)$, which is nonnegative. The uniform grid offset makes
the marginal on positions translation invariant.

## 2. Why all pairs and the restricted tests agree

Expand this product over sets $J$ of sites. Conditional on positions and
offset, the term for $J$ is a sum over disjoint unordered triples $I_u$
of labels, one triple per site in $J$. With $I=\bigcup I_u$ the summand is

$$
 \epsilon^{|I|}
 \prod_{u\in J}\prod_{i\in I_u}g_N(x_i-u)
 \prod_{i\notin I}\left(1-\epsilon\sum_{u\in J}w_N(x_i-u)\right).
 \tag{1}
$$

This last factor ensures that no fourth label selects any site of $J$.
In particular it is independent of the positions of the selected labels.
Each selected coordinate appears just once in a high-frequency factor,
besides the original joint density. Integrating even one unobserved
selected coordinate gives zero by Fourier support. This proves normalization
also at fixed offset. All one- and two-point densities are unchanged,
since a nonempty term needs at least three observed labels.

For a Schwartz factorial test on $k$ coordinates, periodize separately in
each coordinate and average common translations first, using stationarity.
The surviving modes have frequency sum zero. For the restricted tests,
their absolute frequencies sum to less than two. In each selected coordinate
the product of the test with the original density has frequencies of
absolute value below three. This still misses the support of the corresponding
$g_N$. Thus every nonempty term vanishes in these expectations at each $N$.

## 3. The third density changes

For $k=3$, only one site can occur in a nonempty term, using exactly the
three observed labels. Averaging over $U$ and summing sites gives the
following exact identity for distinct positions:

$$
 \widetilde\rho_{3,N}(x)=\rho_{3,N}(x)\left[
 1+\epsilon^3\int_0^N \prod_{i=1}^3g_N(x_i-u)\,L_N(x,u)\,du\right].
$$

Here $L_N$ is the conditional expectation under the original density of
$\prod_{y\ \mathrm{remaining}}(1-\epsilon w_N(y-u))$ given these three
positions. The union bound and $\rho_{4,N}/\rho_{3,N}\le1$ imply
$1-\epsilon\int w\le L_N\le1$. Replacing $L_N$ by one in the integral
costs at most $\epsilon\|w\|_1^2\sup_N\|w_N\|_\infty^2$.
The integral with $L_N=1$ tends locally uniformly to
$\int_{\mathbb R}\prod_i g(x_i-u)\,du$ by Schwartz decay, taking the
period centered at zero. This is positive at $x_1=x_2=x_3=0$. Thus for
some open interval $B$ about zero, fixed sufficiently small $\epsilon>0$
and all large $N$, the tilted third density on $B^3$ is at least
$(1+c)\rho_{3,N}$ for some $c>0$. Both densities vanish on coincidences.

## 4. Passing to the line

For fixed observed labels only subsets $I$ among them survive. For each
such subset in (1), summing absolute values over assignments to sites is
bounded by $(\epsilon\int w)^{|I|}$ by dropping the triple restriction
and using $|g_N|\le w_N$. Every admissible assignment determines its
triples uniquely. The last product in (1) is between zero and one.
Consequently the full factorial densities satisfy

$$
 0\le\widetilde\rho_{k,N}\le(1+\epsilon\int w)^k\rho_{k,N}\le2^k .
$$

Represent the circles on centered periods. Uniform first moments give
tightness for local vague convergence, and the displayed factorial bounds
give uniform exponential moments of every bounded window by the factorial
series. Take a subsequential local limit. It is stationary since the
circle translations agree on every fixed compact region for large $N$.
Compact test expectations pass to the limit by uniform integrability
and the finite inclusion-exclusion formula for distinct labels. The
second factorial measure has the sine density and hence gives no mass
to coincidences, proving simplicity. The uniform density bounds permit
Schwartz tails to be removed, also in the periodized tests since the
extra translates integrate only over the complement of the centered
box. Thus the restricted identities and the strict third-density
inequality on $B^3$ both pass to the limit in the sense of measures.

Take $0\ne f\in C_c^\infty(B)$ nonnegative and set $V=\Xi(f)$,
$Y=\Xi_{\sin}(f)$. Then $\mathbb EV^2=\mathbb EY^2$ and
$\Delta=\mathbb EV^3-\mathbb EY^3>0$. Repeated-label terms agree by
the first two identities. The sine determinant is strictly positive
at distinct triples by linear independence of the corresponding
exponentials on the unit frequency interval. For $z\ge0$,

$$
 z^2-z^3\le z^2e^{-z}\le z^2-z^3+z^4 .
$$

The upper bound follows from $e^z\ge1+z$ and
$(1-z+z^2)(1+z)=1+z^3$. Hence the difference of curvature tests
is at most $-t^3\Delta+t^4\mathbb EV^4<0$ whenever
$0<t<\Delta/\mathbb EV^4$. The scalar and integrated comparisons are
formalized by `cubic_remainder` and `curvature_gap` in
[MicroscopicPrimePairs.lean](MicroscopicPrimePairs.lean).
The ensemble construction is a paper argument.

## 5. Fixed-frequency FMZ data can be included

The statistical distinction persists even with the first-order
prime-power bias and its bounded detuning profile. Here the model is a
triangular array and the assertion is in mean square. It does not reproduce
a uniform explicit formula for all frequencies.

On each height interval $[T,2T]$, take $D=\log T$, $M=\lfloor\sqrt D\rfloor$,
and change coordinates from the stationary process by
$x=\int_T^y\lambda(t)\,dt$ with

$$
 \lambda(y)=\frac{\log(y/(2\pi))}{2\pi}
 -\frac1\pi\sum_{2\le n\le M}\frac{\Lambda(n)}{\sqrt n}\cos(y\log n).
$$

The perturbation is $O(\sqrt M\log M)=o(D)$.
Consequently $\lambda(y)/(D/(2\pi))\to1$ uniformly and the map is
strictly increasing for large $T$. At a uniform center the local law
in the ordinary unfolding is unchanged in the limit. Indeed stationarity
removes the image of the center and the coordinate distortion on any
fixed compact set tends uniformly to zero. The boundary strips have
vanishing probability and the bounded first moments control errors in
continuous tests.

For fixed integer $n\ge2$, fixed $C$ and $|v|\le C$, put
$x_T=n\exp(v/T)$. For the resulting random ordinates $\widetilde\gamma$,

$$
 \frac1T\sum_{T<\widetilde\gamma\le2T} x_T^{i\widetilde\gamma}
 =-\frac{\Lambda(n)}{2\pi\sqrt n}\int_1^2 e^{ivu}du+o_{L^2}(1).
$$

For the expectation integrate $e^{iy\log x_T}$ against $\lambda(y)dy/T$.
The displayed term comes from exactly one harmonic. The smooth main
term is $O_n(D/T)$ by parts, and all other terms are
$O_{n,C}(\sqrt M\log M/T)$ by a fixed frequency separation. For a fixed
noninteger base greater than one the same argument gives zero main term.
The error bounds hold for each deterministic choice of $v$ in the window.
The variance is at most $T^{-2}\int_T^{2T}\lambda(y)\,dy=O(D/T)$.
In the stationary coordinate the variance for a complex statistic $h$ is
$\int|h|^2-\iint h(x)\overline{h(y)}S(x-y)^2\,dx\,dy$, and the subtracted
form is nonnegative by the triangular Fourier transform. The same argument
with $x_T=\exp(v/T)$ and normalization by $\int_T^{2T}\lambda$ gives
the unweighted height profile $\int_1^2 e^{ivu}\,du$ in mean square.

This checks exactly which part of the
[Ford–Meng–Zaharescu prime-power resonance](https://arxiv.org/pdf/1511.06814)
can coexist with the curvature deficit. Moving high frequencies, uniform
errors after summing many terms and the complete arithmetic explicit
formula are additional information. No claim about consistency with
those conditions is made.
