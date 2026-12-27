# Weil convolution, Pareto words, and arithmetic tensor rank

## Status

These are exact reductions of simplicity and a finite verification through positive
height 15. The strict global estimate remains open. No simplicity premise is used
in the reconstruction of twins.

The separate note [From the zeta Gram to consecutive prime gaps](ZETA_GRAM_PRIME_GAPS.md)
derives the prime-gap formula directly from two Dirichlet rows. The operator
model here uses its finite zero-ordinate criteria. The implication goes from
the Gram criteria to the operator tests in [WeilArithmeticRank.lean](Analysis/WeilArithmeticRank.lean).

## Normalization of convolution

Use the Fourier transform with phase $e^{itx}$. In the Weil sampling model
the norm squared is $\sum_\gamma m_\gamma |\widehat f(\gamma)|^2$.
The sampling theorem is background, see M. Suzuki,
[Spectral convergence associated with Weil's quadratic form](https://arxiv.org/abs/2610.32704),
§2.3. The Lean construction starts in normalized coordinates on complex
$\ell^2(\Gamma)$ and uses $\ell^2(\Gamma\times\Gamma)$ for its tensor square.
No identification of a distributional completion is assumed inside Lean.

For $x_\gamma=\sqrt{m_\gamma}\widehat f(\gamma)$ and similarly for $y$,
the normalized sample of a convolution is
$x_\gamma y_\gamma/\sqrt{m_\gamma}$. Hence
$C u(\gamma)=u(\gamma,\gamma)/\sqrt{m_\gamma}$.
The operator is contractive, its adjoint is diagonal insertion with the same
weight, and $B=CC^*$ multiplies by $1/m_\gamma$.
A single multiple zero makes the norm of $I-B$ at least $1/2$.
With only simple zeros the defect vanishes identically. This uses the
ordinary operator norm on the entire space, including both signs of height.

## The occurrence operator

On $\ell^2(\{(\gamma,k):0\le k<m_\gamma\})$, the operator has graph
$y_{\gamma,k}=\gamma x_{\gamma,k}$, with both vectors square summable.
It is single valued. Testing the adjoint relation against one basis vector
at a time forces precisely this same graph, including its domain.
Under RH the ordinate map is injective on distinct nontrivial zeta zeros.
The eigenspace at each ordinate is therefore the entire fiber and has complex
dimension $m_\gamma$. This is a spectral model using the zeros. An independent
derivation of the ordinates from the prime side alone would require further work.

## An integral model of the Pareto relations

At positive cutoff $T$ let $I$ index occurrences and let $J$ index distinct
roots. Write $d=|J|$. Let $S$ sum the coordinates of each fiber of $I\to J$.
The repository's Pareto word theorem under RH identifies the kernel of $S$
over the integers with the relations annihilating all phase words
$2^a3^b$ with $a+b<d$. This is a finite set of complex linear equations.
One first takes the integral relations. Reducing arbitrary complex phases
modulo a prime would be unjustified.

The transpose of $S$ inserts block constants. In particular

$$
SS^\mathsf{t}=M_T=\operatorname{diag}(m_\gamma)=B_T^{-1}.
$$

On the occurrence tensor square, the kernel of the unscaled commutator
has dimension $\sum m_\gamma^2$. The excess over $N(T)$ is exactly
$\operatorname{Tr}(M_T^2-M_T)$. The nullity of the Pareto
Gram matrix is $\sum(m_\gamma-1)$.

## What the two-site arithmetic estimate can see

For two placement points separated by $a>0$ the geometric functional
is $a\log\operatorname{rank}$ on a nonzero flattening. See T. Eto,
[The Integers We Thought We Knew](https://arxiv.org/abs/2612.39031),
Theorem 3.13 and Proposition 5.5, for the two-site law and simultaneous minor argument
in the comparison of Alpöge's and OpenAI's arithmetic tensor geometry.
The computations here use just ordinary matrix rank.

Over the rationals $M_T$ always has rank $d$. Over $\mathbb F_p$ its rank
$r_p$ counts exactly the roots with $p\nmid m_\gamma$. Thus

$$
\prod_p p^{d-r_p}=\prod_\gamma \operatorname{rad}(m_\gamma)
\quad\text{divides}\quad \det M_T=\prod_\gamma m_\gamma.
$$

The displayed divisibility is elementary on paper, prime by prime.
The inequality $\sum_p(d-r_p)\log p\le\log\det M_T$ can be sharp even
when there is a multiple zero. For the abstract matrix
$\operatorname{diag}(2,1,\ldots,1)$ both sides equal $\log 2$.
This is a test of the inference from divisibility. It makes no claim
about the actual zeta zeros. The matrix uses an integral normalization
supplied by the occurrence lattice. Merely rescaling a rational diagonal
preserves its rational rank and may change its local ranks.

## Amplification and the remaining estimate

The $d$-fold tensor power has rank $d^d$ in characteristic zero and $r_p^d$
in characteristic $p$. For $r<d$, the leading two binomial terms give
$(r+1)^d\ge r^d+d r^{d-1}\ge 2r^d$. Conversely $r=d$ passes the strict test
$2r^d>d^d$, including the empty case with zeroth powers equal to one.

A multiple root fixes a prime divisor of its order. This **same** prime
forces failure at every higher cutoff. Under RH, simplicity is therefore
equivalent to the following statement, with no uniformity in the prime required.

$$
\forall p\ \text{prime}\quad\forall L\quad\exists T\ge L:\qquad
2\operatorname{rank}_{\mathbb F_p} M_T^{\otimes d}>
\operatorname{rank}_{\mathbb Q} M_T^{\otimes d}.
$$

This does not follow just by applying the two-site inequality to the powers.
For example, for $M=\operatorname{diag}(2,1,\ldots,1)$ with $d$ entries,
$M^{\otimes k}$ has $d^k-(d-1)^k$ even diagonal entries and its determinant
has 2-adic valuation $k d^{k-1}$. The lost rank never exceeds that valuation,
as is also seen by counting words with a marked occurrence of the first
letter. The allowed determinant cost grows too.

The alternative prime-side test in `gap_iff_pareto_mellin` requires a single
resolution $n\ge32$ for each radius $R$. On $|k/n^2|\le R+1$ it requires
the sum of the two neighboring absolute truncated Mellin readings at
$k/n^2$ and $(k+1)/n^2$ to exceed $n^{-3}$. The sums have length $n^8$
and use the parity generator from ParetoFiniteSimplicity. The existence of
a passing resolution at every radius remains unproved here, even with GRH.
The modular and grid conditions are equivalent targets, not independent
estimates for one another.

## An unconditional lower bound from Alpöge and Furman

Each root whose order is divisible by $p$ costs at least $p-1$ extra
occurrences. Thus $(p-1)(d-r_p)\le N(T)-d$. The formalized cumulative
distinct count from [Alpöge and Furman](https://arxiv.org/abs/2608.13637),
Theorem D, gives $5N(T)<6d$ at all sufficiently large heights.
Consequently $r_p/d>1-1/(5(p-1))\ge4/5$ simultaneously for all primes.
Cubing preserves a strict majority since $(4/5)^3=64/125>1/2$.
This conclusion is unconditional. The unresolved issue is moving from
the third tensor power to the dimension-dependent power in the criterion.

## FMZ trace

The diagonal matrices in FMZLagTensor use the masked, normalized real phase
at every zero occurrence. Tensor trace factors exactly. The imported
square-height theorem gives an absolute error tending to zero for the prefix
and for the balanced coefficient under its stated width and integrability
conditions. The prime shift factors through the set of twin starts and has
an identity minor there over every field. The rank equals the count in
every characteristic. Thus this final shift matrix has no modular rank loss.
The result supplies no lower bound for the number of new twin pairs.

## A two-dimensional sine process from two prime circles

This section is a paper deduction. Use Haar probability on each circle,
identified with $\mathbb R/\mathbb Z$, and $e(x)=\exp(2\pi i x)$.
Fix two distinct primes $p,q$. In the coherent integer basis keep only
the occupations $p^kq^\ell$ and allow the two circle phases to vary
independently. Write $a_p=2\rho\log p$ and $r_p=e^{-a_p}$.

The unnormalized one-prime Gram on a circle has Fourier coefficients
$r_p^k$ for $k\ge0$ and zero for $k<0$. Its kernel is
$(1-r_p e(x-y))^{-1}$. The Poisson density is obtained by multiplying
the absolute square by $1-r_p^2$. The scalar imaginary coordinate in the
original zeta Gram ties both phases to one parameter. Freeing the phases
is an explicit enlargement to the two-circle parameter space.

### Transform each factor first

Give the one-prime Gram the scalar weight $\exp(R)$. Applying
$L\mapsto L(I+L)^{-1}$ gives the inclusion eigenvalues

$$
b_{p,R}(k)=(1+\exp(a_p k-R))^{-1},\qquad k\ge0.
$$

They belong to $[0,1]$ and are summable. Tensor the two inclusion
operators, so the Fourier coefficients multiply. This defines a DPP on
the torus. It is not a Cartesian product of two independently sampled point sets.

Set $M_p=R/a_p$, $M_q=R/a_q$. Scale the two coordinates by $M_p,M_q$
and divide the kernel by $M_pM_q$ to account for the area measure.
For one factor,

$$
\frac1{M_p}\sum_{k\ge0} b_{p,R}(k)e(ku/M_p)
\longrightarrow \int_0^1 e(su)\,ds
=e^{\pi i u}\frac{\sin(\pi u)}{\pi u}.
$$

Indeed the absolute difference between the multiplier and the indicator
of $k<M_p$ is bounded by $\exp(-a_p|k-M_p|)$. Its sum is bounded uniformly
in $R$, and the remaining Riemann sum converges locally uniformly.
The product phase cancels from every determinant. In coordinates with
unit limiting intensity, the planar kernel is

$$
K(u,v)=\operatorname{sinc}_\pi(u)\operatorname{sinc}_\pi(v).
$$

It is the Fourier projection onto the unit square centered at the origin.
Here $\operatorname{sinc}_\pi(0)=1$. On each bounded observation window
the rescaled diagonal is uniformly bounded for all large $R$. Positivity
and Hadamard's inequality bound the $n$-point determinants by $C^n$.
The Fredholm series for compactly supported Laplace functionals therefore
converge by domination. The kernel limit yields local point-process convergence.

### Tensor the Gram factors first

Applying the same transform once to the weighted tensor Gram gives
$(1+\exp(a_pk+a_q\ell-R))^{-1}$. At the same scale the limiting multiplier
is the indicator of $s,t\ge0$ and $s+t\le1$. The kernel is

$$
\int_0^1\int_0^{1-s} e(su+tv)\,dt\,ds,
$$

with intensity $1/2$ in these coordinates. For the Riemann sum, the error
at a lattice point is at most $\exp(-|a_pk+a_q\ell-R|)$. Summing first
over $\ell$ costs a bounded amount per $k\le M_p$ and a geometric tail
for $k>M_p$. After the area rescaling the total error tends to zero.
The two orders of operations differ even though the underlying prime
circles are the same.

### Complex scaling of the original one-variable kernel

A separate planar limit comes from the complex half-plane itself.
Use $s_z=1/2+\epsilon\overline z$ with $\Re z>0$. By the unit residue,

$$
\epsilon^2\zeta(1+\epsilon(z+\overline w))^2/\pi
\longrightarrow 1/(\pi(z+\overline w)^2).
$$

The square on the left is the Gram of equal tensor factors after rescaling.
The limit is the Bergman kernel for area measure on the right half-plane,
as follows by transporting the disk kernel through the Cayley map.
This calculation is a kernel limit, with no assertion that the prelimit
is an inclusion operator for area measure. None of these DPP constructions
establishes a distribution law for the actual zeta zeros.
