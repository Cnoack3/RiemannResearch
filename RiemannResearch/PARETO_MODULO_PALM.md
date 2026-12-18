# From modulo atoms to Palm kernels and zero-count characters

## What the projection proves

Give site $n\ge1$ mass $1/[n(n+1)]$. At period $D=N+1$ the legal
columns are $g_d(n)=(n\bmod d)/d$ for $1<d\mid D$. The full residue
partition has $N$ columns. In the chart $t=c+2\pi x/\log D$, write
$A$ for the legal projection kernel and $B$ for the full class kernel
with evaluation at the origin deleted. At a critical zero $c$,

$$
B(x,y)-A(x,y)=\langle r_x,r_y\rangle,\qquad
r_x=(P_{\rm Palm}-P_{\rm legal})v_x.
$$

In particular the squared entry error is bounded by the product of
the two diagonal deficits. [ParetoLegalFullKernel](RH/ParetoLegalFullKernel.lean)
proves that on the running LCM tower the full phased limit is equivalent
to the existing one-point diagonal hypothesis. All finite determinants
then converge without phases. For $S(x)=\sin(\pi x)/(\pi x)$ extended by $S(0)=1$, the
limiting kernel after removal of phase is $S(x-y)-S(x)S(y)$.
The lower approximation in [the paper argument](RUNNING_LCM_PALM_LIMIT.md)
remains an input. For multiplicity $m$, [ParetoModePolarization](RH/ParetoModePolarization.lean)
uses the four energies of $v_x+u v_y$ for $u=1,-1,i,-i$ and the
candidate obtained by deleting the first $m$ centered polynomial modes.
This higher-order condition is stronger than convergence of the individual diagonals.

For a tuple $Z$ put $G=K(Z,Z)$. [ParetoMultiPalm](RH/ParetoMultiPalm.lean)
gives the exact kernel $K^Z=K-K(\cdot,Z)G^{-1}K(Z,\cdot)$ for projection
off the observations when $\det G\ne0$. Every square minor with row
list $X$ and column list $Y$ is the corresponding bordered determinant
divided by $\det G$. This includes different row and column lists.
[Proof of nonsingularity](RH/ParetoSineDistinct.lean) uses the integral
of a squared exponential sum over a unit band. A null vector would give
an identically zero sum on an open interval. Applying $\partial_t-w_i$
removes one frequency while preserving each other nonzero coefficient
up to a nonzero factor. Induction gives a contradiction.

Thus at fixed center and pairwise distinct fixed anchors, the auxiliary
residue Palm limit holds at every finite order. The actual legal space
is contained in the simultaneous orthogonal complement if those sites
are critical zeros. The exact remaining error is again a Gram matrix.
For moving centers the theorem uses a relabelling $f_j$ taking each
limiting anchor to the observed coordinate. It requires convergence of
the relabelled unrestricted Gram and saturation of the legal diagonal.

## Why a direct comparison at zeta scale loses mass

The rest of this note is a paper argument. Write $\ell_T=\log T/(2\pi)$
and choose one period $D=D(T)$ for the whole block. Let $k_D$ be the
ordinary physical legal intensity relative to $dt/(2\pi)$. Its integral
is the rank $r_D=\tau(D)-1$ by Plancherel. Let $H_T=N(2T)-N(T)$.
For fixed $R>0$, averaging over the actual ordinates with multiplicity gives

$$
\begin{aligned}
&\frac1{H_T}\sum_{T<\gamma\le2T}\int_{-R}^R
 \frac{k_D(\gamma+x/\ell_T)}{2\pi\ell_T}\,dx\\
&=\frac1{H_T}\int_{\mathbb R} k_D(t)
 \#\{T<\gamma\le2T: |t-\gamma|\le R/\ell_T\}\frac{dt}{2\pi}\\
&\ll_R \frac{r_D\log T}{H_T}\ll_R\frac{r_D}{T}.
\end{aligned}
$$

The local count bound follows by differencing the Riemann–von Mangoldt
formula over a bounded interval. For every fixed $A$, $D\le T^A$ implies
$r_D\le T^{o(1)}$. Indeed, for each $\epsilon>0$, $e+1\le p^{\epsilon e}$
for all $p\ge2^{1/\epsilon}$ and $e\ge0$, with a finite uniform factor
for each remaining prime. The averaged trace therefore vanishes.
The reduced sine trace is strictly positive. This rules out matching the
two observables directly on *every polynomial period schedule*, even
under RH and simplicity. It gives no disproof of GUE for zeros.

## A bounded criterion for actual GUE

Take the phase-corrected modulo-2 reading

$$
Y(t)=e^{i\vartheta(t)}
\frac{s\,\widehat g_2(t)}{1/2-2^{-s}},\qquad s=1/2+it.
$$

The denominator never vanishes. [ParetoGramParity](RH/ParetoGramParity.lean)
proves $Y(t)=Z(t)$ (Hardy's real function), and at good endpoints
$1\le a<b$ the normalized real part of $Y(a)\overline{Y(b)}$ is
$\sigma(a,b)=(-1)^{N(a,b)}$. This identity is unconditional. Under RH
and simplicity these are counts of distinct critical ordinates.
The phase correction is essential. The magnitudes cancel in the sign.
The identity by itself supplies no cancellation in a height average.

Let $U$ be uniform on $[T,2T]$. For a finite union $E$ of disjoint
half-open bounded intervals with rational endpoints, the remaining estimate is

$$
\mathbb E_U\prod_{(a,b]\subset E}^{\rm components}
 \sigma(U+a/\ell_T,U+b/\ell_T)
 \longrightarrow \det(I-2S_E),
$$

where $S_E$ is the compression of the sine kernel to $E$. The exceptional
endpoints form a null set. The determinant here is the sine count
character, by the factorial expansion (see [SineParityFredholm](Analysis/SineParityFredholm.lean)).
Here the product runs over the disjoint components of $E$.
The usual one-point average follows from Riemann–von Mangoldt by integrating
the sliding count, with only two strips of width $O(1/\log T)$ at the edges.

Here is the sufficiency argument. Refine a bounded rational window of
length $q$ into $m$ equal cells, respecting the boundaries of any desired
rational subintervals. Write $N_i$ for their counts and $z_i\in[0,1]$.
For each configuration,

$$
0\le\prod_i\left(\frac{1+z_i}{2}+\frac{1-z_i}{2}\sigma_i\right)
 -\prod_i z_i^{N_i}
\le\sum_i \lfloor N_i/2\rfloor
=\sum_i\left(N_i/2-(1-\sigma_i)/4\right).
$$

The Lean file proves the finite inequalities, the singleton identity and
the product expansion with nonnegative weights of sum one. Let $\delta$
bound all discrepancies of the joint parity expectations on this grid
and let $\varepsilon$ be the absolute total first-moment discrepancy.
The difference of the parity polynomials in expectation is at most
$\delta$. The two expected upper bounds on the right differ by at most
$\varepsilon/2+m\delta/4$. For the sine process, the expected number
of lost pairs is at most the expected number of unordered same-cell pairs.
Using $1-S(t)^2\le\pi^2t^2/3$ (average $1-\cos$ over two independent
uniform band points) gives at most $\pi^2 q^4/(36m^3)$. Hence the absolute
joint generating function discrepancy is bounded by

$$
(1+m/4)\delta+\varepsilon/2+\pi^2 q^4/(18m^3).
$$

First send $T$ to infinity at fixed grid, then refine. This proves
convergence of all rational-interval count vectors and hence local
convergence in law, by tightness from the first moment and uniqueness
of count generating functions. Conversely local convergence implies
the bounded parity estimates since fixed boundaries have zero limiting
mass almost surely. For the correlation formulation, the microscopic
moment bounds of [Arias de Reyna and Rodgers, §5.3](https://arxiv.org/pdf/2311.13441)
give uniform integrability at every fixed order (bound the dyadic mean
by twice the mean up to $2T$ on a slightly enlarged window). Thus the
bounded criterion also yields the local correlation limits. This last
asymptotic argument is not a Lean theorem in this change.

**Open.** Prove the joint parity averages. RH and simplicity specify
where the zeros lie and their multiplicities. No estimate above establishes
their required distribution. A common zeta factor lets us read the signs
but cannot on its own evaluate their correlations.
