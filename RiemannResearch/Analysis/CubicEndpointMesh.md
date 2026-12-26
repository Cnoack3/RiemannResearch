# From normalized endpoint values to compact Airy sheets

This is the KA-01 endpoint interpolation argument. The two Lean modules are
[CompactEndpointMesh](CompactEndpointMesh.lean) and
[CubicEndpointMesh](CubicEndpointMesh.lean). The names below are in
`RiemannResearch.Analysis.PrimePhasePassage.EndpointMesh`.
The starting point is the [finite convex estimate](https://github.com/Cnoack3/RiemannResearch/commit/cb05523253d50610708e3191d273154f4eac04fe)
and the user-provided mesh argument.

## The comparison

Let $X$ be the compact set of displayed endpoints and let $e:X\to K$ be
a continuous map into a fixed compact metric space on which the comparison
fields are defined. Usually $e$ is inclusion. Use the maximum metric on
pairs of endpoint coordinates. Let $J$ be a finite set of marks. Use the
maximum of the component uniform distances on $C(K,\mathbb R)^J$ and
$C(X,\mathbb R)^J$. A singleton gives the scalar result.

At level $n$, let $u_{ji}\in K$ be the **actual normalized coordinate**
of vertex $i$ for mark $j$. Write $w_{ji}=w_{nji}(x)$ for the weights.
Zero padding on a finite grid permits changing supports, repeated vertices,
different stencils for each mark and a different grid size at each level.
The assumptions are

$$
w_{ji}\ge 0,\qquad \sum_i w_{ji}=1,\qquad
w_{ji}>0\ \Longrightarrow\ d(u_{ji},e(x))\le h_n .
$$

For pointwise bounds, arbitrary local finite weights suffice. For continuous
fields the Lean structure `Mesh` uses continuous zero-padded weights. Thus
ordinary piecewise linear and bilinear nodal bases work across cell seams.
The proof only needs continuity of the interpolant to take its law in $C(X)$.
Convex weights alone do not imply that continuity.

For native normalized data $F_{ji}$, continuous fields $B,A$, and
$I_n F_j(x)=\sum_i w_{ji} F_{ji}$, the exact signed identity is

$$
I_n F_j(x)-A_j(e(x)) =
\sum_i w_{ji}\left[
  F_{ji}-B_j(u_{ji}) + B_j(u_{ji})-A_j(u_{ji})
  + A_j(u_{ji})-A_j(e(x))\right].
$$

Put $G_n=\max_{j,i}|F_{ji}-B_j(u_{ji})|$,
$D_n=\max_j\|B_j-A_j\|_K$, and
$\omega_K(A,h)=\sup_{j,u,v:\,d(u,v)\le h}|A_j(u)-A_j(v)|$, with zero
included in the supremum. Consequently

$$
\boxed{\quad \max_j\|I_n F_j-A_j\circ e\|_X
\le G_n+D_n+\omega_K(A,h_n).\quad}
$$

`Mesh.error_eq` and `Mesh.to_sheet` prove these statements. The sampling
and interpolation operators are contractions in the maximum metrics. There
is **no factor** for the number of cells, marks or endpoints. The modulus
is 2-Lipschitz in $A$ by two applications of the triangle inequality.
It is Borel measurable and tends to zero for every continuous $A$ as
$h\downarrow 0$ by compactness and finiteness of $J$.

## Boundaries and native normalization

For the displayed box $K_m=[-m,m]^2$, take $K=K_{m+1}$ if cells can cross
its boundary. For partitions of $K_{r_n}$ with $r_n\to\infty$ and mesh
$h_n\to0$, eventually $r_n\ge m+1$ and $h_n\le1$. Every active vertex for
$K_m$ lies in $K_{m+1}$. Discard vertices inactive on the entire display
box. Clamping outside $K_{r_n}$ cannot affect this argument. On a general
compact set one can use a fixed compact neighborhood in the admissible
region, or a stencil lying entirely in the set. An exterior vertex needs
comparison data there. A bound proved only on the display set cannot be
evaluated at an exterior vertex. Finite exceptional starting indices can be
removed by starting on the tail.

The [Dauvergne–Ortmann–Virág convention, Definition 1.2 and Theorem 1.3](https://arxiv.org/pdf/1812.00309#page=3)
for $n>0$ is

$$
t_n(x,y)=(2xn^{-1/3},1+2yn^{-1/3}),\quad
a_n=n^{1/6},\quad c_n(x,y)=2\sqrt n+2(y-x)n^{1/6},\qquad
F_n(z)=a_n\big[L_n(t_n(z))-c_n(z)\big].
$$

Both centering terms are **inside** the outer factor. This gives the
parabolic sheet convention. Adding $(y-x)^2$ changes the convention.
The declarations `brownian_native` and `actual_native` check the two
literal field definitions. For physical times $(s,t)$ use
$u=(n^{1/3}s/2,n^{1/3}(t-1)/2)$. The inverse chart multiplies all distances
by $n^{1/3}/2$. Thus physical errors at most $n^{-3}$ in both endpoints
give $h_n\le\frac12 n^{-8/3}$. The chart and the locality bound are separate
from the choice of a grid. On bounded boxes the native physical endpoints
eventually lie in $[-1,2]$ in increasing order. For example $n^{1/3}\ge4(m+1)$
suffices on $K_{m+1}$.

If interpolating raw values and then centering at $z=e(x)$, add exactly

$$
a_n\left(\sum_i w_i c_n(u_i)-c_n(z)\right)
=2n^{1/3}\left(\sum_i w_i(u_{i,2}-u_{i,1})-(z_2-z_1)\right)
$$

to the interpolant of the natively centered values. This vanishes when the
stencil reproduces the endpoint difference, in particular for bilinear
interpolation on the native rectangle. Without reproduction its magnitude
is at most $4n^{1/3}h_n$, hence at most $2n^{-7/3}$ for the cubic rounding
above. For general meshes $h_n\to0$ alone does not control this extra term.
For different raw vertex centers $\tilde c_{ji}$, the signed correction
to the desired normalization is $a_n\sum_i w_{ji}(c_n(u_{ji})-\tilde c_{ji})$.
If a discrete native value also optimizes over fewer internal cuts than the
comparison passage, the resulting discrepancy belongs in $G_n$.

## Probability and laws

**On one probability space.** Use Borel random fields and measurable native
vectors (almost-everywhere measurability suffices). Let the meshes be
deterministic with $h_n\to0$. If $G_n\to0$ in probability and
$B_n\to A$ in probability in the joint uniform metric, then $I_nF\to A\circ e$
in probability and hence weakly. The same deterministic inequality gives the
almost-sure statement if the two errors vanish almost surely. For $s,t,u>0$,

$$
\Pr\{ \|I_n F-A\circ e\|>s+t+u\}
\le \Pr(G_n>s)+\Pr(D_n>t)+\Pr(\omega_K(A,h_n)>u).
$$

If $\epsilon_n=\mathbb E a^{D_n^{3/2}}-1$ is finite with $a>1$, Markov's
inequality applied to the excess over one bounds the middle term by
$\epsilon_n/(a^{t^{3/2}}-1)$. The last term goes to zero by almost-sure
uniform continuity. In particular an already coupled grid error
$G_n=o_P(1)$ needs no moment bound. Also
$\omega_K(B_n,\rho)\le 2D_n+\omega_K(A,\rho)$ pathwise, which supplies a
tightness bound if desired. This probability estimate still holds for a different
joint plan at each $n$ when the sheet marginal is fixed. Those plans alone
do not specify a single random limit on the original probability space.

**With only weak convergence of the comparison fields.** For each $n$ let
the native vector and $B_n$ be measurable on the same probability space
$(\Omega_n,P_n)$. Suppose $\mathcal L(B_n)\Rightarrow S$ on $C(K)^J$
and $P_n(G_n\ge t)\to0$ for each $t>0$. Then
$\mathcal L(I_nF)\Rightarrow (A\mapsto A\circ e)_\# S$. The theorem
`weak_of_grid` permits these varying spaces. No independence, moment
condition, quantitative modulus estimate or simultaneous coupling of every
row count is required.

To see the varying-map step, let $R_n b=I_n(b|_{\mathrm{vertices}})$ and
test with a real $L$-Lipschitz function $f$ of oscillation at most $D$.
For any fixed $\delta>0$, eventually $h_n\le\delta$ and

$$
|f(R_n b)-f(b\circ e)|\le\min\{D,L\omega_K(b,\delta)\}.
$$

The right side is bounded and continuous. First pass to the weak limit at
fixed $\delta$, then use dominated convergence as $\delta\downarrow0$.
This proves `weak_of_weak`, which also allows a continuous map selecting
marked fields from a larger state. Finally, the native replacement changes
the test expectation by at most $Lt+D P_n(G_n\ge t)$. Take the limit in
$n$ and then $t\downarrow0$. Two correct marginal laws alone are insufficient
for this step. The joint law of a symmetric sign repeated twice is different
from its law paired with the opposite sign.

**Additional consequences of the bound.** For moving evaluations
$z_{ni}\to z_i$ in $X$, the same bound acquires at most
$\omega_K(A,\max_i d(e(z_{ni}),e(z_i)))$. On an exhaustion by boxes, assume
the random fields are continuous on the whole plane with compatible
restrictions. The compact-open distance is bounded by
$2^{-m}+\min(1,\|f-g\|_{K_m})$ for the usual weights $2^{-j}$, $j\ge1$.
This gives compact-open convergence in probability on a common space.
For laws, tightness on every box gives tightness in the countable product
of restrictions by summable error allocation. Compatibility defines a closed
subset. Every subsequential limit is determined by the laws on nested boxes.
The Lean declarations concern fixed compacta. These exhaustion and moving
evaluation arguments are consequences on paper.

## What the cubic theorem supplies

For the original shared array use the uniform measure on analytic zero
occurrences $0<\gamma\le T$. Set $n=\lfloor(\log\log T)^{1/5}\rfloor$,
$m=n^3$ and use $3nm=3n^4$ distinct primes, the same occurrence and the
same angle vector for both marks. The two marks in
`two_marked_cubic_weak` are the Pareto and Ingham views of
[the original array](SharedPrimeArrayBounds.lean).
Their limit is $(S\circ e,S\circ e)$ for a single random field $S$.

1. The actual-to-Haar leg already has a
   [coupling](PrimePassageCubicCoupling.lean) with total squared circular
   displacement $Z$ in radians and $\mathbb E Z\le C(3n^4)e^{-4n/3}$.
   The [passage energy comparison](CubicMeshTransport.lean) gives
   $d_{\rm AH}^2\le6n^{1/3}Z$ for the scaled orbit field. On RH, the two
   horizontal amplitudes are exactly one at every sampled occurrence.
   The theorem `two_grid_RH` transfers this single bound simultaneously
   to both sampled grids. Interpolation is contractive, so even with
   different stencils the joint error between interpolated actual and
   interpolated Haar fields satisfies

   $$
   \mathbb E d^2 \le 18 C n^{13/3}e^{-4n/3},\qquad
   \Pr(d>t)\le 18 C n^{13/3}e^{-4n/3}/t^2.
   $$

   This is a bound for this one leg. Its exponential rate does not pass
   automatically to the Airy limit. GRH supplies no further step here.
2. For the joint weak limit the proof actually uses the existing
   [strong-row transfer](ActualPrimeFieldAiryTransfer.lean), which also
   handles the two horizontal marks without RH, via the discrepancy
   theorem for the shared array. It uses the cumulative empirical
   comparison in that module. It does not require an extra arithmetic
   hypothesis to realize the angular rate above. The
   [physical Wiener law](PhysicalWienerPassageRows.lean) provides the
   Brownian rows, and the [product construction](CubicStrongRowProduct.lean)
   converts the scalar KMT input to the required coupling. Apply
   `weak_of_weak` to the joint triple law and select the two coordinates
   together. Decreasing row order and both native centers are fixed.
3. The KMT step compares row **paths**. For the polygonal Haar model,
   maximizing over unrestricted internal cuts still requires control between
   row mesh times, even if the two endpoints are mesh points. The existing
   [Brownian bridge argument](PhysicalBrownianMeshError.lean) addresses that
   issue. With a row prefix and bridge mean each of order
   $\log(2+m)/\sqrt m$ in physical units, two row endpoints yield the
   bound $O(n^{1+1/6}\log(2+m)/\sqrt m)=O(n^{-1/3}\log n)$ for the
   scaled comparison by summing over rows. The new endpoint interpolation estimate only uses the sheet
   modulus after the normalized grid comparison has been obtained.

### Conditional research reduction

| Input | Status for the stated model |
| --- | --- |
| Original cumulative shared array, angular law, passage energy, RH identity of marks, native Wiener rows | Available in the cited Lean modules. No simplicity or separate GRH estimate is used. |
| Scalar strong approximation | Open as a Lean source. Supply `KMTTheoremOneAt` for the variance-one cosine reward $\sqrt2\cos(2\pi U)$ and standard Gaussian increments, with the specified maximal tail. The project checks the input moments. |
| Native Brownian sheet limit | Open as a Lean source. Supply `CompactDOVMoment` with the product Wiener passage marginal and the canonical parabolic sheet law on the larger compactum. A [finite-rank calibration](CalibratedPrimeFieldMarginals.lean) can instead supply a unique candidate law if its own coupling assumptions are proved. Its identification with the canonical sheet must be justified. |
| Convergence in probability on an original sample space | Open unless compatible realizations are provided there. To use `in_probability` one needs a single fixed sheet, the native grid errors and the Brownian comparisons on that same space. |
| Other prime arrays or distinct marks | Open unless a joint provider is available. Specify the occurrence law, all shared or repeated primes, signs and weights, a joint phase or clock comparison, centering and variance scales, the joint Brownian approximation and the correct joint sheet law. |

In particular, for the distinct [two variance-clock paths](TwoMarkPassage.lean)
sampled on $(T,2T]$, a sufficient comparison in that module is
`ClockComparison` with $\varepsilon_n\to0$ and
$\mathrm{loss}(q_n)\varepsilon_n\to0$, where
$\mathrm{loss}(q)\asymp q^{5/3}$. Its specialization uses $C/q_n^2$.
It forms one passage field from the two paths. A claim about two distinct
joint passage fields must compare their full joint output, including
dependence. Neither the cumulative cubic plan nor marginal Gaussian limits
provide this for free. No uniform integrability is needed for the stated
weak limits.
