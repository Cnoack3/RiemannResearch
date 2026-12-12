# A strict gain for the Hardy detector from three ordinates

## Statement

Write $S=N_0^s$ for the number of simple critical zeros and $N$ for
the count with all multiplicities. Put

$$
p=0.003,\qquad b=21/40,\qquad
\kappa=\tfrac32-2^{-1/2}\cot(2^{-1/2}),\qquad
K=\frac{\kappa-bp^2}{1-p^2}.
$$

For the actual zeta function on $(T,2T]$ and on $(0,T]$, the lower
limit of $S/N$ is at least $K$. In particular $K>0.67250203119$.
The regular two-sided third-derivative detector recovers any fixed
fraction below $K$ for every sufficiently large height and all
sufficiently fine regular meshes **at that height**. The raw capped slope
mass divided by the square of its cap has the same lower bound with
a suitable height-dependent cap. Neither result needs a distribution
law for pairs or an assumption on the locations of zeros.

The improvement over the unrotated matrix estimate is exactly
$p^2(\kappa-b)/(1-p^2)$. The three-point inequality forces positive
slack for this specific window. The larger fraction in
[Knausgård](https://arxiv.org/abs/2610.08965) uses a different packing
and test function. It is relevant context and supplies no hypothesis
or numerical certificate here.

## The overlap obstruction

Use angular frequency, $L=\lambda\log(T/(2\pi))$ with
$0.99\le\lambda<1$, and ramp width $w$. Write $a=\sqrt2\lambda$,
$u=\cos(a/2)$ and $v=a\sin(a/2)$. For a scaled gap $x$ put

$$
I(x)=\int_{-1/2}^{1/2}\cos(at)\cos(xt)\,dt,\qquad
A_x+iB_x=(ux-iv)e^{ix/2}.
$$

The two exact identities are
$(x^2-a^2)I(x)=2B_x$ and $A_x^2+B_x^2=u^2 x^2+v^2=:n_x$.
They include resonances. For $z=x+y$, $D=x^2+xy+y^2$ and
$Q=u^2D+v^2$, multiplication gives

$$
(B_x A_y+A_x B_y)A_z-(A_x A_y-B_x B_y)B_z=-vQ.
$$

When $|x|,|y|,|z|\le24$, we have $D\le576$. For $xy\ge0$
use $D\le z^2$, otherwise use $D\le\max(x^2,y^2)$. If all three
integrals had modulus at most $1/330$, then
$660|B_x|\le x^2+2$ and likewise at $y,z$. Using
$2|rs|\le r^2+s^2$ in the four products gives

$$
1320vQ\ \le\ \sum_{\mathrm{cyc}}(x^2+2)(n_y+n_z)
=2DQ+8u^2D+2v^2D+12v^2\ \le\ 1168Q .
$$

Here $u^2\ge1/2$ and $v^2\le2$, so $v^2\le4u^2$. But
$v\ge89/100$ by $\sin t\ge t-t^3/6$ for $t\ge0$ and $7/5\le a\le\sqrt2$.
This contradicts $Q>0$. Keeping all three quadratic weights is
important to the constant.

Write $\Phi(r)$ for the real Fourier transform of the **square** of
the tapered window. The ramps cost at most $2w$ in absolute value.
For $L\ge86400w$, three ordinates of diameter at most $24/L$
therefore contain a pair with $|\Phi(r)|\ge pL$, where $r$ is their
signed difference. The phase identity uses no lower gap bound.

## Saving on the original finite matrix

Let $A$ be the normalized finite zero matrix on the enlarged interval
$I'=(T-\sqrt T,2T+\sqrt T]$. Use the decomposition and multiplicities
of [the formal zero-side calculation](RH/WeilExplicitFormula/ZeroSide/Mult.lean).
Let $a_T$ be the normalized window mass, $1/2\le a_T\le1$.
For a pair of simple critical rows $f,g$ from the preceding estimate,
put $t=\Phi(r)/(a_T L)$. The full Poisson identities give the
diagonal norms and mixed product. Summing the two nonnegative squares
over the retained indices gives

$$
\tfrac12\|f+g\|^2\le1+t,\qquad
\tfrac12\|f-g\|^2\le1-t,\qquad |t|\ge p .
$$

In particular $|t|\le1$. This step avoids replacing a truncated
inner product by the full one. The exact replacement

$$
ff^*+gg^* =\tfrac12(f+g)(f+g)^*+\tfrac12(f-g)(f-g)^*
$$

preserves $A$. For the increasing function $k(s)=4-(2-s)_+^2$,
the combined cost falls from the budget $6$ to at most
$k(1+t)+k(1-t)=6-2t^2$. Iteration removes disjoint pairs. Each critical root of multiplicity two or more still costs at most
$4$. The off-line part keeps its original index bound.

Put $M=2(\lfloor L(T+2\sqrt T)/24\rfloor+1)$. For any subset
with more than $M$ remaining rows, some bin contains three. Thus,
writing $s_1$ for simple critical roots in $I'$ and $N_*=N(I')$,

$$
4\operatorname{tr}A-\|A\|_F^2-2N_*
\le s_1-p^2(s_1-M).
$$

If $s_1\le M$ the original bound by $s_1$ also holds. Riemann–von
Mangoldt gives $M\le bN$ eventually on the dyadic block. The proof
uses $N\ge0.159\,T\log T$, $L\le\log T$ and
$\sqrt T\le T/2000$ sufficiently far out.

## What can saturate?

Let $E=N_*-N$ and $Z=4\operatorname{tr}A-\|A\|_F^2-2N_*-E$.
This is the scalar called `zeroScore` in the code. For each fixed
admissible $\lambda$, the existing arithmetic estimates give
$Z\ge(H_D(\lambda)-o(1))N$. The proof extracts this comparison
*before* imposing any rank or multiplicity inequality. Using
$s_1\le S+E$ and $s_1\le N+E$ gives two upper bounds,

$$
 Z\le(1-p^2)S+bp^2N,\qquad
 Z\le[1-(1-b)p^2]N=0.999995725\,N .
$$

In particular **this scalar cannot saturate at one**, even if almost
every zero is simple and critical. This is distinct from the remaining
question about the detector. Sending $\lambda$ to one after the
large-height estimates gives $K$ on dyadic blocks, then cumulatively
by the repository's dyadic transfer. No uniform convergence in
$\lambda$ is assumed.

One can keep the exact remainder
$R=(1-p^2)S+bp^2N-Z\ge0$. Then

$$
 (1-p^2)(N-S)=[1-(1-b)p^2]N-Z-R.
$$

To reach density one by this approach requires controlling the **sum**
$Z+R$ to within $o(N)$ of its upper bound. The nonnegativity of $R$
alone cannot do this. Taking $R$ from the desired count just restates
the problem. The argument leaves open `SlopeLower` and `RegularLower`,
a high-frequency trace law and a rate for mesh recovery as
height grows.

## Uniform finite-mesh version and its verification boundary

The [cluster argument](HARDY_CLUSTERED_TRACE.md) also admits the
rotations. After centering the rows, pair only centers of singleton
clusters. A touched off-line copy is incident to an edge and hence
cannot be a singleton. Every singleton is therefore a real critical
row. This includes copies in the enlarged interval, for which the
same Poisson bound holds. Pair distinct singleton indices even if
their ordinates agree. Cluster residual rows are never rotated.

With the notation of that argument, the resulting finite comparison is

$$
4\operatorname{tr} A-\|A\|_F^2-2N_* -4\mathcal E-p^2 M
\ \le\ (1-p^2)(H+U).
$$

The [finite theorem](Analysis/HardyZPackedCells.lean) takes the
assignment, matrix budgets, pair condition and actual disk tests as
explicit inputs. To apply it on paper, use the same cosine window
with the endpoint profile in (3) of the cluster argument. The overlap
bound applies at $\lambda=1$ as well. In the notation of the paper, take $L=\Lambda$ and
$\lambda=\Lambda/\log(T/(2\pi))$. The ratio is eventually in
$[0.99,1]$ and the plateau has fixed-width ramps. With $M\le bN$, the bounds of
the cluster argument give
$H/N\ge K-O(q^2+\log\log T/\log T)$.
This last uniform assertion uses the earlier paper estimates. The
unconditional Lean theorem for the grid retains the iterated quantifiers.

## Code and provenance

* [Cosine identities](Analysis/HardyZCosineTriple.lean) and
  [tapered overlap](Analysis/HardyZCosineOverlap.lean) prove the
  three-point bound with explicit constants.
* [Projection](Analysis/HardyZPoissonRotation.lean),
  [pair selection](Analysis/HardyZPairPacking.lean),
  [multiplicities](Analysis/HardyZPackedBlock.lean) and
  [frequency bins](Analysis/HardyZFrequencyBins.lean) work with the
  original finite matrix.
* [Score and limits](Analysis/HardyZPackedScore.lean) use the existing
  Zeta23 trace estimates, with the intermediate lower bound now exposed
  by [SeamMult](RH/WeilExplicitFormula/Assembly/SeamMult.lean) and
  [Mult](RH/WeilExplicitFormula/ThmD/Mult.lean). The ramp estimate and
  scaling identity in [Window](RH/WeilExplicitFormula/ThmD/Window.lean)
  are reused unchanged.
* [Iteration and slopes](Analysis/HardyZPackedDetector.lean) apply the
  result to the optimized third-derivative detector.

The base multiplicity argument appears in [Alpöge and Furman](https://arxiv.org/abs/2608.13637).
The analytic window is that of [Theorem D, §7.1](https://assets.claude.com/564f962e60643842f5fcb4a17c9dbc8f608f1c37.pdf).
The formal input is the repository's vendored implementation. The
weighted three-point calculation and disjoint rotations above are a
direct derivation for this window. No claim of priority is made.
