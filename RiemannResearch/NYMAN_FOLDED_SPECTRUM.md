# The constant vector on the folded Nyman grid

The normalized squared mass above the fixed Gram cutoff has a limit. For
every fixed $a>0$, that limit is the full legal capacity deficit

$$
\lim_{N\to\infty}
\frac{\|\mathbf1_{[a,\infty)}(L_N)\mathbf1\|_2^2}{N+1}
=\|1-P_V1\|_{L^2(0,1)}^2
=1-\sup_k C_k=:\Delta .
$$

**Open.** Proving that this limit is zero for $a=1$ would prove RH.
The expanding interval below and a finite product bound separate two ways
to attack that question. Neither assumes that a vanishing Nyman trial exists.

## The finite space and normalization

Use $Q=N+1$ and $x=t/Q$. In $H=L^2((0,1],\mathbb C)$ let $M$ project
onto the functions constant on each cell $[j/Q,(j+1)/Q)$ for
$2\le j<Q-1$ and zero elsewhere. There are $N-2$ such cells for $N\ge2$.
The constant projects to the sum of their indicators. Each has squared
norm $1/Q$, and distinct cells are disjoint up to endpoints. The
squared norms in the Lean statements therefore already contain the
factor $1/Q$. Dividing a Euclidean squared norm by $N$ instead gives
the same limit.

For $g_a(x)=a\lfloor 1/x\rfloor-\lfloor a/x\rfloor$, take the grid
$a=m/Q$, $1\le m<Q$, imposing $\sum c_m=\sum c_m a_m=0$.
Clip these combinations to $(2/Q,1]$ and let $\Pi$ denote the orthogonal
projection onto their closed span. For $m=j+1$ the balanced column

$$
-g_{m/Q}+(2-m)g_{1/Q}+(m-1)g_{2/Q}
$$

equals $\lfloor m/t\rfloor$ after clipping on the head. It is one
on cell $j$ and zero on all later cells. The two moments show that
these columns span the head. Testing the first nonzero cell, and in the
opposite direction the last active column, proves that prescribing the
cell means gives a unique lift. The last omitted cell has zero columns.

Write $S y=y+K y$ for this lift, with $K y$ orthogonal to the cell
space. Let $R=M\Pi|_{\operatorname{ran}M}$. In Lean the lift is
$\Pi R^{-1}y$, and the exact identity

$$
\langle K y,K z\rangle=\langle (R^{-1}-I)y,z\rangle
$$

identifies $L=K^*K=R^{-1}-I$. The eigenvalues are related by
$\lambda=r^{-1}-1$ with $r>0$. Thus the closed high cutoff
$\lambda\ge a$ is precisely $r\le 1/(1+a)$, including equality.
See [NymanFoldedGram](RH/NymanFoldedGram.lean) for the triangular proof,
cell normalization, Gram identity and spectral correspondence.

## Why the exact limit exists

Let $V$ denote the closed Nyman span. In
[NymanFoldedGrid](RH/NymanFoldedGrid.lean) the projections satisfy
$M\to I$ and $\Pi\to P_V$ strongly. For $M$ use step sampling on
bounded continuous functions and density. For $\Pi$, round the
parameter of each generator and repair both moments using the
endpoints $1/Q$ and $1-1/Q$. For vectors orthogonal to $V$, use
the existing period and reflection estimates to bound a grid lift
$u$ by $10(1+\|\mathrm{clip}_Q u\|)$. Pairing against such a vector
only sees the portion lost by clipping. This also works on the
closure by continuity.

Write $y=Mx$ and $d_Q(x)=\|(R-R^2)y\|$. Strong convergence gives
$Ry\to P_Vx$ and $d_Q(x)\to0$. For $0<s<1$ we have

$$
\|\mathbf1_{(-\infty,s]}(R)y-(I-R)y\|
\le \max(s^{-1},(1-s)^{-1})\,d_Q(x).
$$

This follows coordinate by coordinate by splitting at $r=s$, then using
Parseval. See [CompressedSpectralCutoff](Analysis/CompressedSpectralCutoff.lean).
The cutoff applied to $y$ therefore tends to $x-P_Vx$. For $x=1$
the [projection identity](RH/LegalTailNymanProjection.lean) and the
[capacity criterion](RH/LegalTailMeanCapacityDilation.lean)
give the displayed limit and RH equivalence.

## What vanishes unconditionally

Take $s_Q=\sqrt{d_Q(x)}+1/(Q+1)$ and $A_Q=s_Q^{-1}-1$. Eventually
$s_Q\le1/2$, and the last error bound is at most $s_Q$.
Consequently $A_Q\to\infty$ and

$$
\|\mathbf1_{[1,A_Q)}(L)y\|\to0,\qquad
\mathbf1_{[A_Q,\infty)}(L)y\to x-P_Vx .
$$

The second limit uses the embedding by cell values into $H$.
For $x=1$, it suffices to make the second squared norm arbitrarily small
at arbitrarily large $Q$. This is an equivalence, since its limit exists.
See [NymanFoldedSpectrum](RH/NymanFoldedSpectrum.lean) for the moving
cutoff in $R$ and [NymanFoldedProduct](RH/NymanFoldedProduct.lean)
for the growing Gram interval.

## A sufficient estimate with no spectral enumeration

Let $C=I-R$, $v=Cy$, and $F_Q(x)=\|K y\|^2$. The mixed Gram identity gives

$$
\langle K Rv,K y\rangle=\langle Cv,y\rangle=\|v\|^2,\qquad
\|K Rv\|^2=\langle Cv,Rv\rangle .
$$

Since $C$ is the compression of $I-\Pi$, it is a contraction.
Cauchy–Schwarz yields $\|v\|^4\le F_Q(x)\|v\|d_Q(x)$ and hence

$$
\boxed{\ \|(I-R)y\|^3\le F_Q(x)\,d_Q(x)\ }.
$$

The scalar ratio for an eigenvector at $\lambda>0$ is
$\lambda/(1+\lambda)$. This shows sharpness in the general graph
inequality, without requiring sharpness on the Nyman constant.

**Conditional research reduction.** If $F_Q(1)d_Q(1)$ is arbitrarily
small at arbitrarily large ranks, the cubic estimate forces
$\Delta=0$. Equivalently, a positive deficit would force
$\liminf_Q F_Q(1)d_Q(1)\ge\Delta^{3/2}>0$.
The finite quantities use only the cell projection, its inverse, and
the Gram identity. The defect tends to zero unconditionally. The exact
cost may grow, so the product hypothesis remains open. No converse for
this sufficient hypothesis is claimed.

## Lean entry points

All application declarations live in
`RiemannResearch.RH.Burnol.ContinuousNyman.FoldedGrid`.

| Statement | Declaration |
| --- | --- |
| Normalized cell input | `cell_constant` and `cell_sq` |
| Graph realization | `mean_synthesize`, `synthesize_unique`, `fluctuation_gram` |
| Positive resolvent spectrum and cutoff | `gram_eigen` and `gramHigh_eq` |
| Strong and scalar limits | `gramHigh_tendsto` and `gramHigh_constant_tendsto` |
| Fixed threshold one | `gramHigh_constant_zero_iff_rh` |
| Diverging endpoint and vanishing interval | `level_tendsto_atTop` and `gramHigh_growing_band` |
| Remaining tail | `moving_constant_tendsto` and `moving_cofinal_iff_rh` |
| Mixed identity and cubic bound | `fluctuation_test` and `cubic_defect` |
| Conditional product implication | `gramHigh_zero_of_product` and `rh_of_constant_product` |

The normalization, cutoff and product calculations use exact mathematics.
The scalar sharpness observation and the liminf formulation above are
explanations of the finite estimate. The Lean reduction is stated directly
using cofinal quantifiers.
