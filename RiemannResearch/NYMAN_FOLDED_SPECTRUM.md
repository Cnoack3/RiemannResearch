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
The expanding interval and the product bounds below give finite estimates
for that question. Neither assumes that a vanishing Nyman trial exists.

For the unit constant, the new scalar criterion uses squared leakage
$L_Q=\|(I-M)\Pi M1\|^2$. Lean gives $4d_Q^2\le L_Q\le d_Q$. The checked inequality
$\|M1-\Pi M1\|^4\le F_Q L_Q$ and the limit of its left side imply
$\liminf F_Q L_Q\ge\Delta^2$. On paper, triangular inversion gives
$F_Q=o(Q/(\log Q)^A)$ for every fixed $A>0$. A remaining sufficient
estimate is $L_Q\ll (\log Q)^A/Q$ along some unbounded sequence.
No claim of this rate or of necessity is made.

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

## The scalar leakage criterion

[Exact remainders, local jump cancellation, and variable prices](NYMAN_FOLDED_LEAKAGE_CANCELLATION.md)
record the subsequent formal refinements and the remaining arithmetic estimate.

Write $p=\Pi y$, $z=p-Mp$, $g=\|y-p\|^2$, and $L=\|z\|^2$.
Here $L$ is squared leakage. The Gram operator in the preceding sections
is still denoted by $L_N$. The least-squares lift is $p=S R y$, so
$z=K R y$. Orthogonality and the mixed identity give

$$
\langle z,Ky\rangle=\langle Cy,y\rangle=g,\qquad
L=\langle RCy,y\rangle,\qquad g=\|Cy\|^2+L.
$$

The resulting inequality and its exact remainder, with $F=F_Q(x)$, are

$$
g^2\le F L,\qquad
L\,\|Ky\|^2-|\langle z,Ky\rangle|^2
 = L\,\|Ky-(g/L)z\|^2\quad (L>0).
$$

For $L=0$ the pairing and $g$ vanish. The last equality displays exactly
what Cauchy–Schwarz discards. The pairing, inequality, exact remainder, and limits are
formalized in [NymanFoldedLeakage](RH/NymanFoldedLeakage.lean).
Strong convergence gives $L\to0$ and $g^2\to\Delta^2$ for the constant.
Thus $\liminf_Q F_Q(1)L_Q(1)\ge\Delta^2$.

**Conditional research reduction.** Arbitrarily small $F_Q(1)L_Q(1)$
at arbitrarily large ranks suffices for RH. This estimate is **open**.
For a general input the same condition implies membership in the closed
Nyman span.

### Comparison with the cubic estimate

For $D=RCy$ we have $M\Pi z=D$ and $Mz=0$. Reflection in the head
is isometric, so the exact comparison is

$$
L=4d^2+\|(I-M)(2\Pi-I)z\|^2,\qquad L=\langle D,y\rangle\le d\|y\|.
$$

Consequently $4Fd^2\le FL\le Fd$ for the unit constant. Smallness of
the old product implies smallness of the new one on the same ranks.
In the other direction $Fd\le\sqrt{F(FL)}/2$, which suffices if $F$
stays bounded on those ranks. No strict separation on the Nyman grid
has been established. The two inequalities also bound different powers
of different finite errors.

A paper example explains why the missing implication needs more
information. In a three-dimensional graph take $R$ diagonal with
eigenvalues $t^3,1/2,1$ and a unit input with squared masses
$t^2,t^2,1-2t^2$, where $0<t<1/2$. This is realized by the diagonal
$K=(R^{-1}-I)^{1/2}$ into a second copy of the space. Then

$$
F=t^{-1}(1-t^3)+t^2,\quad L=t^5(1-t^3)+t^2/4,\quad
d^2=t^8(1-t^3)^2+t^2/16 .
$$

As $t\downarrow0$, $FL\to0$ while $Fd\to1/4$. Rotating the eigenbasis
can keep the input fixed. This example concerns general graphs only.

### Physical cell energies

For $I_j=[j/Q,(j+1)/Q)$, $2\le j<Q-1$, put

$$
m_j(v)=Q\int_{I_j}v,\qquad
E_j(v)=\int_{I_j}|v-m_j(v)|^2
=\int_{I_j}|v|^2-\frac{|m_j(v)|^2}{Q}.
$$

The last equality is formalized by `binEnergy_eq`. More generally,
`binEnergy_best_constant` retains the exact remainder
$\int_{I_j}|v-c|^2=E_j(v)+|m_j(v)-c|^2/Q$ for every constant $c$.
The Lean file [NymanFoldedCellEnergy](RH/NymanFoldedCellEnergy.lean)
proves the cell-mean formula and both centered sums

$$
L=\sum_j E_j(p),\qquad F=\sum_j E_j(Sy).
$$

The projections vanish off the retained cells, up to null sets.
For the constant $m_j(Sy)=1$. There is no extra division by $Q$ in
physical coordinates. Below, each integral in the variable $t=Qx$
requires the factor $1/Q$.

## Triangular inversion for the constant (paper argument)

Take $Q\ge 4$. Set $N=Q-1$, work on $t\ge2$, and extend functions by zero above $N$.
Let $P$ average on unit cells $[j,j+1)$ and let
$D_d f(t)=f(dt)$ for positive integers $d$.
Write $T=\sum_d D_d$ and $B=\sum_k\mu(k)D_k$. These operators on
functions supported in $[2,N]$ involve finite sums. By divisor inversion
$TB=BT=I$. The crucial elementary relation is

$$
(PD_d f)_j=\frac1d\sum_{r=0}^{d-1}(Pf)_{dj+r},
\qquad PD_d=PD_dP.
$$

Thus $PTP$ on step functions has inverse $PBP$, since
$PTPBP=PTBP=P$ and $PBPTP=PBTP=P$. For a step function
$A$ with values $A_j$ and $A_N=0$,

$$
(TA)(t)=\sum_{m=3}^{N}(A_{m-1}-A_m)\lfloor m/t\rfloor
$$

almost everywhere, by telescoping for each $d$. Each floor is the clipped balanced column with numerator $m$.
The two correcting terms at numerators $1,2$ vanish on this head. Therefore the unique lift of any step input $h$
is $TPBh$, since $PTPBh=PTBh=h$. Its fluctuation is $T(P-I)Bh$.

For $h=\mathbf 1_{[2,N)}$, write $b(t)=\sum_{k<N/t}\mu(k)$, the
Mertens function at $N/t$ away from jump points. The explicit solution is

$$
A_j=\sum_{k\ge1}\mu(k)\,[N/k-j]_0^1,\qquad
e=Pb-b,\qquad
F_Q(1)=\frac1Q\int_2^N\left|\sum_{d\ge1} e(dt)\right|^2\,dt ,
$$

where $[v]_0^1=\min(1,\max(0,v))$. In particular each $e(dt)$ has
mean zero on every unit cell. This cancellation leaves the signed
cross terms between different dilations.

There is also a finite rational formula for both energies. On cell $j$
write $t=j+u$ with $0<u<1$. For any column coefficients $a_m$ the
centered value equals

$$
\sum_{m,d:\,0<m/d-j<1} a_m\big(\mathbf1_{u<m/d-j}-(m/d-j)\big).
$$

Regroup equal fractions $\alpha=m/d-j$ with weight $w_j(\alpha)=\sum a_m$
over the corresponding pairs. The cell energy is exactly

$$
\frac1Q\sum_{\alpha,\beta} \overline{w_j(\alpha)}w_j(\beta)
\big(\min(\alpha,\beta)-\alpha\beta\big).
$$

This follows by multiplying the two centered indicators and integrating.
Use $a_m=A_{m-1}-A_m$ for $F$. For $L$ use the coefficients of $p$.
Specifically, let $U$ be the unit-cell mean matrix of the floor columns
and $W$ the sum of their centered Gram matrices in the $t$ variable.
The normal equations are $(U^*U+W)a=U^*\mathbf1$, and $L=a^*Wa/Q$.
The diagonal of $U$ is one in increasing cell and column order. All data
are rational, including the coefficient solution for the constant.
Replacing the kernel by its diagonal loses signed cancellations.

### A quantitative bound for the exact cost (paper)

Let $H_N=\sum_{d\le N}1/d$. Weighted Cauchy–Schwarz with weights $1/d$
and the substitution $u=dt$ give

$$
QF_Q(1)\le H_N\sum_{d\le N}\int_{2d}^\infty |e(u)|^2\,du
=H_N\int_2^N\lfloor u/2\rfloor |e(u)|^2\,du.
$$

Take an integer $2\le J\le N$ and
$E(X)=\sup_{v\ge X}|M_{\rm arith}(v)|/v$, with
$M_{\rm arith}(v)=\sum_{k\le v}\mu(k)$. On $[2,J)$ an almost-everywhere
bound for $b$ is $N E(N/J)/u$. As $P$ is orthogonal on each cell,
$\int_j^{j+1}|e|^2\le\int_j^{j+1}|b|^2$. Hence these cells contribute
at most $N^2 E(N/J)^2 H_N$ to the weighted integral, since
$\lfloor u/2\rfloor\le j$ there.

For $j\ge J$ let $n_j$ count integers $k$ with $j<N/k<j+1$.
Then $|e|\le n_j$ almost everywhere on that cell by total variation,
$n_j\le 1+N/j^2$, $\sum n_j\le N/J$, and
$\sum jn_j\le NH_N$. Thus the remaining contribution is at most
$\sum jn_j^2\le NH_N+N^2/J^2$. Altogether,

$$
\boxed{\quad QF_Q(1)\le
H_N\left(N^2 H_N E(N/J)^2+NH_N+N^2/J^2\right).\quad}
$$

Choosing $J=\lfloor\sqrt N\rfloor$ for $N\ge4$ and applying
[M_stretched_loglog_bound](NumberTheory/PrimeNumberTheorem/MertensStretchedDecay.lean)
gives, for some $c>0$ and all sufficiently large $Q$,

$$
F_Q(1)\ll Q\exp\!\big[-c(\log Q\log\log Q)^{1/11}\big].
$$

Indeed $N/J\ge\sqrt N$, and the logarithm of the harmonic factors is
$O(\log\log N)=o((\log N\log\log N)^{1/11})$. In particular
$F_Q(1)=o(Q/(\log Q)^A)$ for every fixed $A>0$. This deduction is on
paper. The cited estimate for the Mertens function is in Lean.

This bounds the product by the displayed majorant times $L_Q(1)$.
A cofinal bound $L_Q(1)\ll(\log Q)^A/Q$ for any fixed $A$ would suffice.
Even $L_Q(1)\ll Q^{-1}\exp(c'(\log Q\log\log Q)^{1/11})$ with $c'<c$
would suffice. These are **open sufficient conditions**. Convergence of
$L_Q(1)$ to zero alone does not supply any such rate. Conversely,
$\Delta>0$ would force $Q L_Q(1)/(\log Q)^A\to\infty$ for every fixed $A$.

### What the two moment cancellations and reflection control (paper)

For a full balanced lift $v=\sum c_m g_{m/Q}$ put $f(r)=v(1/r)$
for $r\ge1$, extending by the same generator formula for $r>0$.
The first moment cancels the common floor, so
$f(r)=-\sum c_m\lfloor mr/Q\rfloor$ and $f(r+Q)=f(r)$.
The zeroth moment then gives $f(Q-r)=-f(r)$ almost everywhere.
In particular $f=0$ on $(0,1)$, and reflection yields the exact norm

$$
\|v\|^2=\int_1^{Q/2}|f(r)|^2
\left(\frac1{r^2}+\sum_{n=1}^\infty
\left[\frac1{(nQ-r)^2}+\frac1{(nQ+r)^2}\right]\right)\,dr .
$$

For $0<r\le Q/2$ the weight divided by $r^{-2}$ is increasing, with
maximum $1+\sum_{n\ge1}((2n-1)^{-2}+(2n+1)^{-2})=\pi^2/4$.
For example the odd-square sum follows by Parseval for the sine series
of $1$ on $(0,\pi)$, with coefficients $4/(\pi n)$ at odd $n$.
The clipped norm squared uses just the leading weight $r^{-2}$.
Therefore

$$
\|\operatorname{clip}_Q v\|^2\le\|v\|^2
\le(\pi^2/4)\|\operatorname{clip}_Q v\|^2 .
$$

For the exact lift the clipped norm squared is $(Q-3)/Q+F_Q(1)$.
The two moments are already imposed in every column, including the
two endpoint repairs. They place no further linear restriction on the
head coefficients. Reflection controls the tail *given* the head energy.
It does not bound that energy independently or turn the vanishing
of $L_Q$ into a rate.

## Changing the fluctuation penalty

A way to focus directly on $L$ is to change the price of within-cell
fluctuations. For $s>0$ let

$$
\Phi(s)=\min_u\{\|y-u\|^2+s\|Ku\|^2\},\qquad
u_s=(I+sK^*K)^{-1}y .
$$

Here $u_1=Ry$ and $\Phi(1)=g$. Completing the square at $u_s$ gives

$$
\Phi(1)-\Phi(s)=(1-s)L+\|u_s-u_1\|^2+s\|K(u_s-u_1)\|^2 .
$$

At $s=1/2$ there is a second proof without eigenvalues. Let
$v$ be any head vector, $u=Mv$, $a=(I-M)v$ and $z=(I-M)p$. Then

$$
g-\left(\|y-v\|^2-\tfrac12\|a\|^2\right)
 = L - \|u-Ry\|^2 - \tfrac12\|a-2z\|^2 .
$$

The left side is the improvement over the original minimum. Its
supremum over $v$ is at most $L$, and choosing $v=p$ gives $L/2$.
This exact remainder and comparison are formalized by
`halfPrice_remainder` and `priceDrop_bounds` in
[NymanFoldedCellEnergy](RH/NymanFoldedCellEnergy.lean).
The division-free general-price remainder, positive-price savings bounds,
and normalized one-sided slope are formalized in
[NymanFoldedPenalty](RH/NymanFoldedPenalty.lean). Its proofs use a supremum
of savings, without constructing the displayed optimizer. A moving-price
RH criterion must divide the optimal-value difference by $1-s$; see the
[exact cancellation supplement](NYMAN_FOLDED_LEAKAGE_CANCELLATION.md).

In the Gram basis the drop per unit squared input mass is
$(1-s)\lambda/((1+\lambda)(1+s\lambda))$, whereas the leakage is
$\lambda/(1+\lambda)^2$. Hence for $s=1/2$,

$$
\tfrac12 L\le \Phi(1)-\Phi(1/2)\le L.
$$

Both minima are rational normal-equation calculations using $U^*U+sW$.
The scalar product condition is therefore equivalent to cofinal
smallness of $F_Q(1)(\Phi_Q(1)-\Phi_Q(1/2))$. A cofinal bound by
$(\log Q)^A/Q$ for the **difference** of these minimum values would
meet the sufficient rate above. Controlling each value only to $o(1)$
does not achieve this. No residue trials enter this argument.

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
| Scalar pairing and squared leakage | `spill_pair`, `leakage_moment`, `scalar_leakage` |
| Defect comparison | `leakage_reflection`, `four_defect_sq_le_leakage`, `constant_product_le_cubic` |
| Limits and implication | `headGap_constant_sq_tendsto`, `leakage_tendsto_zero`, `rh_of_constant_leakage_product` |
| Changing the penalty | `halfPrice_remainder`, `priceDrop_bounds`, `rh_of_constant_priceDrop_product` |
| Physical cell integrals | `head_supported`, `cell_projection_mean`, `leakage_cells`, `exactCost_cells` |
| Exact remainders and barrier | `headGap_pythagoras`, `scalar_leakage_remainder`, `eventual_constant_leakage_barrier` |
| Input reflection | `input_reflection_energy`, `leakage_le_quarter_norm` |
| Cell second moments and arbitrary centers | `binEnergy_eq`, `binEnergy_best_constant` |
| General fluctuation price | `penalty_remainder`, `penaltyDrop_bounds`, `normalizedPenaltyDrop_uniform_error` |
| Moving-price reduction | `rh_of_constant_moving_penalty_product` |

The finite inequalities and cofinal reductions use exact mathematics.
The scalar sharpness observation and the liminf formulation above are
explanations of the finite estimate. The Lean reduction is stated directly
using cofinal quantifiers.
