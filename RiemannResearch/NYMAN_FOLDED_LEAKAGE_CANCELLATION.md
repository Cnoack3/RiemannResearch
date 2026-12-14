# Folded Nyman scalar leakage: exact remainders and cancellation

Source: the user-provided argument, starting from
[the December 13 folded Gram development](https://github.com/Cnoack3/RiemannResearch/commit/2a3e86bf7ec361e98fa94f45ccd018e634d3c7a3).
The basic scalar criterion and centered cell sums were already added by
[2f208fd9](https://github.com/Cnoack3/RiemannResearch/commit/2f208fd9d33a9ce4e6375976cd67e5c66fc40e84).
This supplement records exact refinements and identifies the arithmetic
estimate still required. All quantities below use the physical L2 norm.

## The exact scalar identity

Write M for the cell projection, Pi for the clipped-head projection,
y=Mx, R=M Pi restricted to the cell space, C=I-R, and Sy=y+Ky for
the unique head lift with prescribed cell means. Put

- p=Pi y=SRy;
- z=(I-M)p=KRy;
- g=||y-p||^2;
- L=||z||^2;
- F=||Ky||^2;
- d=||(R-R^2)y||.

The existing Gram identity gives

$$
\langle KRy,Ky\rangle=\langle Cy,y\rangle=g,\qquad
\|KRy\|^2=\langle(R-R^2)y,y\rangle=L.
$$

Thus the user's requested estimate is exactly

$$
\boxed{|\langle Cy,y\rangle|^2=g^2\le FL.}
$$

There are two exact remainder identities:

$$
g=\|Cy\|^2+L,
$$

and, for L>0,

$$
FL-g^2=L\left\|Ky-\frac gLz\right\|^2.
$$

The first is `headGap_pythagoras`; the second is
`scalar_leakage_remainder` in [NymanFoldedLeakage](RH/NymanFoldedLeakage.lean).
The original mixed identity, moment identity, and inequality remain
`spill_pair`, `leakage_moment`, and `scalar_leakage`.

## Cofinal implication and a lower barrier

Strong convergence gives L_Q(x) to zero and

$$
g_Q(x)\longrightarrow\|x-P_Vx\|^2.
$$

Consequently, the cofinal condition

$$
\forall\varepsilon>0\;\forall N\;\exists Q\ge N:
F_Q(x)L_Q(x)<\varepsilon
$$

forces x into the closed Nyman space. For x=1 it implies RH.
These are `mem_closedSpace_of_leakage_product` and
`rh_of_constant_leakage_product`.

Let Delta=1-sup_K C_K. The new `eventual_constant_leakage_barrier`
states the precise lower-limit consequence without introducing extended
real liminf notation:

$$
b<\Delta^2\quad\Longrightarrow\quad
\text{eventually }b<F_Q(1)L_Q(1).
$$

The cofinal upper estimate remains **Open**. No converse from RH to
this product estimate is asserted.

## Reflection and comparison with the cubic estimate

The original reflection of the spill gives

$$
L=4d^2+\|(I-M)(2\Pi-I)z\|^2.
$$

The scalar moment gives L<=d||y||. Hence for the unit constant,

$$
4Fd^2\le FL\le Fd.
$$

The older `cubic_defect` bounds ||Cy||^3 by Fd. Its cofinal
small-product hypothesis therefore implies the scalar hypothesis.
The inequalities bound different finite errors and powers; no strict
separation on the actual Nyman grid has been proved.

Reflecting the input y gives another exact identity:

$$
\boxed{\|y\|^2=\|2Ry-y\|^2+4L.}
$$

This is `input_reflection_energy`, and it yields
`leakage_le_quarter_norm`:

$$
0\le L_Q(x)\le\frac{\|Mx\|^2}{4}\le\frac{\|x\|^2}{4}.
$$

This uniform bound is not a decay rate.

## Exact physical cell formulas

For Q>=3 and retained cells I_j=[j/Q,(j+1)/Q), 2<=j<Q-1, define

$$
m_j(v)=Q\int_{I_j}v,\qquad E_j(v)=\int_{I_j}|v-m_j(v)|^2.
$$

Endpoints are handled almost everywhere in the Lean `bin` definition.
The new `bin_measure_real` and `binEnergy_eq` give

$$
|I_j|=\frac1Q,\qquad
E_j(v)=\int_{I_j}|v|^2-\frac{|m_j(v)|^2}{Q}.
$$

More generally, `binEnergy_best_constant` retains the complete
nonnegative error for any proposed constant c:

$$
\boxed{\int_{I_j}|v-c|^2
=E_j(v)+\frac{|m_j(v)-c|^2}{Q}.}
$$

It applies to every L2 input, without head membership. In particular,

$$
L=\sum_j E_j(p),\qquad F=\sum_j E_j(Sy).
$$

Those centered sums were already `leakage_cells` and `exactCost_cells`.
All of these declarations are in
[NymanFoldedCellEnergy](RH/NymanFoldedCellEnergy.lean).

## Local jumps, moments, and reflection

For real jump positions a,b in [0,1], let h_a(u)=1_{u<a}-a and

$$
B(a,b)=\min(a,b)-ab.
$$

The centered-indicator covariance is B. Its integral interpretation and
finite real-weighted square integral are proved by
`integral_centeredJump_mul` and `integral_centeredJump_sum_sq` in
[CenteredJumpIntegral](Analysis/CenteredJumpIntegral.lean). The signed finite kernel
identities are in [CenteredJumpKernel](Analysis/CenteredJumpKernel.lean).
They apply before absolute values are taken on individual summands.

### Paired jumps

Writing delta=|a-b| gives

$$
\|h_a-h_b\|_{L^2(0,1)}^2
=B(a,a)+B(b,b)-2B(a,b)
=\delta(1-\delta)\le\delta.
$$

Thus nearby opposing jumps can be estimated by their spacing.
For ordered disjoint intervals a<=b<=c<=d, the paired covariance is

$$
\langle h_a-h_b,h_c-h_d\rangle=-(b-a)(d-c).
$$

For a finite family of pairwise disjoint intervals contained in [0,1],
with lengths delta_i and real weights w_i, the entire signed energy is

$$
\sum_iw_i^2\delta_i-\left(\sum_iw_i\delta_i\right)^2
\le\sum_iw_i^2\delta_i.
$$

The exact negative square is retained by `pairedGram_eq`; the bound
is `pairedGram_le_diagonal`. Intervals may meet at endpoints.

### Local moment decomposition

For real weights, put S_0=sum_i w_i and S_1=sum_i w_i a_i.
Then `gram_eq_moments` gives

$$
\sum_{i,j}w_iw_jB(a_i,a_j)
=S_0S_1-S_1^2
-\frac12\sum_{i,j}w_iw_j|a_i-a_j|.
$$

Under the two **local** conditions S_0=S_1=0, only the signed distance
form remains. These local conditions are explicit hypotheses in
`gram_two_moments`.

### Reflection blocks

The kernel obeys B(1-a,1-b)=B(a,b). Opposite reflection combinations
are orthogonal. When a+b<=1,

$$
\langle h_a+h_{1-a},h_b+h_{1-b}\rangle=2\min(a,b),
$$

$$
\langle h_a-h_{1-a},h_b-h_{1-b}\rangle
=2\bigl(\min(a,b)-2ab\bigr).
$$

The declarations `mixed_reflection_zero`, `plus_reflection_gram`,
`minus_reflection_gram`, and `reflection_block` preserve these
terms exactly.

### What remains arithmetic

For floor columns on t=Qx, cell jump positions are fractions m/d-j.
Grouping equal fractions gives the local kernel above. Pairing adjacent
numerator jumps at a fixed denominator additionally requires matching
opposite weights. If summation by parts is used to form pairs, every
unpaired jump and endpoint residual must be retained. The full
floor-column expansion and the hypotheses on the actual least-squares
coefficients still need their own arithmetic proof.

The global constraints sum c_m=0 and sum m c_m=0 cancel the common
floor term and give reciprocal reflection of the full lift. They do
not imply the local jump moments: the repair columns with numerators
1 and 2 vanish on the clipped head, allowing arbitrary head
coefficients. The reciprocal reflection estimates bound the omitted
tail using the head norm, without an independent estimate on that norm.

The next quantitative problem is to control the signed cross terms
from overlapping jumps with different denominators for the actual
least-squares head. No residue trials enter these arguments.

## Varying the fluctuation price

For v in the head, a=(I-M)v, and real s, set

$$
J_s(v)=\|y-v\|^2-(1-s)\|a\|^2
=\|y-Mv\|^2+s\|a\|^2.
$$

The new [NymanFoldedPenalty](RH/NymanFoldedPenalty.lean) proves the
division-free identity `penalty_remainder`:

$$
\boxed{s\bigl(g-J_s(v)\bigr)
=(1-s)L-s\|Mv-Ry\|^2-\|sa-z\|^2.}
$$

It is valid at every real price, including zero. For s>0, let
D_s=sup_v(g-J_s(v)). Then `penaltyDrop_bounds` gives

$$
(1-s)L\le D_s\le\frac{1-s}{s}L.
$$

For 0<s<1 the normalized drop satisfies

$$
L\le\frac{D_s}{1-s}\le\frac Ls,\qquad
0\le\frac{D_s}{1-s}-L\le\frac{1-s}{s}L.
$$

The quarter bound also gives the uniform error
$(1-s)\|x\|^2/(4s)$, formalized by `normalizedPenaltyDrop_uniform_error`.
This proves the limit to L as s tends to one from below. At every
fixed s in (0,1), cofinal smallness of F D_s/(1-s) is equivalent to
cofinal smallness of FL. For moving admissible prices, the normalized
small-product hypothesis still implies RH. The proofs use suprema
of savings and do not require a formal construction of the optimizer.

Normalization is essential when prices move toward one. On paper,
take s_Q=1-1/((Q+2)(1+F_Q)) for the unit constant. Then s_Q>=1/2
and the quarter bound gives unconditionally

$$
F_QD_{s_Q}\le\frac{1-s_Q}{s_Q}F_QL_Q
\le\frac1{2(Q+2)}\longrightarrow0.
$$

Thus unnormalized moving-price smallness would not supply the missing
RH estimate.

## Remaining rate and status

The older proof guide gives a **paper-only** triangular-inversion
bound F_Q(1)=o(Q/(log Q)^A) for every fixed A>0. Its use of the
Mertens estimate is unconditional, but the whole cost argument has
not been formalized here. Combined with it, a cofinal estimate
L_Q(1)=O((log Q)^A/Q) would suffice. That leakage estimate is **Open**.

A concrete symbolic target uses the unit-cell mean matrix U of the
floor columns and their centered Gram matrix W in the variable t=Qx.
For the constant, the actual least-squares coefficients satisfy

$$
(U^T U+W)a_Q=U^T\mathbf1,\qquad
L_Q(1)=\frac1Q a_Q^T W a_Q.
$$

Thus the sufficient leakage rate is exactly a cofinal bound
$a_Q^T W a_Q=O((\log Q)^A)$. The centered-indicator kernel now has an
analytic formalization, but the complete floor-column representation,
normal-equation coefficient bridge, and this quantitative bound remain
separate obligations. A symbolic pairing estimate must retain the
cross-denominator and unpaired residual terms.

The present work provides exact finite identities, stronger remainder
formulas, and conditional cofinal reductions. It does not establish
an unconditional vanishing product or RH.
