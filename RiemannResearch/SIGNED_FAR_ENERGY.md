# Recovering the separated energy from signed contour jumps

This continues [the sparse sign estimate](SPARSE_SIGN_BAND.md). The original
theorem `sparseSignUpper_of_far` is a conditional implication. Its lower
hypothesis is called `FarLower F B` here. This note gives finite recovery
formulas and sufficient numerical tests for that hypothesis. The estimate
that the signed tests reach $B$ for the actual zeta zeros is open.

Use $D=N(2T)-N(T)$, $L=\log T/(2\pi)$, $T>1$ and a physical cut $h\ge 0$.
All height sums are over distinct occupied ordinates in $(T,2T]$. All pair
sums are ordered with **strict** separation $|x-y|>h$. In the limiting
criterion $h=d/L$ for a fixed $d>0$ chosen before the height threshold.
Write $E$ for the compressed energy, $H$ for the separated squared entries,
and $M$ for the frame remainder. Thus $H+M$ is the desired numerator.

## 1. The two contour readings

[OccupiedWindowFarContour](Analysis/OccupiedWindowFarContour.lean) uses
two real readings at each height.

* The horizontal jump $J_x=S(x+)-S(x-)$ counts every occurrence there.
  Set $o_x=J_x\bmod 2$. In Lean the difference uses the inclusive and
  exclusive horizontal argument, with the proved integer normalization.
* Let $m_x$ be the polynomial minimum for the signed Mellin jumps at
  $k\log 2$, evaluated at mark $1$. The existing
  [atom weight theorem](Analysis/PrimeMellinMarkReadout.lean)
  uses powers through $2J_x$. `contourLine_eq` and `lineFiber_count`
  identify this number with the multiplicity of the critical root at $x$,
  allowing off-line roots at exactly the same height.

Reflection inside the fibre gives $J_x=m_x+2r_x$, so $o_x=m_x\bmod 2$.
Thus $0\le o_x\le m_x$. In particular one odd jump supplies one critical
copy even if several other labels share its ordinate.

When the squared projected entries are functions $G(x,y)$ of the heights,
write
$$
 P_h(w,G)=\sum_{|x-y|>h}w_xw_y G(x,y).
$$
Then `far_eq_heightPairs` gives $H=P_h(m,G)$ exactly.
Put $e=m-o$ and $R_x=\sum_{|x-y|>h}m_y(G(x,y)+G(y,x))$. The identity
$$
 H-P_h(o,G)=\sum_x e_x R_x-P_h(e,G)
$$
retains the correction when both labels were omitted. For $G\ge 0$,
the parity statistic is a lower bound. If $0\le c\le 1$ and the
unprojected kernel is at least $c$ on equal heights, then
`oddPairs_error_sq` proves
$$
 c^2(H-P_h(o,G))^2\le (E-D-H-M)\sum_x m_x R_x^2.
$$
Indeed the original cluster inequality at radius zero bounds
$c^2\sum e_x$ by the near charges. Apply weighted Cauchy–Schwarz to the
first sum above. For the converse direction of `farLower_iff_odd` the
extra assumption is $\sum m_x R_x^2=O(D)$ uniformly in the cut.
The sufficient direction `sparseSignUpper_of_oddFar` needs no row moment.

## 2. Paying for the projection

[SignProjectionCost](Analysis/SignProjectionCost.lean) works with the
finite frame of the earlier note. Let $O=D-\sum m_x$ count off-line
copies, $r\le O/2$ be the removed rank, $b_l$ the upper block diagonal
and $A=\sum_i a_i$ the sum of squared projected lengths. The trace gives
$\sum_l b_l=O+A$. For every real $s$, `variable_completion` proves
$$
 M+\frac{s^2}{2}O
 =2sA+\sum_i a_i^2+\frac{(s+2)^2}{2}(O-2r)
    +\sum_l(b_l-2-s)^2.
$$
Taking $s=\sqrt2$ and using the old energy identity gives
$$
 E=D+H+2(1+\sqrt2)A+\sum_i a_i^2+
 (3+2\sqrt2)(O-2r)+\sum_l(b_l-2-\sqrt2)^2+
 \sum_{i\ne j,\ |x_i-x_j|\le h}g_{ij}.
$$
In particular, if a score $S$ is at most $H+2(1+\sqrt2)A$ and
$E-D-S\le\delta^2 D$, then $A\le\delta D$ and
$H\ge S-2(1+\sqrt2)\delta D$. This uses
$A^2\le D\sum_i a_i^2$ and keeps the square remainder in the derivation.

## 3. Direct lower bounds from the original kernel

[OccupiedWindowFarTest](Analysis/OccupiedWindowFarTest.lean) assumes the
unprojected matrix has entries $k(x_i,x_j)$ and the fitted coordinates
are $v(x_i)$, as for vectors indexed by ordinate. This is `HeightData`.
The projected entry is $k(x,y)-v(x)\cdot v(y)$.

For any real weight $W(x,y)$ and $\kappa\ge0$ suppose the quadratic form
on the odd heights obeys
$$
 \sum_{|x-y|>h} o_xo_y W(x,y) f(x)f(y)\le
 \kappa\sum_x o_x f(x)^2
 \qquad\text{for every real }f.
$$
Write $S=P_h(o,2Wk-W^2)$. Completing the square gives the exact identity
$$
 S=P_h(o,G)-P_h(o,(k-v\cdot v'-W)^2)
    +2\sum_l P_h(o,Wv_l v_l').
$$
Here the prime means evaluation at the second height and
$G=(k-v\cdot v')^2$. The last term is at most $2\kappa A$. Combining
this with the variable completion gives the following finite bounds,
without a total energy estimate. Write $J=\sum o_x$.
$$
 \boxed{\quad
 H+M\ \ge\ S-\tfrac12\kappa^2 O
 \ \ge\ S-\tfrac12\kappa^2(D-J).
 \quad}
$$
The first bound uses marked jumps to measure $O$. The second uses just
the horizontal jumps and the input kernel. The declarations are
`signedScore_le_far` and `horizontalScore_le_far`.

**Explicit test.** Compute
$$
 R_k(x)=\sum_{|x-y|>h}o_y\bigl(|k(x,y)|+|k(y,x)|\bigr).
$$
Use $W=k$ on pairs with both $R_k(x),R_k(y)\le2\kappa$ and $W=0$
elsewhere. Schur's bound follows by applying $2|ab|\le a^2+b^2$ to
each pair. Now $2Wk-W^2=W^2$ pointwise. In particular
`horizontalRows_le_far` gives a lower estimate with no projection data,
test matrix to find or spectral bound to assume. The cutoff can depend
on the observed block.

**Smaller price with an upper bound.** Take $\kappa=1+s$ for $s\ge0$
and use $S'=S-s^2(D-J)/2$. Then the completion gives
$$
 S'+\sum_i a_i^2\le H+M+2A.
$$
Consequently $E-D-S'\ge O+\sum_i a_i^2$ and
$$
 E-D-S'\le\delta^2 D\quad\Longrightarrow\quad
 H+M\ge S'-2\delta D.
$$
This is `adjustedScore_recovery`, specialized to the explicit test by
`clippedEnergy_recovery`. Alternatively, at $\kappa=1+\sqrt2$ the
argument of §2 gives the bound on $H$ with no subtraction from $S$.
These implications are sufficient tests. A fixed upper spectral cutoff
can lose mass in dense clusters, so no assertion of necessity is made.

## 4. What remains to be proved

The precise lower input is that for every $\epsilon>0$ there is a fixed
$d>0$ such that eventually $(H+M)/D\ge B-\epsilon$ at $h=d/L$.
`farLower_of_horizontalRows` transfers the same lower estimate for the
explicit horizontal statistic in §3. With the upper bound
$E/D\le 1+B+o(1)$, even the smaller price in `clippedEnergy` suffices.
Choosing the upper and lower tolerances at most
$\min(\epsilon/2,\epsilon^2/32)$ makes $\delta=\epsilon/4$ work.

For the Fourier frame in the earlier note, $B=C(f)-1$. The published
pair formula there evaluates the full trace. None of the finite
identities here establish that the odd separated pairs recover this
much at a fixed positive scale. The arithmetic lower estimate, the
Lean realization of the Fourier frame and its analytic upper estimate
remain open. Neither density one nor a microscopic spacing law is used
as an input to the finite inequalities.
