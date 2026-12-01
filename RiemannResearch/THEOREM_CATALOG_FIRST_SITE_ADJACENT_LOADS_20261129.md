# Adjacent residue loads and the first-site projection gain

Let \(P(n)=1/[n(n+1)]\) for \(n\ge1\), \(R=2N+2\), \(e=\mathbf1_{\{1\}}\), and \(u_N=e-h_N\), where \(h_N\) is the canonical dyadic Möbius trial. Then \(u_N\) vanishes through \(N\), and \(\eta_N=\|u_N\|_P/\sqrt{N+1}\). Thus \(|\langle g_d,u_N\rangle_P|\le\eta_N\) for all \(d\), where \(g_d(n)=\{n/d\}\). Christian Noack proposed estimating the adjacent distance and matching multipliers before taking differences.

## Established in Lean

* **Adjacent distance.** In [NormalizedAdjacentResidueHarmonic.lean](RH/NormalizedAdjacentResidueHarmonic.lean), normalizedResidue_adjacent_energy_exact and normalizedResidue_adjacent_energy_bounds give \(H_d-3\le d(d+1)\|g_d-g_{d+1}\|_P^2\le H_d+2\). With raw residues \(r_d(n)=n\bmod d\), the exact identity is
  \[
  d(d+1)\|g_d-g_{d+1}\|^2=\|r_d-r_{d+1}\|^2+\|r_d\|^2/d-\|r_{d+1}\|^2/(d+1).
  \]
  The raw difference energy equals \(H_d-d/(d+1)\) plus its literal first-common-period tail. Both diagonal quotients lie in \([0,2]\).
* **Signed increment.** In [ParetoFirstSiteGramCutoff.lean](RH/ParetoFirstSiteGramCutoff.lean), write \(x_s=P_{V_s}e\), \(q_s=e-x_s\), \(q=e-P_Ve\), and \(z_N=x_{2N+1}-x_{m_N}\). For \(N>0\), firstSiteGram_increment_error_exact gives
  \[
  \langle z_N,u_N\rangle=-\|q_{2N+1}\|^2-\langle x_{m_N},u_N\rangle.
  \]
  For the module's admissible \(K_N\) and \(m_N+1\le K_N\) eventually, its uniform prefix theorem sends the lower pairing to zero. Thus firstSiteGram_increment_error_limit gives \(\langle z_N,u_N\rangle\to-\|q\|^2\). The module supplies the required stretched load bound unconditionally.
* **Physical tail.** firstSiteGram_increment_error_sq_le bounds \(|\langle z_N,u_N\rangle|^2\) by
  \[
  A_N=(N+1)\eta_N^2\sum_{n>N}P(n)|z_N(n)|^2 .
  \]
  The two statements imply \(\liminf A_N\ge\|q\|^4\).

**Conditional research reduction.** riemannHypothesis_of_frequently_small_firstSiteTailGain concludes RH if, for each \(\epsilon>0\), \(A_N<\epsilon\) cofinally. **Open:** establish this for the actual increments, for instance with \(m_N=K_N-1\). Replacing the physical tail by \(\|z_N\|^2\) gives a stronger sufficient hypothesis.

## Paper estimate for the full column energy

The following dyadic Schur argument has not been formalized. It yields an absolute constant \(C\) such that
\[
E_N(K)\le C\bigl(1+(N+1)^2\eta_N^2\bigr)
\]
for all \(N\ge1\) and all \(K\). On the error loads it only uses \(|\mu|\le1\). On the point-source loads it uses the elementary boundedness of \(\sum_{m\le t}\mu(m)/m\).

Set \(K'=\max(K,1)\). For \(K'\ge R\) the energy vanishes. Otherwise let \(I_j=\{m\ge1:K'<jm\le R\}\), \(\ell_d=\langle g_d,h_N\rangle\), and \(B_j=\sum_{m\in I_j}\mu(m)\ell_{jm}\). Then \(E_N(K)=\sum_{j=1}^Rj(j+1)|B_j-B_{j+1}|^2\), including \(B_{R+1}=0\). The exact column difference is
\[
\sum_{m\in I_j\cap I_{j+1}}\mu(m)(\ell_{jm}-\ell_{(j+1)m})
+\sum_{m\in I_j\setminus I_{j+1}}\mu(m)\ell_{jm}
-\sum_{m\in I_{j+1}\setminus I_j}\mu(m)\ell_{(j+1)m}.
\]
Split \(\ell_d=1/(2d)-\langle g_d,u_N\rangle\).

### Moving boundaries

At either boundary \(H=K'\) or \(R\) the number of possible crossings is at most \(c_H(j)=\lfloor H/j\rfloor-\lfloor H/(j+1)\rfloor\). One has \(\sum_j j^2 c_H(j)^2\ll H^2\). For \(j\le\sqrt H\), \(c_H(j)\le 2H/j^2\). For \(j>\sqrt H\), each nonempty bin contains a single \(m\) with \(j=\lfloor H/m\rfloor\), so the squared weights sum to at most \(H^2\sum_m m^{-2}\). Since \(j(j+1)\le2j^2\), the error contribution from both boundaries is \(O(R^2\eta_N^2)\).

For the point source, either conductor at a crossing is greater than \(H/2\), giving boundary energy \(O(1)\). For matched multipliers its weighted row \(j(B_j-B_{j+1})\) is bounded by \(C/(j+1)\). Indeed, the intersection is an interval of multipliers, and every partial sum of \(\mu(m)/m\) has absolute value at most 2. For integers \(t\ge1\) this follows by dividing \(\sum_{m\le t}\mu(m)\lfloor t/m\rfloor=1\) by \(t\) and bounding the fractional parts. Summing over rows gives total point-source energy \(O(1)\).

### Matched error loads

Group \(j\) in dyadic intervals \([J,2J)\) starting at 1 and the physical tail in \([X,2X)\) starting at \(X=N+1=R/2\). For fixed \(J,X,m\), put \(D_{jm}(n)=g_{jm}(n)-g_{(j+1)m}(n)\). Only \(m\le R/J\) occurs. The row mask \(m\in I_j\cap I_{j+1}\) may be inserted in each absolute bound.

Writing \(s=n/[mj(j+1)]\), the exact difference is
\[
D_{jm}(n)=s-\sum_{k\ge1}\mathbf1_{[kjm,k(j+1)m)}(n).
\]
Also \(|D_{jm}|\le1\). For fixed \(j\), all jump intervals meeting the physical block have \(k\le2X/(jm)\) and integer lengths \(km\). Their total length, counting overlaps, is \(O(X^2/(mJ^2))\). The sum of the drifts over the block satisfies the same bound. Since \(P(n)\le X^{-2}\), the absolute row sum for the kernel \(jD_{jm}(n)\) with input measure \(P\) is at most
\[
C(J/X)\min(1,X/(mJ^2)).
\]
For fixed \(n\), summing the jump counts over \(J\le j<2J\) telescopes the floors, giving at most \(\lfloor n/(Jm)\rfloor\). The drifts sum to at most \(n/(Jm)\) also. Using the bound by one for each difference gives the absolute column sum at most
\[
C J^2\min(1,X/(mJ^2)).
\]
The weighted Schur test therefore bounds the block operator from \(\ell^2(P)\) to ordinary \(\ell^2\) on row indices by
\[
C\frac{J^{3/2}}{\sqrt X}\min(1,X/(mJ^2)).
\]

Sum these norms over \(m\le R/J\), with \(y=X/(RJ)\). For \(y\ge1\) use the bound by one in the minimum. For \(y<1\), split the multiplier sum at \(X/J^2\) and sum the reciprocal tail. The block norm is at most \(C\sqrt R\,F(y)\), where
\[
F(y)=
\begin{cases}
\sqrt y\,(1+\log(1/y)),&0<y\le1,\\
y^{-1/2},&y>1 .
\end{cases}
\]
This bound includes \(X/J^2<1\), since the reciprocal sum then starts at 1. On these grids \(y=2^{b-a-1}\) with \(J=2^a\), \(X=(R/2)2^b\), and \(\sum_{k\in\mathbb Z}F(2^k)<\infty\). The matrix of block norms thus has every row sum and every column sum \(O(\sqrt R)\). A second Schur test gives matched operator norm \(O(\sqrt R)\), uniformly in \(K\). Its squared contribution on \(u_N\) is \(O(R\|u_N\|_P^2)=O(R^2\eta_N^2)\). Applying the triangle inequality to the matched part, the two boundaries and the point source proves the stated energy estimate. Finite physical truncations followed by \(\ell^2(P)\) convergence justify use of the infinite tail.

The full-column product would therefore suffice along a subsequence where \(\|z_N\|^2(1+N^2\eta_N^2)\to0\). The direct signed increment criterion has the smaller multiplier \((N+1)\eta_N^2\) and retains only the physical tail of \(z_N\).

## December 1: an exact finite identity for the moving boundaries

**Status: written proof, not a new Lean-verified result.** This arithmetic
provider strengthens the moving-boundary paragraph above with an explicit
constant and retains its exact remainder. Source: the current adjacent-load
agenda and the finite telescoping derivation below. The source inspected was
main at 247fad3972b7ff258cc4c2a28626b4bc1e8327cc.
It is separate from the November 24 balanced two-prime certificate obstruction.

### Floor-bin energy with its complete remainder

For every integer H >= 1, put, for 1 <= j <= H,
q_j = floor(H/j), c_j = q_j-q_(j+1), w_j=j(j+1), and
delta_j = frac(H/(j+1))-frac(H/j). Floors in these definitions are ordinary
real floors, equivalently nonnegative integer division. Put
A_H = sum_(j=1)^H w_j c_j^2 and r_k = H-k floor(H/k).

Then the exact identity is
$$
3H^2-A_H
=2\sum_{k=1}^H r_k+
 \sum_{j=1}^H j(j+1)c_j(1-\delta_j).
$$
Every term on the right is nonnegative. Consequently
$$
\sum_{j=1}^H j(j+1)
 \left(\left\lfloor\frac Hj\right\rfloor-
       \left\lfloor\frac H{j+1}\right\rfloor\right)^2
\le 3H^2.
$$
For H=0 both empty sums vanish, so the bound extends to every H >= 0.

**Proof.** The exact floor decomposition gives
c_j=H/[j(j+1)]+delta_j. Since q_(H+1)=0, finite telescoping gives
sum_j c_j=H and
$$
\sum_{j=1}^H w_jc_j
=\sum_{j=1}^H(w_j-w_{j-1})q_j
=2\sum_{j=1}^H j q_j,\qquad w_0=0.
$$
Thus, retaining the signed fractional-part term,
$$
A_H=H^2+\sum_{j=1}^H w_jc_j\delta_j
=H^2+2\sum_{j=1}^H j q_j
 -\sum_{j=1}^H w_jc_j(1-\delta_j).
$$
Substitute j q_j=H-r_j. This proves the identity.
Here c_j >= 0, r_j >= 0, and -1 < delta_j < 1. No signed
fractional-part term has been asserted to vanish. All sums are finite.

### Both moving boundaries, uniformly in the conductor cutoff

Use precisely the notation in the paper estimate above. Let N >= 1,
R=2N+2, K'=max(K,1)<R, and
I_j={m >= 1: K'<jm<=R}. Set ell_d=1/(2d)-epsilon_d, where
epsilon_d=<g_d,u_N>_P and |epsilon_d|<=eta_N. Extend all row
loads by zero at row R+1.

Define the signed unmatched contribution
$$
U_j=\sum_{m\in I_j\setminus I_{j+1}}\mu(m)\ell_{jm}
-\sum_{m\in I_{j+1}\setminus I_j}\mu(m)\ell_{(j+1)m}.
$$
No sign of a Mobius summand is assumed. A multiplier in the first
difference crosses R, and one in the second crosses K'. Every crossing
at a boundary H satisfies jm<=H<(j+1)m; its count is c_H(j).
The conductor of the surviving load is greater than H/2. Hence the
point-source load 1/(2d) has size at most 1/H at that boundary.

The new floor-bin bound gives, in the row norm with weight j(j+1),
a point-source boundary norm at most sqrt(3), and an error boundary
norm at most sqrt(3) H eta_N. Row masks caused by the other endpoint
only remove crossings and do not change either absolute bound.
Adding both boundaries therefore proves
$$
\left(\sum_{j=1}^R j(j+1)|U_j|^2\right)^{1/2}
\le 2\sqrt3+\sqrt3(K'+R)\eta_N
\le2\sqrt3(1+R\eta_N).
$$
In particular the complete unmatched-boundary energy obeys
$$
E_U:=\sum_{j=1}^Rj(j+1)|U_j|^2
\le24(1+R^2\eta_N^2).
$$
The constant is independent of N, K, and the signs of the Mobius
coefficients; only |mu(m)|<=1 is used. If K'>=R all loads vanish.
The same reasoning applies to any coefficient sequence bounded by one.

### Signed assembly and the remaining analytic provider

Write M_j for the matched-multiplier sum in the exact column difference.
Before estimating anything, retain
$$
E_N(K)=\sum_j w_j(M_j+U_j)^2
=E_M+2\sum_j w_j M_jU_j+E_U.
$$
The signed cross term has not been dropped. Cauchy--Schwarz yields
E_N(K) <= 2 E_M + 48(1+R^2 eta_N^2).
Thus the moving-boundary component of the paper estimate has a direct
finite proof without a dyadic decomposition, harmonic-series estimate,
prime-density premise, or approximation assumption. The matched-load
Schur estimate still needs formalization; the above does not verify it.

The exact project consumer is
OrdinateCosine.firstSiteResidual_zero_of_columnEnergy_product in
RH/ParetoFirstSiteGramCutoff.lean. For an admissible stretched cutoff K_N,
it requires
$$
\|P_{V_{2N+1}}e-P_{V_{m_N}}e\|_P^2 E_N(K_N)\longrightarrow0,
\qquad m_N+1\le K_N\quad\hbox{eventually}.
$$
For m_N=K_N-1 both projections converge strongly, but this supplies
no rate relative to the growing factor R^2 eta_N^2. Even the full paper
upper bound on E_N(K) would not alone discharge this product hypothesis.
The smaller physical-tail criterion in the same module also remains open.
The source's exact signed limit is -||q||^2, not zero.

**Circularity audit.** The arithmetic identity and boundary estimate assume
neither RH, Q_N -> 1, residual vanishing, approximation, nor a coefficient
limit. The bound on epsilon_d is the explicit load bound from the actual
trial, not the desired product estimate. The unproved product cannot be
inserted as if it followed from strong convergence. The new proof uses
only finite sums: no infinite sum/limit exchange occurs. The Pareto inner
products defining the loads remain complete infinite-norm quantities.

**Best next step.** Formalize the finite floor-bin identity and use its
uniform boundary bound to assemble the actual matched-load Schur estimate.
After that, a quantitative estimate on the *actual* projection increments,
coupled to the trial energy, is still necessary to force the product to zero.
No new Lean declarations or numerical experiments are claimed in this note.
