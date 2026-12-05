# Volterra ranges and rational witness costs

## Laplace tests for the Volterra intersection

In [BurnolVolterraRange.lean](RH/BurnolVolterraRange.lean), define bounded
Laplace evaluation on the actual complex half-line Hilbert space by pairing
against \(k_a(t)=e^{-\bar a t}\) for \(\Re a>0\). The theorem
`laplaceEval_factor` gives the multiplier at every interior point.
`productRange_singleton` proves the converse range test
\(\operatorname{ran} T_a=\ker L_a\). On continuous inputs the causal inverse
has parameter \(-\bar a\). For an eventually vanishing input in the evaluation
kernel, its weighted primitive is eventually zero, so the inverse belongs
to the Hilbert space. Compactly supported continuous approximants can be
corrected by a single fixed evaluation direction to preserve the constraint.

For a list of factors, membership in the product range is equivalent to
orthogonality to every vector \(T_{a_1}\cdots T_{a_{j-1}}k_{a_j}\).
`obstructionVectors_pairwise` proves mutual orthogonality.
`mem_intersectionRange_iff` tests every prefix of the actual zero tower
with repetitions. For distinct parameters, `mem_productRange_iff_distinct`
reduces the tests to ordinary Laplace evaluations. The repeated-parameter
criterion requires no simplicity assumption.

To transfer the multiplicity-weighted projection formula to the Nyman space,
one must connect the transported evaluations to the physical Mellin jets and
prove that the logarithmic Nyman image exhausts the intersection. The latter
is the invariant-subspace step in [Burnol](https://arxiv.org/pdf/math/9910055).
Saturation additionally requires an independent vanishing residual estimate.

## Forward inclusion by exponential polynomials

Here is a paper proof connecting the two verified families of tests. For
a finite list of parameters let \(m_b\) count occurrences of \(b\).
Each transported test vector for that list is a linear combination of
\(t^j e^{-\bar b t}\), with \(0\le j<m_b\). Indeed start from the last
evaluation vector in the corresponding prefix and apply the preceding
factors from right to left. In applying \(T_a\) to a monomial at \(b\),
the convolution term is
\[
 e^{-\bar a t}\int_0^t u^j e^{(\bar a-\bar b)u}\,du .
\]
For \(a=b\) this raises the degree by one, within the increased multiplicity.
For \(a\ne b\) integration by parts gives an exponential at \(b\) times
a polynomial of degree at most \(j\), plus a constant multiple of the
exponential at \(a\). These continuous functions are in the half-line core,
so the integral formula is the actual extended isometry on them.

For \(Ux(t)=e^{-t/2}x(e^{-t})\), substitution shows
\(\langle t^j e^{-\bar b t},Ux\rangle=(-1)^j M_x^{(j)}(1/2+b)\).
Differentiation inside this integral follows by Cauchy–Schwarz with the
square-integrable majorant \(t^j e^{-ct}\) for \(0<c<\Re b\) on a
neighborhood of \(b\). Each pairing vanishes for Nyman inputs when
\(b=\rho-1/2\) and \(j<m_\rho\). Hence \(U\mathcal N\subseteq W\)
by the prefix range tests. The existing projection energies then yield
\[
 B^2-C_* = \|P_W k-P_{U\mathcal N}k\|^2,\qquad k=U1.
\]
This is Pythagoras for nested closed subspaces. For the scalar projection
identity it suffices to show \(P_W k\in U\mathcal N\). Full range equality
would imply this membership. The exponential-polynomial bridge and this
specialization of Pythagoras are pending Lean formalization.

## A coefficient-size obstruction from boundary zeros

This section gives a paper proof. Let \(f=\sum_i c_i g_{a_i}\) be a finite trial with \(0<a_i<1\), \(e=1-f\), \(E=\|e\|_2^2\), and \(M=1+\sum_i |c_i|\). Then \(|e|\le M\). Fix any critical-line zero \(\rho\). The physical generator Mellin identity gives \(\int_0^1 t^{\rho-1}e(t)\,dt=1/\rho\). Splitting at \(e^{-L}\), triangle inequality and Cauchy–Schwarz give, for every \(L>0\),
\[
 |\rho|^{-1}\le 2M e^{-L/2}+\sqrt{L E}.
\]
For \(L=2\log(4M|\rho|)\) this yields \(E\ge 1/(8|\rho|^2\log(4M|\rho|))\). Thus errors tending to zero force unbounded coefficient mass. The estimate also applies using any uniform bound \(M\ge1\) for the residual. It applies to free rational numerators and coprime denominators.

For a fixed finite set \(D\) of distinct critical-line zeros with orders \(m_\rho\), any sequence of trials with \(M\to\infty\) satisfies
\[
 \liminf E\log M \ \ge\ \frac12\sum_{\rho\in D}\frac{m_\rho^2}{|\rho|^2}.
\]
Indeed set \(h(u)=e^{-u/2}e(e^{-u})\) on the positive half-line, so \(\|h\|_2^2=E\). For \(\rho=1/2+i\gamma\) and \(k<m_\rho\), differentiation of the physical Mellin identity gives
\(\int_0^\infty u^k e^{-i\gamma u} h(u)\,du=k!/\rho^{k+1}\).
For each finite trial, differentiation is justified by domination on compact subsets of the open strip by a constant times \(u^k e^{-b u}\) with \(b>0\). The generator derivatives vanish by the zeta factor.

Take \(L=2\log M+2\log\log M\) for large \(M\). Test on \([0,L]\) against the vectors \(L^{-1/2}e^{i\gamma u}p_j(u/L)\), where \(p_j(v)=\sqrt{2j+1}P_j(2v-1)\) are the orthonormal shifted Legendre polynomials, \(0\le j<m_\rho\). Within an ordinate the Gram matrix is the identity. Between distinct ordinates each entry tends to zero by integration by parts on \([0,1]\) at frequency \((\gamma-\gamma')L\). For this fixed finite family its operator norm is at most \(1+o(1)\). The sum of squared inner products is therefore at most \((1+o(1))E\) by the norm of the synthesis operator.

Multiplying each inner product by \(\sqrt L\) gives \(p_j(0)/\rho+o(1)\). Indeed the full polynomial moment has constant term \(p_j(0)/\rho\) and higher terms \(O(1/L)\) by the moment identities. The discarded tail is bounded by \(M e^{-L/2}\int_0^\infty e^{-v/2}|p_j(1+v/L)|\,dv=O_j(1/\log M)\), using polynomial growth and \(L\ge1\). Now \(\sum_{j<m}|p_j(0)|^2=m^2\) and \(L/\log M\to2\), proving the claim. All limits keep the test set fixed. This coefficient-dependent lower bound decays as the allowed mass grows. Constructing trials with vanishing one-period errors still requires an independent upper estimate.

Wolfram checked the scalar cutoff identities \(2M\sqrt{1/(16M^2r^2)}=1/(2r)\) and \(\int_{1/(16M^2r^2)}^1 dt/t=\log(16M^2r^2)\) for \(M,r\ge1\). The proof above uses the elementary identities for \(r=|\rho|\ge1/2\). Burnol’s classical multiplicity lower bound uses a denominator cutoff in the Dirichlet polynomial problem. The parameter in this calculation is the amplitude bound of an individual physical trial. [Background on the denominator cutoff](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/77DAE25DB88A44714D7A7B271A072900/S0008439500024085a.pdf).
