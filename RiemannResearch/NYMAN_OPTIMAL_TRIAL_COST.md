# Finite coefficient budgets at the Nyman projection optimum

Write \(\mathcal N\) for the continuous Nyman space in \(L^2(0,1)\), \(p=P_{\mathcal N}1\), and \(B=B(1)>0\) for the normalized Blaschke product at one. The product counts right zeros with their analytic multiplicities. The published Hardy range theorem gives \(C_*=\|p\|^2=B^2\) and \(\mathcal M p(s)=B B(s)/s\). Its boundary continuation has modulus one at every point of the critical line. These assertions allow \(B<1\).

For \(x=\sum c_i g_{a_i}\), \(0<a_i<1\), let \(A=\sum |c_i|\) and \(E(x)=\|1-x\|^2-(1-B^2)=\|p-x\|^2\). The finite trial has symbol \(s\mathcal M x(s)=\zeta(s)\sum c_i(a_i-a_i^s)\). For \(1/2<\sigma=\Re s<1\) the exact squared norm of Mellin evaluation is \(1/(2\sigma-1)\). Thus
\[
 E(x)\ \ge\ \frac{2\sigma-1}{|s|^2}
       \big[B|B(s)|-2A|\zeta(s)|\big]_+^2 .
\]
At a certified critical zero \(\rho\), take \(s=\rho+u\) with \(u>0\). For any fixed budget \(A\le M\), replacing \(A\) by \(M\) gives a common lower estimate for the bracket which tends to \(B\) as \(u\downarrow0\). Choosing one such interior point proves strict separation from the true optimum uniformly over all dictionaries. This includes rational trials with freely chosen numerators at distinct prime denominators.

## A logarithmic obstruction for any finite set of line zeros

Let \(D\) be a fixed finite set of distinct critical-line zeta zeros, \(m_\rho\) their orders. For any sequence of finite trials with \(M=1+A\to\infty\),
\[
 \liminf (\log M) E(x)
 \ \ge\ \frac{B^2}{2}\sum_{\rho\in D}\frac{m_\rho^2}{|\rho|^2}.
\]
The target of this bound is the excess over the true optimum, including when the optimum residual is positive. The extended-real lower limit is `finite_zero_liminf_cost` in [NymanFiniteZeroLogCost.lean](RH/NymanFiniteZeroLogCost.lean). Its strict-threshold form, `finite_zero_log_cost`, also covers sequences whose lower limit is infinite.

Use the isometry \(Uf(v)=e^{-v/2}f(e^{-v})\), \(v>0\). Extend \(h=Up\) by zero to the negative half-line. At \(\rho=1/2+i\gamma\), the Laplace transform \(H(z)=\mathcal M p(z+1/2)\) has analytic continuation across \(i\gamma\), and \(|H(i\gamma)|=B/|\rho|\). For any \(w\in C^\infty_c(\mathbb R)\),
\[
 \int_0^\infty h(v)e^{-i\gamma v}w(v/L)\,dv\ \longrightarrow\ w(0)H(i\gamma).
\]
Indeed, Plancherel and \(e^{-\epsilon v}h\to h\) in \(L^2(0,\infty)\) identify the Fourier transform \(\widehat h\) almost everywhere near \(\gamma\) with the continuous boundary value of \(H\). For the convention \(\widehat f(y)=\int f(v)e^{-iyv}\,dv\), the integral is \((2\pi)^{-1}\int\widehat h(y)L\widehat w(L(\gamma-y))\,dy\). The kernel has integral \(w(0)\), and its \(L^2\)-norm outside any fixed neighborhood of \(\gamma\) tends to zero by Schwartz decay. Continuity gives the asserted local limit.

Choose \(\eta>0\) and a smooth compactly supported real cutoff \(\phi_\eta\), equal to one on \([0,1]\), zero on \([1+\eta,\infty)\), with \(0\le\phi_\eta\le1\). Put \(p_j(t)=\sqrt{2j+1}P_j(2t-1)\), the orthonormal shifted Legendre polynomials. For \(0\le j<m_\rho\), the full moment \(\int_0^\infty Ux(v)e^{-i\gamma v}p_j(v/L)\,dv\) vanishes. Indeed \(\mathcal M x(s)\) has a zero of order at least \(m_\rho\) at \(\rho\), by the finite symbol formula and analytic continuation into \(\Re s>0\) locally at \(\rho\). Differentiation under the integral is justified by \(|Ux(v)|\le A e^{-v/2}\). Multiplying the integrand by \(\phi_\eta(v/L)\) changes this moment by at most \(C_j M e^{-L/2}\) for \(L\ge1\), since \(|p_j(1+t/L)|\le C_j(1+t)^j\). Choose \(L=2\log M+2\log\log M\) eventually. The resulting test integral for \(U(p-x)\) tends to \(p_j(0)H(i\gamma)\).

Test against \(L^{-1/2}e^{i\gamma v}(\phi_\eta p_j)(v/L)\) in half-line \(L^2\). For equal frequencies the Gram block is the identity plus the integral over \([1,1+\eta]\), whose operator norm is \(O_D(\eta)\) for \(0<\eta\le1\). For distinct frequencies the entries tend to zero by the Riemann–Lebesgue lemma after the substitution \(t=v/L\). The squared analysis-operator norm equals the Gram norm. Hence \((1+O_D(\eta))\liminf L E(x)\) is at least \(\sum_{\rho,j}|p_j(0)H(i\gamma)|^2\). Let \(\eta\downarrow0\) and use \(\sum_{j<m}(2j+1)=m^2\) and \(L/\log M\to2\).

The earlier [finite-trial estimate](VOLTERRA_RANGE_AND_TRIAL_MASS.md) bounds the total squared residual. Subtracting the optimum in that estimate alone loses the logarithmic bound when \(B<1\). The boundary tests for the projected target above supply the additional information.

## Formal boundary tests and coefficient budgets

The Lean proof damps on the interior line at real part \(1/L\) in Laplace
coordinates. For a smooth compact window \(w\), Fourier inversion of
\(e^t w(t)\) writes the pairing as an integral of interior values of the
projected transform. These values have modulus at most \(2B\) throughout the
right half-plane. The transformed window is integrable, and continuation at the
chosen ordinate gives \(w(0)H(i\gamma)\) by dominated convergence.
[Boundary-test proof](RH/NymanProjectionBoundaryTests.lean)

One polynomial per ordinate suffices. In degree below \(m\), its value at zero
and its squared integral on the unit interval both equal \(m^2\). The finite
Gram identity retains the cross terms. Distinct frequencies decouple in the
limit. The cutoff equals one through \(L=2\log M+2\log\log M\). Placing this
plateau inside a slightly larger window and taking the plateau fraction to one
recovers the factor \(1/2\).
[Endpoint polynomial](Analysis/NymanEndpointGram.lean) · [Finite Gram estimate](RH/NymanWindowGram.lean)

For the certified first simple zero \(\rho_1\) the threshold is
\(B^2/(2|\rho_1|^2)\). For any fixed finite set of line zeros, write
\(C_D=(B^2/2)\sum_{\rho\in D}m_\rho^2/|\rho|^2\).
If the excess tends to zero, the established mass divergence applies.
Given \(0<c<C_D\), eventually \(E(x)>0\) and
\[
 M\ \ge\ \exp\!\big(c/E(x)\big).
\]
The denominator is the squared distance to the projection.
[First zero, finite sets and optimizing sequences](RH/NymanFiniteZeroLogCost.lean)

## Remaining arithmetic obligation

These lower bounds constrain coefficient growth in any sequence tending to the optimum. They are compatible with either value of the limiting deficit. To prove saturation by rational witnesses, an independently constructed sequence with the one-period errors \(J_Q\to0\) would suffice by the published upper bound \(1-C_*\le 2J_Q\) for \(Q\ge3\). A positive weak-* residual atom remains compatible with compactness alone. The upper estimate for an actual family remains open.
