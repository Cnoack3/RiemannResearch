# Hilbert–Pólya: Pareto–Mellin operators, exact spectral targets, and Lean

Research synthesis dated December 8, 2026. Prepared for a stand-alone chat, with a companion source record in the repository.

## Scope and mathematical status

The existing inverse-Gram construction supplies genuine orthogonal projections and finite determinantal processes. The symmetric-cutoff Mellin calculation supplies a concrete essentially self-adjoint Jacobi operator. These are substantial constructions, but their spectra have been computed: the projections have only eigenvalues zero and one, and the Jacobi operator has purely continuous spectrum on the real line. Neither supplies the required discrete zero spectrum.

The new work isolates exact arithmetic targets and proves additional supporting lemmas. All six new Lean modules are free of placeholder proofs and project-local axioms. Formal acceptance is determined by the retained Bazel/BuildBuddy jobs and the final managed checkpoint, not by this narrative. Paper arguments and unproved arithmetic inputs are identified below.

This project does not import an external theorem asserting RH. For current historical context, the [Clay Mathematics Institute's December 4, 2026 statement](https://www.claymath.org/news/millennium-prize-problems-update/) acknowledges the November 20 announcement of a formally verified RH proof and says that evaluation and human understanding remain ongoing. No part of that announced proof is used here. The question addressed here is an independent arithmetic spectral construction.

The existing conditional formal endpoints are:

- [Symmetry and coverage of all transformed zeros](HilbertPolyaZeroTransfer.lean).
- [Positive spectral product representation](HilbertPolyaPositiveProduct.lean).
- [Moving finite spectra and their required limit](HilbertPolyaMovingSpectralLimit.lean).
- [Projection and bounded-operator obstructions](HilbertPolyaProjectionObstruction.lean).

Symmetry on a domain is enough to make every eigenvalue with a nonzero eigenvector real: compare the two inner products in the eigenvalue equation. Self-adjointness is stronger and supplies the spectral theorem, resolvents, and unitary dynamics. Neither property proves that every transformed zeta zero has such an eigenvector; the coverage or determinant identity is an independent arithmetic assertion.

## The Hilbert–Pólya spectral target

Write the completed zeta function and its critical-line parametrization as

$$
\xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s),
\qquad \Xi(z)=\xi(\tfrac12+iz).
$$

The function $\Xi$ is entire of order one, even, and real on the real axis. Its value at zero is positive. Indeed, the alternating eta series has $\eta(1/2)>0$, so $\zeta(1/2)=\eta(1/2)/(1-\sqrt2)<0$. Each nontrivial zero $\rho=\beta+i\gamma$ corresponds, with its analytic multiplicity, to a zero of $\Xi$ at

$$
z_\rho=\frac{\rho-1/2}{i}=\gamma-i(\beta-1/2).
$$

Thus RH says precisely that every $z_\rho$ is real. An operator having the ordinates $\gamma$ as its eigenvalues would retain only the real parts of these transformed zeros. A spectral proof requires an identity involving $\Xi$ itself or an equivalent theorem that covers every $z_\rho$. [NIST DLMF, §25.4](https://dlmf.nist.gov/25.4) and [§25.10](https://dlmf.nist.gov/25.10).

### A positive operator and its determinant

Let $H$ be a densely defined self-adjoint operator on a complex Hilbert space, with $H\ge aI$ for some $a>0$ and compact inverse. Write $\lambda_j>0$ for its eigenvalues, repeated according to eigenspace dimension, and $N_H(t)=\#\{j:\lambda_j\le t\}$. Assume $N_H(t)=O(t\log t)$ at infinity. Tonelli's theorem, applied to $\lambda_j^{-2}=2\int_{\lambda_j}^\infty t^{-3}\,dt$, gives

$$
\sum_j\lambda_j^{-2}=2\int_0^\infty N_H(t)t^{-3}\,dt<\infty.
$$

The gap $a$ controls the lower endpoint. The counting bound controls the upper endpoint. Consequently $H^{-2}$ is positive and trace class, and its Fredholm determinant is the locally uniformly convergent product

$$
D_H(z)=\det(I-z^2H^{-2})=\prod_j(1-z^2/\lambda_j^2).
$$

This even entire function satisfies $D_H(0)=1$. Its zeros at $\pm\lambda_j$ have the corresponding eigenvalue multiplicities, since the other factors have a nonvanishing product near each such point. The spectral target is $D_H(z)=\Xi(z)/\Xi(0)$ for every complex $z$. It would imply RH and identify all multiplicities. Multiple eigenvalues are allowed. Conversely, under RH the diagonal operator formed from the positive zero ordinates gives this product by Hadamard factorization and the zeta zero-counting estimate. That converse illustrates why a proof must construct or characterize the spectrum independently of the assumed zero locations. [Bornemann, §3, equations (3.1)–(3.3)](https://arxiv.org/pdf/0804.2543).

The positive operator encodes one member of each sign pair. If a formulation requires an operator whose eigenvalues include both signs, use the self-adjoint direct sum $H\oplus(-H)$ on the domain $\mathcal D(H)\oplus\mathcal D(H)$. It then has precisely the signed spectrum appearing in the target. The squared inverse in the determinant is taken for the positive operator. Applying the same squared-inverse formula to the signed direct sum would count every eigenvalue twice. The distinction matters when one compares vanishing orders, even if one only wants a zero-location consequence in the end.

### A real-interval trace identity suffices

For any nonempty open interval $J\subset(1/2,\infty)$, the entire determinant target is equivalent to the following identity for every $y\in J$:

$$
\operatorname{tr}(H^2+y^2I)^{-1}
=\sum_j\frac{1}{\lambda_j^2+y^2}
=\frac{1}{2y}\frac{\xi'}{\xi}\bigl(\tfrac12+y\bigr).
\tag{1}
$$

To prove this, $D_H(iy)=\prod_j(1+y^2/\lambda_j^2)>0$. On compact real intervals the logarithms and their first derivatives are uniformly summable by comparison with $\sum_j\lambda_j^{-2}$. Hence the logarithmic derivative with respect to $y$ is $2y\sum_j(\lambda_j^2+y^2)^{-1}$. The functional equation gives $\Xi(iy)=\xi(1/2+y)$, which is positive for $y>1/2$. If (1) holds, integration makes $D_H(iy)/\Xi(iy)$ constant on $J$. The identity theorem extends this proportionality to the entire plane. Evaluation at zero fixes the constant to $1/\Xi(0)$, even when the chosen interval lies far from zero. Conversely the normalized determinant identity can be differentiated on $J$ to recover (1).

In this interval the arithmetic side admits an absolutely convergent prime-power expression. For $\sigma=1/2+y>1$, $\psi=\Gamma'/\Gamma$, and the von Mangoldt function $\Lambda$,

$$
\frac{1}{2y}\frac{\xi'}{\xi}(\sigma)
=\frac{1}{2y}\left[
 \frac1\sigma+\frac1{\sigma-1}-\tfrac12\log\pi
 +\tfrac12\psi(\sigma/2)-\sum_{n\ge2}\frac{\Lambda(n)}{n^\sigma}
\right].
\tag{2}
$$

The sign of the prime sum follows by logarithmically differentiating the Euler product in its half-plane of absolute convergence. Equation (2) gives a target computable without zeta zeros. The arithmetic obligation is to prove that the trace of a specified operator equals this expression throughout one interval. [NIST DLMF, §25.2](https://dlmf.nist.gov/25.2).

There is an explicit error bound on the operator side. If $N_H(t)\le Ct\log t$ for $t\ge R\ge e$, then

$$
\sum_{\lambda_j>R}\lambda_j^{-2}
\le 2C\frac{1+\log R}{R}.
$$

The same bound controls the omitted resolvent trace for all real $y$. For $|z|\le B$ and $R>\sqrt2 B$, the logarithm of the tail product chosen to vanish at $z=0$ has modulus at most $4CB^2(1+\log R)/R$. Indeed each omitted factor has $|z^2/\lambda_j^2|<1/2$, where $|\log(1-u)|\le2|u|$. This formulation remains valid at zeros of the retained finite product. It quantifies truncation of the proposed spectrum. A comparison with the arithmetic side still needs its own proof.

### A criterion from the central Taylor coefficients

Define $G(w)=\Xi(i\sqrt w)/\Xi(0)$ through the even power series for $\Xi$, so the definition is single-valued and entire. We have $G(0)=1$ and $G(-z^2)=\Xi(z)/\Xi(0)$. Define real numbers $m_n$ by the germ

$$
\frac{G'(w)}{G(w)}=\sum_{n\ge0}(-1)^n m_n w^n.
$$

**Criterion.** RH is equivalent to positive semidefiniteness, for every integer $d\ge0$, of both Hankel matrices
$$
(m_{i+j})_{0\le i,j\le d},
\qquad (m_{i+j+1})_{0\le i,j\le d}.
\tag{3}
$$

Under RH, $G$ has zeros at $-\gamma^2$ for positive zero ordinates $\gamma$. Its order is at most $1/2$, since the maximum modulus on $|w|=r$ is the maximum modulus of $\Xi$ on $|z|=\sqrt r$ divided by $\Xi(0)$. Its normalized Hadamard product is therefore $\prod_{\gamma>0}(1+w/\gamma^2)$, with multiplicities. Logarithmic differentiation gives $m_n=\sum_{\gamma>0}\gamma^{-2n-2}$. These are the moments of the finite positive measure $\mu=\sum_{\gamma>0}\gamma^{-2}\delta_{\gamma^{-2}}$. Integrating $p(t)^2$ and $t p(t)^2$ proves (3).

Conversely, Stieltjes' theorem applied to (3) gives a positive measure $\mu$ on $[0,\infty)$ with all moments $m_n$, including its total mass $m_0$. Choose $r>0$ inside a zero-free disk for $G$ about zero. Cauchy's estimate gives $|m_n|\le C_r r^{-n}$. For $b>1/r$, positivity gives $\mu([b,\infty))\le b^{-n}m_n\to0$. Hence $\mu$ has compact support in $[0,1/r]$. [Schmüdgen, *Ten Lectures on the Moment Problem*, Theorem 1.15(i), (iii)](https://arxiv.org/pdf/2008.12698#page=15).

On the connected slit plane $\Omega=\mathbb C\setminus(-\infty,0]$, the function $h(w)=\int(1+tw)^{-1}\,d\mu(t)$ is holomorphic. Compactness of the support bounds the denominators away from zero on each compact subset of $\Omega$. The geometric series shows $h=G'/G$ for $|w|<r$ in $\Omega$. The holomorphic identity $G'-hG=0$ now extends throughout $\Omega$. A zero there of order $k\ge1$ would give $G'$ vanishing order $k-1$, whereas $hG$ vanishes to order at least $k$. Thus all zeros of $G$ are strictly negative. The relation $G(-z^2)=\Xi(z)/\Xi(0)$ forces every zero of $\Xi$ to be real.

An atom of $\mu$ at zero merely adds a constant to $h$, so it does not affect the argument. For this particular function, Stirling's formula gives $h(x)=(\xi'/\xi)(1/2+\sqrt{x})/(2\sqrt{x})\to0$ as $x\to\infty$. Dominated convergence then gives $\mu(\{0\})=0$. Multiplicity is separate from this positivity test: a repeated zeta zero repeats the corresponding moment weight, while a cyclic scalar multiplication operator has just one eigendirection per distinct atom. Realizing the full trace with multiplicities requires the corresponding eigenspace dimensions.

There is also an exact test for matching an already specified candidate. Given its positive eigenvalues, form the finite measure with an atom of mass $\lambda_j^{-2}$ at each $\lambda_j^{-2}$, summed over all occurrences. Its compact support and finite total mass follow from the spectral gap and the trace bound above. If every moment of this measure equals the corresponding arithmetic $m_n$, its transform agrees near zero with the Taylor series of $G'/G$. Integrating there and applying the identity theorem gives the normalized determinant identity for that particular operator. Checking the signs in (3) and checking equality of moments to a candidate spectrum answer different questions. The former localizes the zeros if all inequalities hold. The latter identifies which operator has exactly those zeros with their analytic multiplicities.

### Formal status

A combined Lean check covered finite atomic Hankel positivity, preservation of each finite Hankel inequality under pointwise moment convergence, and a generic entire-function rigidity result from logarithmic derivative agreement. These lemmas support the transfers above. The trace-class construction for a concrete candidate, its comparison with the prime expression (2), and the Stieltjes representation and continuation for this particular $G$ are presented here as paper mathematics. Establishing (3) for the actual central Taylor coefficients at *every* order, or proving (1) for an independently constructed $H$, remains the substantive arithmetic problem.

## The Pareto–Mellin projection and the regularized Jacobi operator

### The original Mellin transform

Work in the complex Hilbert space
\[
 H=\ell^2\!\left(\mathbb N_{\ge1},\frac1{n(n+1)}\right),
 \qquad
 \langle f,g\rangle_H=\sum_{n\ge1}\frac{\overline{f(n)}g(n)}{n(n+1)} .
\]
For \(y\ge0\) put \((Jf)(y)=e^{-y/2}f(\lfloor e^y\rfloor)\), and set it to zero for \(y<0\). Integrating \(e^{-y}\) over \([\log n,\log(n+1))\) gives \(1/[n(n+1)]\). Thus \(J\) is an isometry. With Fourier phase \(e^{-ity}\), Plancherel makes \(U=\mathcal FJ\) an isometry into \(L^2(\mathbb R,dt/(2\pi))\). For bounded \(f\), substitution \(x=e^y\) gives the absolutely convergent integral
\[
 (Uf)(t)=\int_1^\infty f(\lfloor x\rfloor)x^{-3/2-it}\,dx.
\]
For general \(f\in H\) use the Plancherel extension.

Let \(g_d(n)=(n\bmod d)/d\) for \(d\ge2\). Its staircase is \(\lfloor x\rfloor/d-\lfloor x/d\rfloor\). Termwise integration of the jumps for \(\Re s>1\), followed by analytic continuation of the bounded staircase integral to \(\Re s>0\), gives
\[
 (Ug_d)(t)=\frac{\zeta(s_t)}{s_t}(d^{-1}-d^{-s_t}),\qquad s_t=\tfrac12+it.
\]
For the ambient self-adjoint multiplication operator \(M_t\), the spectral measure of \(Ug_d\) is therefore \(|\zeta(s_t)/s_t|^2|d^{-1}-d^{-s_t}|^2dt/(2\pi)\). Its total mass is \(\|g_d\|_H^2\). A critical-line zero makes this continuous density vanish at its ordinate. [Arithmetic Mellin kernel](MellinFrequencyKernel.lean)

### Why two natural operators have different limitations

Let \(F\) synthesize the independent transformed features \(Ug_2,\ldots,Ug_N\), and write \(\Phi(t)\) for their row vector. The matrix \(G=F^*F\) has entries \(\int\overline{\Phi_i(t)}\Phi_j(t)\,dt/(2\pi)\). The inverse-Gram construction gives
\[
 P=FG^{-1}F^*,\qquad K(t,u)=\Phi(t)G^{-1}\Phi(u)^*.
\]
Indeed \(P^*=P\), \(P^2=P\), and \(PF=F\). This bounded orthogonal projection defines a rank-\((N-1)\) determinantal process. Its eigenvalues belong to \(\{0,1\}\). At a critical-line zero every feature vanishes, so an entire row of the continuous kernel vanishes. Neither fact identifies the sampled frequencies with zeta-zero eigenvalues. [Finite projection law and trace](MellinProjectionDPP.lean)

The alternative expression \(U^*M_tU\) encounters a domain obstruction. For nonzero \(f\), choose its least nonzero site \(n_0\). At \(a=\log n_0\), \(q=Jf\) vanishes just to the left and has a nonzero right limit. Its half-order Sobolev energy consequently dominates a positive multiple of \(\int_0^\epsilon\int_0^\epsilon(u+v)^{-2}\,du\,dv=\infty\). Translation, Plancherel, and Tonelli give
\[
 \int_{\mathbb R}|t|\,|Uf(t)|^2\frac{dt}{2\pi}
 =\frac1{2\pi}\iint_{\mathbb R^2}\frac{|q(u)-q(v)|^2}{|u-v|^2}\,du\,dv .
\]
Hence \(UH\cap D(|M_t|^{1/2})=\{0\}\), and the ordinary composition also has domain \(\{0\}\). This has a probabilistic consequence even at finite rank. If the orbitals of a nonzero projection DPP are \(Uf_j\), its mean particle density is the sum of their squared moduli relative to \(dt/(2\pi)\). Integrating against \(|t|\) gives infinite expected absolute sum of particle locations, although the number of particles is finite almost surely. A symmetric cutoff can still give a finite signed form when the two tails cancel. The ordinary-domain obstruction has a Lean formalization. The stronger half-order assertion here uses the paper proof. [Ordinary-domain theorem](ParetoMellinLogFourierDomain.lean) · [Half-order argument and cutoff calculation](MellinJacobiOperator20260928.md)

### Symmetric cutoff and its spectral resolution

On finitely supported physical vectors, take the symmetric-cutoff limit of \(\int_{-T}^T t\,\overline{Uf(t)}Ug(t)\,dt/(2\pi)\). In the unit site basis \(e_n=\sqrt{n(n+1)}\mathbf1_{\{n\}}\),
\[
 Ue_n(t)=\frac{\sqrt{n+1}\,e^{-it\log n}-\sqrt n\,e^{-it\log(n+1)}}{1/2+it}.
\]
The scalar cutoff integral for \(te^{-itd}/(t^2+1/4)\) equals \(-\tfrac i2\operatorname{sgn}(d)e^{-|d|/2}\) in the limit, and equals zero at \(d=0\). Substitution cancels the entries for disjoint, nonadjacent sites and leaves upper adjacent entry \(-i\sqrt{n(n+2)}/2\). The diagonal vanishes by oddness. In the phased basis \(b_n=i^{n-1}e_n\), the Jacobi matrix has zero diagonal and positive off-diagonal \(a_n=\sqrt{n(n+2)}/2\). Since \(a_n\le(n+1)/2\), the Carleman sum \(\sum 1/a_n\) diverges. The finite-support operator is essentially self-adjoint. Denote its closure in \(H\) by \(B\). [Simon, Corollary 4.5 and Theorem 2](https://arxiv.org/pdf/math-ph/9906008)

One can check essential self-adjointness directly at the two deficiency parameters \(z=\pm i\). Let \(x\) be a square-summable solution of the adjoint recurrence at \(z\). Multiply its \(n\)-th equation by \(\overline{x_n}\), take imaginary parts and sum up to site \(N\). The interior adjacent terms cancel, leaving
\[
 a_N\Im(\overline{x_N}x_{N+1})
       =\Im(z)\sum_{n=1}^N|x_n|^2.
\]
For a nonzero solution the absolute value on the right eventually exceeds a fixed positive constant \(c\). Then \(|x_N|^2+|x_{N+1}|^2\ge 2c/a_N\). Summing contradicts square summability. Both deficiency spaces therefore vanish, so a different boundary condition at infinity cannot change this realization into a discrete-spectrum operator.

The normalized Meixner–Pollaczek polynomials
\[
 p_k(t)=\sqrt{\frac2{(k+1)(k+2)}}P_k^{(3/2)}(t;\pi/2)
\]
obey this recurrence with \(k=n-1\). Their orthogonality measure is
\[
 d\nu(t)=\frac2\pi|\Gamma(3/2+it)|^2dt
       =2(t^2+1/4)\operatorname{sech}(\pi t)\,dt.
\]
They are complete: if \(h\in L^2(\nu)\) is orthogonal to every polynomial, the Fourier transform of \(h\,d\nu\) is holomorphic on \(|\Im z|<\pi/2\) by exponential decay and Cauchy–Schwarz. Every derivative at zero vanishes, so Fourier uniqueness gives \(h=0\). Thus \(Wb_n=p_{n-1}\) defines a unitary map. Essential self-adjointness identifies \(WBW^{-1}\) with multiplication by \(t\) on its maximal domain in \(L^2(\nu)\). The density is strictly positive on \(\mathbb R\), so the spectrum is purely absolutely continuous of multiplicity one on the whole line. In particular, \(B\) has no eigenvalues. This diagonalization by \(W\) and the self-adjoint closure are paper results. The original Mellin map \(U\) has the domain obstruction above. [NIST weight and squared norms](https://dlmf.nist.gov/18.19#E8) · [NIST recurrence](https://dlmf.nist.gov/18.22#E8)

### Maximal domain and the arithmetic vectors

Testing the adjoint on the site vectors gives the maximal domain of the formal expression
\[
 (Bf)(n)=\tfrac i2\big((n+1)f(n-1)-nf(n+1)\big),\qquad f(0)=0 .
\]
Conversely, if this expression lies in \(H\), summation against any finite-support vector gives the adjoint identity. Essential self-adjointness therefore identifies this maximal domain with \(D(B)\). For every \(f\in H\),
\[
 f\in D(B)\quad\Longleftrightarrow\quad
 \sum_{n\ge1}|f(n+2)-f(n)|^2<\infty.
\]
To see this, write \(2Bf(n)/i=f(n-1)+n(f(n-1)-f(n+1))\) for \(n\ge2\). The shifted first term belongs to \(H\), since its shifted weight decreases. The squared norm of the second term is the sum of \(|f(n-1)-f(n+1)|^2\) weighted by \(n/(n+1)\in[2/3,1]\). The first site contributes one finite term. A periodic sequence thus lies in the domain exactly when it is two-periodic. A two-periodic tail also suffices. The coordinate expression preserves such tails, because its value there reduces to \(if(n-1)/2\). In particular, \(\mathbf1\) and \(g_2\) belong to all power domains.

Let \(\delta_1=\mathbf1_{\{1\}}\) be the raw first-site indicator, so \(e_1=\sqrt2\delta_1\). At the first site \(B\mathbf1=-i/2\), while at every later site it equals \(i/2\). For \(g_2\) the value is zero on odd sites and \(i/4\) on even sites. Hence
\[
 B\mathbf1=\tfrac i2\mathbf1-i\delta_1,\qquad Bg_2=\tfrac i4\mathbf1-\tfrac i2g_2,
 \qquad (I+4B^2)g_2=\delta_1.
\]
The last equality follows by applying \(B\) to the middle one and substituting both first-order identities. Consequently \(g_2=(I+4B^2)^{-1}\delta_1\). It is polynomially cyclic: its polynomial orbit spans \(\delta_1\), and the recurrence with every \(a_n>0\) then generates all finite-site vectors. Since \(We_1=1\),
\[
 Wg_2(t)=\frac1{\sqrt2(1+4t^2)},\qquad
 W\mathbf1(t)=(2-4it)Wg_2(t)=\frac{\sqrt2}{1+2it}.
\]
Multiplication of their squared moduli by \(d\nu\) gives the respective spectral measures of \(B\):
\[
 d\mu_{g_2}(t)=\frac{dt}{4(1+4t^2)\cosh(\pi t)},\qquad
 d\mu_{\mathbf1}(t)=\operatorname{sech}(\pi t)\,dt.
\]

Finally, let \(P_N\) project in the physical space onto \(V_N=\operatorname{span}_{\mathbb C}\{g_2,\ldots,g_N\}\), \(N\ge2\). Each element has the even period \(L=\operatorname{lcm}(2,\ldots,N)\) and vanishes at \(L\). A two-periodic member vanishes at all even sites and takes one common value at odd sites. Thus \(V_N\cap D(B)=\mathbb Cg_2\). Applying \(I-P_N\) to the formula for \(Bg_2\) gives the exact defect
\[
 \|(I-P_N)Bg_2\|^2=\tfrac1{16}D_N,\qquad D_N=\|(I-P_N)\mathbf1\|^2 .
\]
At every fixed stage \(D_N\ge1/[L(L+1)]\), since every approximant takes value zero at the single physical site \(L\). The lower bound itself tends to zero and gives no decision about the limiting approximation error. There is also a finite-stage operator obstruction. The domain of the literal compression \(P_NBP_N\) consists of the vectors whose projections lie in \(D(B)\), hence equals \(V_N^\perp\oplus\mathbb Cg_2\). For \(N\ge3\) this is a proper closed subspace. At \(N=2\) the compression is everywhere defined and vanishes, since \(\langle g_2,\mathbf1\rangle=2\|g_2\|^2\) gives \(\langle g_2,Bg_2\rangle=0\). The infinite-dimensional Jacobi calculation identifies where constant-function approximation enters. Its continuous spectral resolution gives no all-zero Hilbert–Pólya correspondence.

**Formal scope.** The combined Lean check covers the concrete coordinate algebra, the weighted-energy equivalence, and preservation of the iterate domains for the two-periodic seeds. Lean indexes physical site \(n+1\) by \(n\), so its first-site indicator has index zero. The cutoff limit, identification of the closed self-adjoint operator, polynomial transform, cyclicity, and the displayed spectral densities use the paper proofs above. [Coordinate declarations](../Analysis/ParetoJacobiCoordinates.lean) · [Domain declarations](../Analysis/ParetoJacobiDomain.lean)


## A single Pareto vector tests a Mellin support condition

This section combines a published support-preservation theorem with an explicit cyclic-vector argument. Its concrete Mellin and arithmetic consequences are paper mathematics. The abstract cyclic-subspace reduction is proved in [CyclicSupportPreservation.lean](../Analysis/CyclicSupportPreservation.lean).

For \(\omega>0\), put
\[
\Theta_\omega(z)=
\frac{\xi(1/2-\omega-iz)}{\xi(1/2+\omega-iz)} .
\]
On the real axis, reflection and the functional equation make the numerator the complex conjugate of the denominator. Thus the boundary quotient has modulus one almost everywhere, even when its meromorphic continuation has poles in the upper half-plane. Any common real zeros are removable in the quotient.

Use the Mellin convention
\[
(\mathcal Mf)(t)=\int_0^\infty f(x)x^{-1/2+it}\,dx ,
\quad
\mathcal M:L^2(dx)\longrightarrow L^2(dt/(2\pi)),
\]
and define the bounded unitary
\[
U_\omega=\mathcal M^{-1}M_{\Theta_\omega}\mathcal M .
\]
Let \(H_+=L^2([1,\infty),dx)\), regarded as a closed support subspace of \(L^2((0,\infty),dx)\). Suzuki's Theorem 2.2 says that \(\Theta_\omega\) is meromorphic inner in the upper half-plane exactly when \(U_\omega H_+\subseteq H_+\). Under RH it is inner for every positive shift; the fixed-shift support theorem itself does not assume RH. [Suzuki, Theorem 2.2 and Proposition 1.2](https://arxiv.org/pdf/1204.1827).

Choose
\[
f_0(x)=\frac{\mathbf1_{[1,\infty)}(x)}x,\qquad
\|f_0\|_2=1,\qquad
\mathcal Mf_0(t)=\frac1{1/2-it}.
\]
The isometry from the Pareto space to stepwise functions in this \(L^2(dx)\) model sends \(f(n)\) to \(f(\lfloor x\rfloor)/x\), so \(f_0\) is exactly the constant Pareto vector.

For \(a\ge1\), let \(D_af(x)=a^{-1/2}f(x/a)\). Then
\[
D_af_0(x)=\frac{\sqrt a\,\mathbf1_{[a,\infty)}(x)}x,
\quad
\mathcal M D_a\mathcal M^{-1}=M_{a^{it}}.
\]
These operators preserve \(H_+\) and commute with \(U_\omega\). Their seed orbit is dense in \(H_+\). Indeed, if \(h\in H_+\) is orthogonal to every \(D_af_0\), every tail integral
\(\int_a^\infty\overline{h(x)}x^{-1}\,dx\) is zero. Subtraction gives zero integral on every finite interval, and differentiation gives \(h=0\) almost everywhere. Real dilation parameters, or a dense countable set of them, are needed; integer dilations alone do not give this full continuous support space.

Consequently \(U_\omega H_+\subseteq H_+\) if and only if \(U_\omega f_0\in H_+\). The forward implication is immediate. For the reverse implication, commute \(U_\omega\) past each \(D_a\), then use linearity, boundedness, and closedness to pass from their span to the whole support space.

Let
\[
E_\omega=\|\mathbf1_{(0,1)}U_\omega f_0\|_2^2 .
\]
This is a single nonnegative scalar. For every sequence of positive shifts \(\omega_n\to0\),
\[
\boxed{\mathrm{RH}\quad\Longleftrightarrow\quad
E_{\omega_n}=0\ \text{for every }n.}
\]

Here is the zero-location argument. If a nontrivial zero \(\rho\) lies to the right of the critical line, then for all sufficiently small positive shifts
\[
z_\omega=i(\rho-1/2-\omega)\in\mathbb C_+.
\]
The denominator of \(\Theta_\omega\) at this point is \(\xi(\rho)=0\); the numerator is \(\xi(\rho-2\omega)\ne0\), by isolation of the zero and \(\omega\ne0\). There is therefore an uncancelled upper-half-plane pole. Innerness is impossible, and the support criterion forces \(E_\omega>0\). Functional-equation symmetry covers zeros on the left. Conversely RH gives innerness at every positive shift and hence exact zero leakage.

One must not weaken the boxed condition to a vanishing limit. Independently of RH, \(\Theta_\omega(t)\to1\) for almost every real \(t\), and its modulus is one. Hence
\[
0\le E_\omega\le
\|(U_\omega-I)f_0\|_2^2
=\int_{\mathbb R}
\frac{|\Theta_\omega(t)-1|^2}{t^2+1/4}\frac{dt}{2\pi}
\longrightarrow0
\]
by dominated convergence. Thus a numerical decrease in leakage is expected without a zero-location theorem. The arithmetic goal is exact support preservation at a sequence of positive shifts.

### Canonical systems and the limit toward the critical line

A real positive Hamiltonian in a canonical system gives the right operator structure. For
\[
JY'(x)=z\,\mathcal H(x)Y(x),\qquad
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\qquad \mathcal H(x)=\mathcal H(x)^*\ge0,
\]
the Lagrange identity, together with real self-adjoint endpoint conditions, gives
\[
2i\,\operatorname{Im}z\int Y^*\mathcal HY\,dx=0 .
\]
For an eigenfunction of positive \(\mathcal H\)-norm, the eigenvalue is real. Degenerate Hamiltonians require the usual quotient and domain treatment; matrix positivity alone is not the complete operator construction.

For the original shifted functions, one would need the endpoint characteristic function, up to a zero-free factor, to equal
\[
A_\omega(z)=\tfrac12\bigl(
\xi(1/2+\omega-iz)+\xi(1/2-\omega-iz)\bigr).
\]
If an appropriate positive canonical system supplied this identification for shifts tending to zero, local uniform convergence \(A_\omega\to\Xi\) and Hurwitz's theorem on every nonreal disk would give real zeros of \(\Xi\).

The later literature makes a more precise arithmetic program available. Suzuki's theorem for suitable real Selberg-class functions uses an auxiliary integer \(\nu\) and locally constructs a Hamiltonian under \(\nu\omega d_L>1\). The global equivalence requires a decreasing sequence \(\omega_n\to0\), those inequalities, nonvanishing of both \(\det(1\pm K_L^{\omega_n,\nu_n}[t])\) for every \(t\ge0\), and vanishing of the terminal reproducing kernel \(J_L^{\omega_n,\nu_n}(t;z,z)\) as \(t\to\infty\) for every \(z\in\mathbb C_+\). For zeta \(d_L=1\). These are exact conditions, not a proof that the required global continuation holds. [Suzuki, Theorems 2.1–2.4](https://arxiv.org/pdf/1606.05726).

The symbol \(J_L\) in that theorem denotes a canonical-system kernel, not the earlier Pareto logarithmic isometry. Likewise \(K_L\) is not automatically one of our inverse-Gram DPP kernels. Each proposed identification needs its own proof.

## How the GUE and Hilbert–Pólya programs meet

For independent features \(f_j\), inverse-Gram orthogonalization constructs a valid projection DPP. Its rank controls particle number, and its Fredholm determinants control holes and counting statistics. The operator's spectral values zero and one are distinct from the positions of the random particles. The latter can have real-valued distributions without providing zeta-zero eigenvalues.

The sine process has kernel
\[
K_{\sin}(x,y)=\frac{\sin\pi(x-y)}{\pi(x-y)},\qquad K_{\sin}(x,x)=1 .
\]
The conjectural zeta connection concerns local statistics after unfolding and averaging over a randomly chosen high center. Arias de Reyna and Rodgers prove equivalence of several formulations of this limiting-statistics hypothesis, under the zero-count bounds available for zeta. Their theorem is not a construction of a self-adjoint operator with every transformed zero in its spectrum. [Arias de Reyna–Rodgers](https://arxiv.org/abs/2311.13441).

For a direct elementary reason, a local weak point-process limit cannot detect changes to a fixed finite initial segment: a sampling window drifting to infinity eventually misses those points. Thus a statistical limit by itself cannot exclude every isolated spectral exception. A pair-correlation calculation is weaker still than convergence of the entire point process or its interval counting laws.

There is a related loss of information in absolute-square feature data. A unimodular boundary multiplier conjugates the projection kernel and leaves its principal determinants unchanged. If \(\rho^*=1-\overline\rho\), the functions \(s-\rho\) and \(s-\rho^*\) have the same modulus on \(\operatorname{Re}s=1/2\). This illustrates what boundary-modulus data alone forgets. Such a multiplier need not preserve the Euler product, entire completion, or functional equation. In particular, two normalized real entire functions with the same absolute value on a real interval have the same square there and are fixed up to a global sign by analytic continuation; normalization fixes that sign. The phase ambiguity of a DPP does not establish an ambiguity among actual normalized completed zeta functions.

## Literature comparison

| Construction | Established content relevant here | Additional identification required |
|---|---|---|
| Berry–Keating \(xp\) | Semiclassical motivation for the \(T\log T\) counting law; the unconfined dilation operator is conjugate to momentum on the logarithmic line | A precise confining arithmetic realization, domain, and exact characteristic function |
| Connes's trace-formula construction | A spectral interpretation with absorption spectrum for critical zeros and possible resonances for other zeros | It must not be restated as a pure-point self-adjoint realization of all transformed zeros |
| Connes–Consani–Moscovici zeta spectral triples | Arithmetic self-adjoint finite-parameter constructions and determinant computations with numerical zero matching | Rigorous limiting determinant or spectral convergence |
| Suzuki / de Branges canonical systems | Positive canonical-system machinery, exact innerness/support criteria, and arithmetic equivalences | Global continuation and limiting-kernel or exact-support input at shifts approaching zero |

Primary sources: [Berry–Keating, SIAM Review 41 (1999), 236–266](https://michaelberryphysics.wordpress.com/wp-content/uploads/2013/06/berry307.pdf); [Connes, 1998/1999](https://arxiv.org/abs/math/9811068); [Connes–Consani–Moscovici, Zeta Spectral Triples](https://arxiv.org/abs/2511.22755); Suzuki's two papers linked above.

These constructions address different spectral problems. Their successful self-adjointness statements should be retained exactly as proved. Their remaining arithmetic identifications should also be retained as explicit obligations.

## Lean boundary and immediate priorities

The source files added with this synthesis are:

| Module | Main proved statements |
|---|---|
| ParetoJacobiCoordinates | Linear Jacobi expression; literal modulo-two seed; first- and second-order identities; invariance of two-periodic tails |
| ParetoJacobiDomain | Exact maximal-expression energy criterion; bounded and eventually two-periodic energy bounds; all iterates of \(g_2\) and the constant seed |
| JacobiCarleman | Finite Wronskian; reciprocal summability forced by a nonzero nonreal square-summable solution; concrete Pareto coefficient divergence and zero-solution corollary |
| PositiveSpectralMoments | All finite shifted Hankel quadratic identities and positivity; two-by-two variance identity; finite resolvent monotonicity and derivative; passage of Hankel positivity through pointwise moment limits |
| CyclicSupportPreservation | Support preservation tested on one cyclic seed; squared projection residual criterion; residual bound |
| AnalyticLogDerivativeRigidity | Entire functions agree, after normalization, when their logarithmic derivatives agree on a set with an accumulation point away from poles |

The formal Jacobi domain theorem concerns the explicitly defined sequence expression and its actual Pareto weighted energy. Identifying it with the adjoint and closure of a densely defined unbounded Hilbert-space operator is supplied in the paper argument, not silently built into the Lean statement. The Carleman theorem concerns the complete boundary recurrence, not an assumed energy-flux identity.

The full Stieltjes representation theorem, the concrete Mellin support theorem, the Meixner–Pollaczek unitary transform, and the operator trace formula have not been added as Lean axioms. Their further formalization remains separate work. The new analytic-rigidity theorem does not assume RH; applying it to an operator determinant still requires proving that determinant's analyticity and its arithmetic trace identity.

The most direct next arithmetic obligations are:

1. For the support route, prove exact \(E_{\omega_n}=0\) for positive shifts tending to zero. The limit \(E_\omega\to0\) is already unconditional and is insufficient.
2. For an independent positive compact-resolvent operator, prove the prime-power resolvent identity on one open real interval. The identity theorem supplies the global transfer once this is done.
3. For the central moments, prove both Hankel positivity hierarchies at every order for the actual coefficients of \(G'/G\), or prove equality of all those moments to a specified positive spectrum.
4. For numerical work, retain multiplicities, certified error bounds, and the quantifier over all orders or all parameter values. A finite matrix or a small leakage estimate is not the missing infinite theorem.

These priorities give the inverse-Gram and Mellin investigations precise operator and arithmetic endpoints without mistaking a projection spectrum or a continuous model for the required zeta-zero spectrum.
