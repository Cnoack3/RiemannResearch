# Order two for sparse subsets of the actual middle inverse

Let \(S\) be large, \(L=\log S\), \(J=[2S/3,3S]\), \(\nu=0.001\) and \(0<\lambda<\nu\). Fix a bounded real taper \(f\), equal to one on \([0,\lambda]\) and zero on \([\nu,\infty)\). Write
\[
 M(s)=\sum_d m_d d^{-s},\qquad m_d=\mu(d)f(\log d/L).
\]
Let \(q_n\) be the Dirichlet coefficients of the inverse of \(\zeta M\) through \(n\le S\). Take any \(B\subset(\lfloor S^{0.53}\rfloor,\lfloor S\rfloor]\cap\mathbb N\) and put
\[
 Q_B(t)=\sum_{n\in B}q_n n^{-1/2-it},\qquad
 I(B)=\int_J|\zeta(1/2+it)M(1/2+it)Q_B(t)|^2\,dt .
\]

**Theorem.** For every \(\epsilon>0\), uniformly in \(B\), \(I(B)\ll_{f,\epsilon} S^{1/2+\epsilon}|B|\). Hence for any fixed \(0<\delta<1/2\), all subsets with \(|B|\le S^{1/2-\delta}\) satisfy \(I(B)\ll_{f,\delta}S^{1-\delta/2}\), regardless of the positions of their indices. For example, \(|B|\le S^{0.498}\) gives \(I(B)\ll_f S^{0.999}\). Any pairwise disjoint family with total cardinality at most \(S^{1/2-\delta}\) satisfies the same power-saving bound on the sum of its individual moments.

For the middle interval \(\mathcal I=(\lfloor S^{0.53}\rfloor,\lfloor S\rfloor-\lfloor S^{0.84}\rfloor]\cap\mathbb N\), removing any such \(B\subset\mathcal I\) preserves the equivalence \(I(\mathcal I)\ll S\ \Longleftrightarrow\ I(\mathcal I\setminus B)\ll S\). This follows from the triangle inequality in weighted \(L^2(J)\) applied in both directions. The complete middle estimate remains open.

## Product multiplicities and the fourth moment of \(Q_B\)

Set \(Z_B=\sum_{n\in B}|q_n|^2\). For \(k\ge1\), define the ordered product fiber \(P_k=\{(m,n)\in B^2: mn=k\}\), its size \(r_k\), and \(e_k=\sum_{(m,n)\in P_k}q_m q_n\). Finite expansion gives \(Q_B(t)^2=\sum_k(e_k/\sqrt k)k^{-it}\). Cauchy–Schwarz on \(P_k\) gives
\[
 |e_k|^2\le r_k\sum_{(m,n)\in P_k}|q_m|^2|q_n|^2,\qquad r_k\le d(k).
\]
Every nonempty fiber has \(S^{1.06}<k\le S^2\). In the Montgomery–Vaughan estimate the local log-frequency spacing at \(k\) is \(\gg1/k\), so
\[
 \int_J |Q_B(t)|^4\,dt
 \ll\sum_k(S/k+1)|e_k|^2
 \ll (1+\max_{k\le S^2}r_k) Z_B^2
 \ll_\eta S^\eta Z_B^2 \qquad(\eta>0).
 \tag{1}
\]
The product fibers partition \(B^2\). The last inequality uses the classical bound \(d(k)\ll_\alpha k^\alpha\) with \(\alpha\) small enough. The same argument works for arbitrary coefficients on \(B\). [Montgomery and Vaughan, *Hilbert's inequality*](https://doi.org/10.1112/jlms/s2-8.1.73)

To bound \(Z_B\), write the coefficients of \(\zeta M\) as \(\delta_1+v\), with \(\delta_1\) the convolution unit. Möbius inversion on the plateau gives \(v(n)=0\) for \(n\le S^\lambda\), and \(|v(n)|\ll_f d_2(n)\) for all \(n\). Thus on \(n\le S\), \(q_n=\sum_{j=0}^{\lfloor1/\lambda\rfloor}(-v)^{*j}(n)\). For \(j\ge1\), \(|v^{*j}(n)|\ll_{f,j} d_{2j}(n)\) by Dirichlet convolution. For every fixed \(h\), \(d_h(n)\ll_{h,\alpha} n^\alpha\). Indeed \(d_h(p^e)=\binom{e+h-1}{h-1}\le h^e\), so \(d_h(p^e)\le p^{\alpha e}\) for all sufficiently large primes. At each of the finitely many smaller primes the polynomial growth in \(e\) is bounded by a constant times \(p^{\alpha e}\). Consequently \(Z_B\ll_{f,\eta} S^\eta |B|\) for every \(\eta>0\).

## Two height-moment estimates

The bare fourth moment gives a direct first bound. Ingham's estimate gives \(\int_J|\zeta(1/2+it)|^4dt\ll S(\log S)^4\), and \(|M(1/2+it)|\ll_f S^{\nu/2}\) follows by summing \(d^{-1/2}\). Cauchy–Schwarz with (1), and a subdivision of the arbitrary positive exponents, gives
\[
 I(B)\ll_{f,\epsilon} S^{1/2+\nu+\epsilon}|B|.
\]
The repository's theorem \(\texttt{exists_actual_zeta_fourth_moment_bound}\) states this unweighted fourth-moment input for every \(T\ge2\). [Ingham, *Mean-Value Theorems in the Theory of the Riemann Zeta-Function*](https://doi.org/10.1112/plms/s2-27.1.273) · [Actual zeta fourth moment in Lean](https://github.com/Cnoack3/RiemannResearch/blob/6bcd7d791d06ec450f1cea4ef03d8e4cf773fd61/RiemannResearch/Analysis/ActualZetaSquareResidualBound.lean)

Watt's Theorem 1 gives, for arbitrary complex \(a_d\),
\[
 \int_0^T|\zeta(1/2+it)|^4\left|\sum_{d\le D}a_d d^{-it}\right|^2dt
 \ll_\eta T^{1+\eta}D(1+D^2T^{-1/2})\max_{d\le D}|a_d|^2 .
\]
Apply it with \(T=3S\) to dyadic pieces of \(M^2\), taking \(a_d=(m*m)(d)/\sqrt d\) supported on \(D/2<d\le D\). Here \(D\ll S^{2\nu}\), so \(D^2T^{-1/2}\ll1\). On each piece the divisor bound yields \(\max|a_d|\ll_{f,\eta}D^{-1/2+\eta}\), also for the piece containing \(d=1\). Thus each weighted square integral is \(O_{f,\eta}(S^{1+\eta}D^{2\eta})\). There are \(O(\log S)\) pieces. Cauchy–Schwarz for their sum gives at most an \(O((\log S)^2)\) factor relative to the largest piece estimate. Choosing \(\eta\) sufficiently small gives
\[
 \int_J|\zeta(1/2+it) M(1/2+it)|^4dt\ll_{f,\epsilon} S^{1+\epsilon}
 \qquad(\epsilon>0).
\]
A final Cauchy–Schwarz with (1), again subdividing \(\epsilon\), proves the theorem. [Watt, *Kloosterman Sums and a Mean Value for Dirichlet Polynomials*, Theorem 1](https://doi.org/10.1006/jnth.1995.1086) · [Maynard and Pratt, Lemma A.2, statement of Watt's inequality](https://ora.ox.ac.uk/objects/uuid%3Ab2cc1c2e-6cec-495a-ba6a-61ba08acc723/files/sj38609141#page=28)

## A common divisor in the original indices

Let \(B=dP\) with \(d\ge1\), \(\sqrt S\le k\) and \(dk\le S\) for every \(k\in P\). Write
\[
 E_d(P)=\sum_{k\in P}\tau(k)|q_{dk}|^2 .
\]
On \(s=1/2+it\) the exact identity is
\[
 Q_B(t)=d^{-1/2-it}\sum_{k\in P}q_{dk}k^{-1/2-it}.
\]
Thus the original coefficient \(q_{dk}\) remains in every term. Squaring the divided polynomial groups its terms by \(ij\), with \(ij\ge S\). The local-spacing Montgomery–Vaughan bound and the divisor-fiber estimate in the repository give its fourth moment at most \(55E_d(P)^2\). For every continuous complex weight \(W\), Cauchy–Schwarz gives
\[
 \int_J|W(t)Q_B(t)|^2\,dt
 \le \frac{\sqrt{55}}{d}
        \left(\int_J|W(t)|^4\,dt\right)^{1/2} E_d(P).
 \tag{4}
\]
For the normalized bounded taper with fixed plateau exponent \(\lambda>0\), the coefficient estimate above gives \(E_d(P)\ll_{\lambda,\eta}|P|S^\eta\) for each \(\eta>0\). Ingham's fourth moment and \(|M|\le2\sqrt D\) give \((\int_J|\zeta M|^4)^{1/2}\ll D\sqrt S\log^2(3S)\). Absorbing the logarithm and choosing the coefficient exponent gives
\[
 I(B)\ll_{\lambda,\epsilon} D\,S^{1/2+\epsilon}\frac{|B|}{d}
 \qquad(\epsilon>0).
 \tag{5}
\]
The Lean declarations are [dilated_middle_second_of_fourth](../Analysis/SparseMiddleDivisorEnergy.lean), [actual_tapered_dilated_middle_second and actual_tapered_sparse_middle_second](../Analysis/ActualSparseMiddleMixedMoment.lean). For \(D\le S^{0.001}\), \(d=1\), and \(|B|\le S^\kappa\), the exponent \(0.9994\) follows for every fixed \(\kappa<0.4984\), including arbitrary composite indices at \(0.4982\). The separate prime theorem uses \(q_p=-1\) and requires no plateau.

For an example exceeding square-root cardinality, take \(d=\lfloor S^{0.03}\rfloor\), with \(B\) any subset of multiples of \(d\) in the original middle. For large \(S\), \(d\ge S^{0.03}/2\), and \(n>S^{0.53}\) implies \(n/d>\sqrt S\). Equation (5) gives \(I(B)\ll_{\lambda,\epsilon}S^{0.471+\epsilon}|B|\). In particular \(|B|\le S^{0.525}\) gives \(I(B)\ll_\lambda S^{0.999}\) on taking \(\epsilon=0.003\). Using Watt's theorem on the dyadic pieces of \(M^2\) as above removes the factor \(D\) in (5), giving the paper bound \(I(B)\ll_{\lambda,\epsilon}S^{1/2+\epsilon}|B|/d\). At \(d=1\) this gives the exponent \(0.9994\) for every fixed \(\kappa<0.4994\). For the detector's [smooth taper constructed from Baluyot's theorem](../INGHAM_DYADIC_ONE_LOG_20261125.md#1-a-smooth-flat-mollifier-with-bounded-fourth-moment), the weight factor in (4) is \(O_f(\sqrt S)\) before absorbing divisor losses.

### One residue class with arbitrary residue

There is also a paper bound on a whole residue class which uses spacing of the products themselves. Suppose \(B\subset[X,S]\) lies in a single residue class modulo \(h\), where \(1\le h\le X^2\). Every occupied product \(r=mn\) lies in the same residue class modulo \(h\). Any two distinct occupied products differ by at least \(h\), and the local logarithmic spacing at \(r\) is at least \(h/(2r)\). Indeed a larger neighbor gives a difference at least \(\log(1+h/r)\ge h/(2r)\). A smaller neighbor gives a difference at least \(h/r\). Here \(h/r\le1\).

Use the coefficients \(e_r\) of \(Q_B^2\) defined above. The weighted Hilbert inequality and the divisor-fiber bound give
\[
 \int_J|Q_B|^4
 \ll \sum_r\left(\frac S r+\frac1h\right)|e_r|^2
 \ll \left(\frac S{X^2}+\frac1h\right)
      \left(\sum_{n\in B}\tau(n)|q_n|^2\right)^2.
\]
After Cauchy–Schwarz and Watt's fourth-moment estimate this gives
\[
 I(B)\ll_{\lambda,\epsilon}S^{1/2+\epsilon}
        \left(\frac{\sqrt S}{X}+\frac1{\sqrt h}\right)|B|.
 \tag{6}
\]
In the original middle one may take \(X=S^{0.53}\). For any one residue class with \(S^{0.06}\le h\le X^2\), equation (6) gives \(I(B)\ll_{\lambda,\epsilon}S^{0.47+\epsilon}|B|\). For example \(|B|\le S^{0.529}\) gives \(O_\lambda(S^{0.9994})\) by taking \(\epsilon=0.0004\). The residue can vary with \(S\). The product-spacing step here is a written deduction from [Montgomery–Vaughan](https://doi.org/10.1112/jlms/s2-8.1.73). Equation (5) also has a direct Lean proof.

## Signed terms between packets

Write \(F_i(t)=\zeta(1/2+it)M(1/2+it)Q_{B_i}(t)\) for a partition of the selected indices. With \(\langle F_i,F_j\rangle_J=\int_J F_i\overline{F_j}\,dt\), expansion gives
\[
 I(B)=\sum_i I(B_i)+2\Re\sum_{i<j}\langle F_i,F_j\rangle_J .
\]
For \(B=dP\) as in (5), summing the same bound over the \(B_i\) counts \(|B|\) exactly once. Both nonnegative quantities \(I(B)\) and \(\sum_i I(B_i)\) are bounded by the right side of (5). Their difference therefore satisfies the same absolute bound, uniformly in the number of packets and their positions.

For completeness, the packet estimate also follows directly from the paper's local mollified mass bound. Set \(\ell=S^{0.52}\) and \(w=|\zeta M|^2\). Each subinterval of \(J\) of length at most \(\ell\) has \(\int w\ll_f\ell\). For a nonempty packet \(B\), take \(n_0\in B\) and put \(V(t)=n_0^{it}Q_B(t)\). Each coefficient in \(V'\) gains a factor of modulus \(|\log(n/n_0)|\le1/(2\ell)\). Montgomery–Vaughan on \(J\), with \(n\le S\), bounds \(\int_J(|V|^2+\ell^2|V'|^2)\) by \(O(S\sum_{n\in B}|q_n|^2/n)\). Divide \(J\) into equal intervals \(I\) of length between \(\ell/2\) and \(\ell\). Choosing a point at or below the mean square on each \(I\) and integrating \(V'\) gives
\[
 \sup_I |V|^2\le 2|I|^{-1}\int_I|V|^2+2|I|\int_I|V'|^2.
\]
Multiplication by \(\int_I w\) and summation prove \(I(B)\ll_f S\sum_{n\in B}|q_n|^2/n\). Disjoint packets therefore cost \(O_f(S)\) in total by the fixed smooth taper's reciprocal coefficient energy estimate.

For a partition of the *entire* middle into packets of logarithmic diameter at most \(1/(2S^{0.52})\), the [short-interval proof](MiddleMollifiedFrequencyBand.md) gives \(\sum_i I(B_i)\ll_f S\) for the fixed smooth taper. For any undirected graph \(G\) of maximum degree \(r\) on these packets,
\[
 2\sum_{\{i,j\}\in G}|\Re\langle F_i,F_j\rangle_J|
 \le\sum_{\{i,j\}\in G}\big(I(B_i)+I(B_j)\big)
 \le r\sum_i I(B_i)\ll_f rS.
\]
The first inequality is Cauchy–Schwarz followed by \(2xy\le x^2+y^2\). The [Lean mask theorem](../Analysis/MiddleShiftMoment.lean) allows directed masks with both row and column degrees bounded by \(r\). Hence all pairs in any bounded-degree family can be removed from the signed upper-bound test, even when the paired packets are widely separated. For \(N\) occupied packets the complete graph has degree \(N-1\). Controlling the signed sum over its remaining edges by \(O_f(S)\) uniformly in \(N\) is open.

For comparison in product coordinates, let \(b=m*q_{\le\lfloor S\rfloor}\). Then \(b_n=\mu(n)\) through \(\lfloor S\rfloor\) by convolution inversion. Choose fixed \(0<a<b'<4/7\), put \(T=3S\), and write \(L_\theta(x)=(1-x/\theta)_+\). The comparison coefficients
\[
 \mu(n)\frac{b'L_{b'}(\log n/\log T)-aL_a(\log n/\log T)}{b'-a}
\]
are exactly \(\mu(n)\) for \(n\le T^a\) and zero for \(n\ge T^{b'}\). Conrey's Theorem 2 gives \(O_{a,b'}(S)\) for the zeta-twisted second moment of this linear combination. The residual product coefficients therefore vanish through \(T^a\) for all sufficiently large \(S\). The strong estimate for the full detector is equivalent by the \(L^2\) triangle inequality to a strong estimate for this residual. The comparison retains the transition above \(T^a\) and the long tail. [Conrey, Theorem 2](https://doi.org/10.1515/crll.1989.399.1) · [Exact plateau identities](../Analysis/DyadicMobiusPlateau.lean)
