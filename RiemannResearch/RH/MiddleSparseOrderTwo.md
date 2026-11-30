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
