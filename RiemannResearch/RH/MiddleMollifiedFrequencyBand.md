# A signed logarithmic frequency band for the middle inverse

Let \(S\) be large, \(L=\log S\), \(J=[2S/3,3S]\), \(\nu=0.001\), and \(0<\lambda<\nu\). Fix a real smooth \(f\) on \([0,\infty)\) with a compactly supported smooth extension to \(\mathbb R\), equal to one through \(\lambda\) and zero from \(\nu\) onwards. Throughout this note the line is exactly \(\Re s=1/2\). Put
\[
 M(s)=\sum_d\mu(d)f(\log d/L)d^{-s},\qquad
 w(t)=|\zeta(1/2+it)M(1/2+it)|^2,\qquad \ell=S^{0.52},\quad \Delta=1/\ell .
\]
All constants may depend on the fixed tapers. For \(a>0\), define \(F_a(x)=(1-|x|/a)_+\) and \(\Phi_a=2F_a-F_{a/2}\). Then \(0\le\Phi_a\le1\), with \(\Phi_a=1\) for \(|x|\le a/2\) and \(\Phi_a=0\) for \(|x|\ge a\).

**Theorem.** Let \(b_1,\ldots,b_{\lfloor S\rfloor}\) be arbitrary complex coefficients. Set
\[
 E(b)=\sum_{n\le S}|b_n|^2/n,\quad
 P(t)=\sum_{n\le S}b_n n^{-1/2-it},\quad
 C_{mn}=\frac{b_m\overline{b_n}}{\sqrt{mn}}\int_J w(t)e^{-it\log(m/n)}\,dt .
\]
The signed band satisfies
\[
 \left|\sum_{m,n\le S}\Phi_\Delta(\log(m/n)) C_{mn}\right|\ll S E(b).
 \tag{1}
\]
For the actual inverse coefficients restricted to \(U<n\le S-H\), with \(U=\lfloor S^{0.53}\rfloor\) and \(H=\lfloor S^{0.84}\rfloor\), we prove \(E(b)\ll1\) below. Consequently
\[
 \int_Jw(t)|P(t)|^2\,dt\ll S
 \quad\Longleftrightarrow\quad
 \sum_{m,n\le S}(1-\Phi_\Delta(\log(m/n))) C_{mn}\le C S
 \tag{2}
\]
for some \(C\) uniform in \(S\). These sums are real by conjugate symmetry. Every pair with \(|\log(m/n)|\le 1/(2S^{0.52})\) disappears from the right side. The upper bound on that remaining sum is open.

**Corollary (actual second moments of short coefficient packets).** Let \(B\) be any subset of the middle indices with logarithmic diameter at most \(\Delta/2\). Set \(Q_B(t)=\sum_{n\in B}q_n n^{-1/2-it}\). Every pair \(m,n\in B\) satisfies \(\Phi_\Delta(\log(m/n))=1\). Applying (1) with \(b_n=q_n\mathbf1_B(n)\) therefore bounds the full second moment of this subpolynomial,
\[
 \int_J |\zeta(1/2+it)M(1/2+it)Q_B(t)|^2\,dt
 \ll S\sum_{n\in B}\frac{|q_n|^2}{n}.
 \tag{3a}
\]
For any family of pairwise disjoint such packets, the sum of their individual second moments is \(O(S)\), uniformly in the packet count. Indeed, summing (3a) counts each coefficient at most once and the inverse energy below is \(O(1)\). In particular, for any partition of the middle into such packets, its full moment equals that controlled sum plus the signed cross term
\[
 2\operatorname{Re}\sum_{B<B'}\int_J w(t)\,Q_B(t)\overline{Q_{B'}(t)}\,dt
\]
under any ordering of the packets. A uniform upper bound of order \(S\) for this combined cross term is equivalent to the full middle estimate.

## A uniform short-interval bound for the same mollifier

For every interval \(I\subset[S/2,4S]\) of length \(\ell\),
\[
 \int_I w(t)\,dt\ll \ell .
 \tag{3}
\]
Choose a nonnegative smooth probability density \(\rho\) compactly supported in \((0.49,0.51)\). In the classical approximate functional equation for \(\zeta(1/2+it)\) take \(x=S^a\), \(y=t/(2\pi x)\), and average with respect to \(\rho(a)\,da\). The pointwise error is \(O(S^{-0.245})\) on this height range. The direct sum has taper \(h_+(v)=\int_v^\infty \rho(a)\,da\), where \(v=\log n/L\). The dual sum has taper \(h_{-,c(t)}(v)=\int_{-\infty}^{c(t)-v}\rho(a)\,da\), where \(c(t)=\log(t/(2\pi))/L\), and multiplier \(\chi(1/2+it)\) of modulus one. Both sums have length \(N\ll S^{0.51}\). For \(v<0\) multiply the tapers by a fixed smooth cutoff equal to one near \([0,\infty)\) and zero below \(-2\). The extensions are compactly supported with uniform smooth seminorms. [Classical approximate functional equation, DLMF 25.9.1](https://dlmf.nist.gov/25.9.E1)

Freeze \(c(t)\) at an endpoint \(t_0\) of \(I\). The change in any dual coefficient before its \(n^{-1/2}\) factor is \(O(\ell/(S L))\). As \(\sum_{n\le N}n^{-1/2}\ll S^{0.255}\) and \(|M(1/2+it)|\ll S^{0.0005}\), the freezing error in the product is \(O(S^{-0.2245}/L)\). The approximate functional equation error in the product is \(O(S^{-0.2445})\). Each contributes \(O(\ell)\) to the integrated squared error.

For either frozen taper \(h\), set \(Z_h(t)=\sum_n h(\log n/L)n^{-1/2-it}\). The direct product \(Z_h M\) has coefficients \(T_k/\sqrt{k}\), where Fourier inversion gives
\[
 T_k=\sum_{d\mid k}\mu(d)f(\log d/L)h(\log(k/d)/L)
 =\frac{1}{(2\pi)^2}\iint\widehat f(u)\widehat h(v)k^{iv/L}
             \prod_{p\mid k}(1-p^{i(u-v)/L})\,du\,dv .
\]
In the product \(p\) runs over distinct primes. Let \(B_z(k)=\prod_{p\mid k}|1-p^{iz/L}|\) and \(\tau=1+|z|\). For fixed \(A>0\),
\[
 \sum_{k\le S^A}\frac{B_z(k)^2}{k}
 \ \le\ \prod_{p\le S^A}\left(1+\frac{|1-p^{iz/L}|^2}{p-1}\right)
 \ \ll_A (2+\tau)^{O(1)} .
 \tag{4}
\]
Indeed, below \(\exp(L/\tau)\) use \(|1-p^{iz/L}|\le\tau\log p/L\) and \(\sum_{p\le x}(\log p)^2/p\ll (\log x)^2\), by partial summation of Chebyshev's estimate. Above the split, the bound \(2\) and Mertens' reciprocal-prime estimate give a logarithm of the product \(O_A(1+\log(2+\tau))\). If the split is below 2, \(\log\log S\ll\log(2+\tau)\) suffices. Minkowski in weighted \(\ell^2\) now gives \(\sum_k |T_k|^2/k\ll1\). The two Schwartz Fourier densities absorb the polynomial in \(|u-v|\), uniformly for all frozen \(h\).

For the dual sum, group equal frequencies \(\log(n/d)\) in \(\overline{Z_h(t)}M(1/2+it)\). The sum of the squared moduli of the grouped coefficients equals the Haar integral of \(|\overline{Z_h}M|^2\) on the finite torus indexed by the primes occurring in the polynomials. Indeed, distinct positive rationals give distinct torus characters. Pointwise on the torus this integrand equals \(|Z_h M|^2\), whose integral is \(\sum_k|T_k|^2/k\). For two distinct ratios \(n_1/d_1,n_2/d_2\), the cross-products are distinct integers at most \(NS^\nu\). Their logarithms differ by \(\gg (NS^\nu)^{-1}\). The direct frequencies \(\log k\), \(k\le NS^\nu\), have the same minimum spacing. The Montgomery–Vaughan mean-value bound for separated real frequencies therefore bounds each square integral on \(I\) by \(O(\ell+NS^\nu)=O(\ell)\). The unit-modulus dual multiplier preserves that integral. The squared triangle inequality proves (3). [Montgomery and Vaughan, *Hilbert's inequality*](https://doi.org/10.1112/jlms/s2-8.1.73)

## From the local bound to the signed band

The nonnegative kernel \(K_a(t)=\frac{a}{2\pi}(\sin(at/2)/(at/2))^2\), with continuous value at zero, has Fourier transform \(F_a\) in the convention \(\widehat K(\xi)=\int K(t)e^{-it\xi}\,dt\). For \(a=\Delta,\Delta/2\) write \(D_a=\sum_{m,n}F_a(\log(m/n))C_{mn}\). Finite expansion and Fubini give the positive representation
\[
 D_a=\int_{\mathbb R}|P(u)|^2\bigl(K_a*(\mathbf1_J w)\bigr)(u)\,du .
\]
Since \(K_a(t)\ll\ell^{-1}(1+|t|/\ell)^{-2}\), (3) on intervals of length \(\ell\) gives a uniform \(O(1)\) bound on the convolved weight by summing the decaying kernel over cells. Boundary pieces meeting \(J\) fit into a full cell in \([S/2,4S]\). Also \(\int_J w\ll S\) by (3), so at distance \(d\ge S\) from \(J\) the convolution is \(O(S\ell/d^2)\). For any interval of length \(R\ge S\), Montgomery–Vaughan at the frequencies \(\log n\) gives \(\int |P|^2\ll R E(b)\). An \(O(S)\)-length enlargement of \(J\) costs \(O(S E(b))\), and summing outside it at distances \(2^j S\) costs \(O(\ell E(b))\). Thus \(0\le D_a\ll S E(b)\) for each of the two widths. Equation (1) follows from \(2D_\Delta-D_{\Delta/2}\). The exact finite square expansion then gives (2).

The same bound holds for a band centered at any real \(\xi\), uniformly even if \(\xi\) depends on \(S\). Translating \(F_a\) to \(F_a(\cdot-\xi)\) modulates its physical kernel by \(e^{i\xi(t-u)}\) or its conjugate, depending on the integration convention. The absolute value of the resulting double integral is at most \(D_a\), because \(w(t)|P(u)|^2K_a(t-u)\) is nonnegative. Applying this to the two widths gives
\[
 \sup_{\xi\in\mathbb R}
 \left|\sum_{m,n\le S}\Phi_\Delta(\log(m/n)-\xi)C_{mn}\right|
 \ll S E(b).
\]
In particular, any fixed finite collection of such separated bands costs \(O(S E(b))\), with the constant proportional to their number. This estimate alone gives no uniform bound for all the separated bands together when their number grows with \(S\).

## Reciprocal energy of the actual inverse

Write \(\mathbf1*(\mu f)=\delta+v\) for the Dirichlet coefficients of \(\zeta M\), where \(\delta\) is the convolution unit and \((\mu f)(d)=\mu(d)f(\log d/L)\). On \(n\le S^\lambda\), the plateau gives \(v(n)=0\). With \(r=\lfloor1/\lambda\rfloor\), the inverse through \(S\) has \(q_n=\sum_{j=0}^{r}(-v)^{*j}(n)\) for \(n\le S\), since the next convolution power vanishes there.

For \(n>1\), Fourier inversion bounds \(|v(n)|\) by \((2\pi)^{-1}\int|\widehat f(u)|B_u(n)\,du\). At \(n=1\) the same majorant bounds \(v(1)=0\). For each fixed \(j\ge1\), let \(V=B_{u_1}*\cdots*B_{u_j}\). This majorant is positive and multiplicative. Writing \(\tau=1+\max_i|u_i|\), for \(e\ge1\) the prime-power contributions satisfy
\[
 V(p^e)\ll_j d_j(p^e)\min(1,\tau\log p/L).
\]
Every composition of \(e\) uses at least one nontrivial local factor, and each other local factor is at most 2. Here \(d_j\) is the \(j\)-fold divisor function. Since \(\sum_{e\ge1}d_j(p^e)^2/p^e\ll_j 1/p\), the prime split in (4) gives \(\sum_{n\le S} V(n)^2/n\ll_j(2+\tau)^{O_j(1)}\). Minkowski against the \(j\) Schwartz densities \(|\widehat f(u_i)|\) bounds the reciprocal square energy of \(v^{*j}\). Adding the convolution unit and the fixed finite number of powers proves \(\sum_{n\le S}|q_n|^2/n\ll_f1\). Restriction to the middle preserves this bound.

## Shift ranges

On \(n\asymp X\), the band with weight exactly one reaches \(|m-n|\asymp X S^{-0.52}\), up to fixed constants. Near \(X\asymp S\) this gives order \(S^{0.48}\). If an absolute pair bound is available for the existing mask \(|m-n|\ll S/X+X(\log S)^2/S\), it can be retained in (2) by masking those pairs as well, since \(|1-\Phi_\Delta|\le1\). The \(S/X\) radius is larger at the lower end of the middle. The new radius overtakes it for \(X\gg S^{0.76}\).

More generally one may take \(\ell=S^{1/2+\nu+\epsilon}\) for any fixed \(0<\epsilon<0.1\), by averaging \(a\) in \((1/2-\epsilon/3,1/2+\epsilon/3)\). The inverse frequency spacing is \(O(S^{1/2+\nu+\epsilon/3})\). After multiplication by \(M\), the freezing error is \(O(S^{-1/4+3\nu/2+7\epsilon/6}/L)\) and the approximate functional equation error is \(O(S^{-1/4+\nu/2+\epsilon/6})\). Both exponents are negative in this range. This form reaches shifts of order \(S^{0.499-\epsilon}\) near \(X\asymp S\). The conclusion is a signed band estimate. The cross-frequency sum in (2) still requires a uniform upper bound.
