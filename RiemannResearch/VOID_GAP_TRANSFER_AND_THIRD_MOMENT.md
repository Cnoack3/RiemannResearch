# From signed-contour voids to actual consecutive gaps

Fix a contour base \(A>0\) below the first positive ordinate. Enumerate all occurrences of nontrivial zeros with \(0<\gamma\le T\) in increasing order, with repetition, as \(\gamma_1,\ldots,\gamma_N\). Put \(\gamma_0=0,\ \gamma_{N+1}=T,\ \lambda=\log T/(2\pi),\ L=T\lambda\). All limits use \(T\to\infty\) and fixed unfolded widths. For sufficiently large \(T\), \(N>0\) and \(N/L\to1\).

## The finite identity and its derivative

Write \(g_i=\lambda(\gamma_{i+1}-\gamma_i)\) for \(0\le i\le N\). A uniformly translated window contributes to the repository's void only if the whole forward interval fits below \(T\). In a gap of physical length \(\ell\), the eligible starts occupy length \((\ell-q/\lambda)_+\). The signed prefix equals the inclusive occurrence count. The endpoint conventions change only a finite set of starts. Thus
\[
 V_T(q)=L^{-1}\sum_{i=0}^N(g_i-q)_+,\qquad
 V'_{T,+}(q)=-L^{-1}\sum_{i=0}^N{\bf1}_{g_i>q}.
\]
A hinge at equality contributes zero to the right derivative. For \(N\ge1\) set
\[
 S_T(q)=N^{-1}\sum_{i=1}^{N-1}{\bf1}_{g_i>q},\qquad
 B_T(q)={\bf1}_{g_0>q}+{\bf1}_{g_N>q}.
\]
Then \( (N/L)S_T(q)=-V'_{T,+}(q)-B_T(q)/L\) exactly. Normalizing by \(N-1\) instead multiplies \(S_T\) by \(N/(N-1)\) for \(N>1\).

Each hinge is convex. For \(0<d<q\),
\[
 \frac{V_T(q)-V_T(q-d)}d\le V'_{T,+}(q)
 \le\frac{V_T(q+d)-V_T(q)}d .
\]
If the pointwise limit on positive strikes is \(D\), take the lower and upper limits at fixed \(d\), then send \(d\downarrow0\). At every differentiability point, \(V'_{T,+}(q)\to D'(q)\) and \(S_T(q)\to-D'(q)\). This proof permits kinks at the strike for every finite \(T\).

Suppose each of the three sampled void values has error at most \(\varepsilon\) relative to \(D\). With \(\omega=\sup_{|x-q|\le d}|D'(x)-D'(q)|\), the mean value theorem gives
\[
 |V'_{T,+}(q)-D'(q)|\le 2\varepsilon/d+\omega.
\]
The exact boundary identity consequently yields
\[
 |S_T(q)+D'(q)|\le \frac{L}{N}(2\varepsilon/d+\omega)
   +\left|1-\frac LN\right|\,|D'(q)|+\frac{B_T(q)}N .
\]

## The sine target and the zero-gap atom

Let \(K(x,y)=\sin(\pi(x-y))/(\pi(x-y))\), extended by continuity on the diagonal. The Fredholm expansion of \(K_q\) on \([0,q]\) gives \(D(q)=\det(I-K_q)\). For the unit-intensity stationary sine process, the Palm inversion formula gives \(D(q)=\mathbb E^0(G-q)_+\) for the next gap \(G\). One way to see this is to partition the line into consecutive gaps and use Campbell's formula to count the length of eligible starts per unit length. Therefore \(-D'_+(q)=\mathbb P^0(G>q)\). The reduced Palm factorial densities are continuous and absolutely continuous in position. They give probability zero to a point at any prescribed \(q>0\). Local finiteness and simplicity give \(G>0\) almost surely. Accordingly the Palm survival is continuous at positive strikes and tends to one at the origin. Equivalently \(D(0)=1\) and \(D'(0+)=-1\).

There is also a direct determinant proof of the derivative on the sine side. For \(k\ge1\), apply the fundamental theorem of calculus to the moving box. The \(k\) face integrals agree by symmetry, so
\[
 b_k'(q)=\frac1{(k-1)!}\int_{[0,q]^{k-1}}
 \det[K(x_i,x_j)]_{i,j\le k}\big|_{x_k=q}\,d\mathbf x .
\]
Its absolute value on \(0\le q\le Q\) is at most \(Q^{k-1}/(k-1)!\). Uniform convergence of the derivative series on compact intervals justifies termwise differentiation, including the right derivative at zero. In each face determinant the anchor diagonal is one. Taking its Schur complement gives the kernel \(K(x,y)-K(x,q)K(q,y)\). Reflection \(x\mapsto q-x\) identifies it with the usual reduced sine Palm kernel anchored at zero. Hence \(-D'(q)=\det(I-K^0_{[0,q]})\), the reduced Palm void. In particular \(-D'(0+)=1\). This supplies the model differentiability premise of the Lean transfer directly on paper.

For the actual zeros the finite zero-gap mass is
\[
 Z_T=N^{-1}\#\{1\le i<N:g_i=0\}=N^{-1}\sum_\tau(m_\tau-1).
\]
For each \(q>0\), \(0\le Z_T\le (N-1)/N-S_T(q)\). Passing first to a limit superior in \(T\), then to \(q\downarrow0\), gives \(Z_T\to0\). The assertion concerns the proportion of consecutive ties. The ordered collision count \(\sum_\tau m_\tau(m_\tau-1)\) weights a cluster differently. A sparse sequence of growing clusters can separate the two estimates in general.

For the actual zeros, Fujii's fixed-width bound supplies the extra integrability needed to control ordered collisions as well. Fix any \(q_*>0\) and use its clipped count \(C_*\). For large \(T\), integration of the contributions entirely at one height in \(C_*^3\) gives \(\mathbb E C_*^3\ge(q_*/L)\sum_\tau m_\tau^3\). Thus \(\sum_\tau m_\tau^3/N=O_{q_*}(1)\) by the same dyadic Fujii argument given below. Since \(\sum_{m_\tau\ge2}m_\tau/N\le2Z_T\), Cauchy–Schwarz yields
\[
 \frac1N\sum_\tau m_\tau(m_\tau-1)
 \le \left(\frac1N\sum_\tau m_\tau^3\right)^{1/2}
     \left(\frac1N\sum_{m_\tau\ge2}m_\tau\right)^{1/2}
 = O_{q_*}(\sqrt{Z_T}).
\]
This paper corollary uses only a bounded third window moment for the upgrade, independently of the sine value of that moment.

## Fixed-order Bonferroni criterion

Choose \(t\) uniformly on \((0,T]\), put \(h=q/\lambda\), and use the clipped signed count
\[
 C_T(t)=\operatorname{primePrefix}(A,\min(T,t+h))-\operatorname{primePrefix}(A,t)
       =N(\min(T,t+h))-N(t).
\]
It is a nonnegative integer, even though its contour representation contains signs. Set \(p_T=\mathbb P(C_T=0)\) and \(b_{T,k}=\mathbb E\binom{C_T}{k}\). The contained and clipped voids agree on starts below \(T-h\), up to endpoints. In particular \(0\le p_T-V_T(q)\le\min(1,h/T)\). This comparison is for the probability of an event.

For \(n\ge1\), \(\sum_{k=0}^r(-1)^k\binom nk=(-1)^r\binom{n-1}r\), and for \(n=0\) the sum is one. Expectation gives
\[
 \sum_{k=0}^{2m+1}(-1)^k b_{T,k}\le p_T\le
 \sum_{k=0}^{2m}(-1)^k b_{T,k}.
\]
The stationary sine coefficient is
\[
 b_k(q)=\frac1{k!}\int_{[0,q]^k}\det[K(x_i,x_j)]\,d\mathbf x,\qquad b_0(q)=1 .
\]
The matrix is the Gram matrix of unit vectors \(\xi\mapsto e^{2\pi i x_j\xi}\) in \(L^2[-1/2,1/2]\). Positivity and Hadamard give \(0\le b_k(q)\le q^k/k!\). Hence both parity truncations tend to the same Fredholm series. At fixed \(m\), convergence of the finitely many \(b_{T,k}\) passes through the bounds. Let \(m\to\infty\) afterwards. This proves \(p_T,V_T(q)\to D(q)\) from convergence at each fixed order. The criterion addresses one interval at a time. Joint laws of multiple gaps require further observables.

## The arithmetic estimate at order three

Write \(p_j(q)=\operatorname{tr}(K_q^j)\), with \(p_1=q\). The first stationary coefficients are \(b_1=q\), \(2b_2=q^2-p_2\), and
\[
 6b_3=q^3-3q\,p_2+2p_3,\qquad
 p_3=\int_{[0,q]^3}K(x,y)K(y,z)K(z,x)\,dx\,dy\,dz .
\]
These formulas follow by expanding the two- and three-dimensional determinants. Equivalently, in the ordering \(x<y<z\), put \(u=y-x,\ v=z-y\). Then
\[
 b_3(q)=\int_{u,v>0,\ u+v<q}(q-u-v)
 [1-K(u)^2-K(v)^2-K(u+v)^2+2K(u)K(v)K(u+v)]\,du\,dv ,
\]
where \(K(u)=\operatorname{sinc}(\pi u)\).

Each label contributes to \(C_T(t)\) on \([\gamma_i-h,\gamma_i)\cap(0,T]\), up to null endpoints. For all sufficiently large \(T\), \(h<A\). The intersection for three ordered labels has length \((h-(\gamma_k-\gamma_i))_+\), including coincidences. Fubini over a finite sum gives the exact clipped third moment
\[
 b_{T,3}=\frac1T\sum_{1\le i<j<k\le N}(h-\gamma_k+\gamma_i)_+
       =\frac1L\sum_{1\le i<k\le N}(k-i-1)
          (q-\lambda(\gamma_k-\gamma_i))_+ .
\]
The two outer ranks are sufficient to compute the statistic. Ordinary pair correlation drops the factor \(k-i-1\), which depends on all the labels between the endpoints. A height of multiplicity \(m\) contributes \(q\binom m3/L\) through triples entirely at that height. For \(\tau<\sigma\) the terms with exactly two equal heights have multiplicity \(\binom{m_\tau}{2}m_\sigma+m_\tau\binom{m_\sigma}{2}\). These terms are present in the signed count.

On the arithmetic side let \(\Phi_3(c)=c(c-1)(c-2)\). The exact target at each fixed \(q>0\) is
\[
 \frac1T\int_0^T\Phi_3(C_T(t))\,dt=q^3-3q\,p_2(q)+2p_3(q)+o_q(1).
\]
The intensity is already available, since \(\mathbb EC_T=Nh/T\) eventually. A separate second-order comparison asks for \(\mathbb E[C_T(C_T-1)]\to q^2-p_2\). In the repository it is equivalent, after adding the first moment, to the signed-window square comparison and includes the distinct-label collision mass. Even granting this comparison, one new scalar per \(q\) is required at order three. In factorial cumulant form it is
\[
 \mathbb E\Phi_3(C_T)-3\,\mathbb E[C_T(C_T-1)]\,\mathbb E C_T
                    +2(\mathbb E C_T)^3 \ \longrightarrow\ 2p_3(q).
\]

### Removing the absolutely convergent right-edge increment

At frequency zero the repository's signed rectangle is the right-edge prime series minus the upward left edge plus the bottom-minus-top horizontal correction. Use the real parts and the same right-limit convention as the prefix. Denote the increment of the right-edge contribution across the clipped window by \(R_T(t)\), extending the prefix contributions by zero below \(A\). For regular endpoints write \(b=\min(T,t+h)\). When \(t,b\ge A\), the kernel in the increment is the integral of \(e^{-is\log n}\) from \(t\) to \(b\). For a crossing of \(A\), replace the lower bound by \(A\). Thus
\[
 |R_T(t)|\le \frac h{2\pi}\sum_{n\ge2}\frac{\Lambda(n)}{n^2}=O(h).
\]
The same bound follows at a singular upper endpoint by the right limit. Define \(Y_T=C_T-R_T\), the remaining signed increment. The exact polynomial identity is
\[
 \Phi_3(C_T)-\Phi_3(Y_T)
 =R_T(3C_T^2-6C_T+2)+R_T^2(3-3C_T)+R_T^3 .
\]
For fixed \(q\), Fujii's bound gives \(\mathbb E C_T^2=O_q(1)\). To apply the dyadic estimate to this normalization, on \([U,2U]\subset[0,T]\) with \(U\ge3\) use \(h\le2\pi q/\log U\), dominate by the longer forward count, and sum the dyadic lengths. The bounded initial interval contributes \(O_q(1/T)\). Clipping only decreases the count. Consequently \(\mathbb E\Phi_3(C_T)=\mathbb E\Phi_3(Y_T)+O_q(h)\). This proves that the absolutely convergent right-edge increment is negligible for this fixed-width cubic and isolates the required asymptotic for the signed left and horizontal increments together. Separate estimates that take absolute values of those increments lose the cubic main term.

An equivalent number-theoretic target can be stated with \(S(t)=\arg \zeta(1/2+it)/\pi\). Grant the second factorial comparison and write \(X_T(t)=S(t+h)-S(t)\). Riemann–von Mangoldt gives \(C_T(t)=q+X_T(t)+o(1)\) uniformly on \([\eta T,T-h]\) for each fixed \(\eta>0\). Here the smooth counting term changes by \(h\log(t/2\pi)/(2\pi)+O_\eta(h^2/T)\) and the remainder is \(O_\eta(1/T)\). For the complement, the fixed-width sixth-moment bound for counts and Fujii's bound for \(X_T\) control cubic contributions by \(O_q(\sqrt{\eta+h/T})\) via Cauchy–Schwarz. Uniform moments on \((0,T]\) follow by the dyadic partition just described, with bounded initial heights handled separately. Letting \(T\to\infty\) and then \(\eta\downarrow0\) transfers the centered cubic. Using \(\mathbb EC_T\to q\) and \(\mathbb EC_T^2\to q^2+q-p_2\), the missing third factorial comparison is therefore equivalent on paper to
\[
 \frac1T\int_0^T [S(t+h)-S(t)]^3\,dt
       \longrightarrow q-3p_2(q)+2p_3(q),\qquad h=2\pi q/\log T.
\]
Fujii bounds the size of this observable. Its signed value on the microscopic scale is the additional arithmetic content.

In an explicit-formula approach using three-level correlation, the necessary test is the translation-invariant interval-overlap function \(H_q(u,v)=(q-\operatorname{diam}\{0,u,v\})_+\). In the convention \(\widehat f(\xi)=\int e^{-2\pi i x\xi}f(x)\,dx\), its Fourier transform is \(W_q(\xi)W_q(\eta)W_q(-\xi-\eta)\), where \(W_q=\widehat{\mathbf1_{[0,q]}}\). This follows by writing \(H_q=\int\mathbf1_I(z)\mathbf1_I(z+u)\mathbf1_I(z+v)\,dz\). Its Fourier support extends beyond \(|\xi|+|\eta|+|\xi+\eta|<2\), the classical Rudnick–Sarnak range for zeta under RH. That result supplies restricted smooth tests. To use it for \(H_q\) one additionally needs the signed contribution outside the supported region, with the correct limiting value, or an independent estimate of the same window statistic. Fixed-order moment bounds control sizes, while this question asks for the asymptotic constants. Orders \(k\ge4\) each require their corresponding fixed-width factorial comparison.


## Quantitative and countable formal interfaces

The normalized finite error is now exposed by
`consecutiveSurvival_error_identity`,
`consecutiveSurvival_error_of_slope`, and
`consecutiveSurvival_derivative_modulus` in
[ActualVoidGapTransfer](Analysis/ActualVoidGapTransfer.lean).
Writing \(R=L/N\) and \(v=D'(q)\), the signed identity retained before
taking absolute values is
\[
 S_T(q)+v=-R(V'_{T,+}(q)-v)+(1-R)v-B_T(q)/N.
\]
The boundary term is the actual sum of two indicators; its upper bound
\(2/N\) is optional. The unfolded right-slope theorem directly rescales
`primeVoidFraction_rightSlope`.

The arithmetic void premise can be restricted to positive rational widths.
`unfoldedVoid_tendsto_of_rational` uses monotonicity and continuity of the
target to extend it to all positive real widths.
`consecutiveSurvival_of_rational_sineWindowMoments` assembles the countable
fixed-order factorial criterion and the slope transfer. Its model hypotheses
are explicitly `ContinuousOn sineFredholmVoid (Ioi 0)` and
`HasDerivAt sineFredholmVoid v q`, with \(q>0\). Neither hypothesis is an
arithmetic zeta assertion. The moving-box argument above supplies them on
paper; it is not a new formal proof of model differentiability.

For a finite comparison, put
\[
 \Delta_m(T,h;q)=\sum_{k=0}^{2m+1}|b_{T,k}(h)-b_k(q)|,\qquad
 P_r(q)=\sum_{k=0}^{r}(-1)^k b_k(q).
\]
The new `primeVoidFraction_bonferroni_error` proves
\[
 P_{2m+1}(q)-\Delta_m-h/T
 \le V_T(q)\le P_{2m}(q)+\Delta_m,
 \qquad h=q/\lambda.
\]
The enclosure width is exactly
\(b_{2m+1}(q)+2\Delta_m+h/T\), hence at most
\[
 \frac{q^{2m+1}}{(2m+1)!}+2\Delta_m+h/T.
\]
The last estimate is `sineBonferroni_enclosure_width`. Its proof requires no
arithmetic convergence premise.

On paper, the absolute Fredholm tail also gives
\[
 |V_T(q)-D(q)|\le
 \Delta_m(T,h;q)+
 \sum_{k=2m+1}^{\infty}\frac{q^k}{k!}+h/T.
\]
This supplies the three sampled void errors in the derivative estimate.
Taking \(T\to\infty\) for fixed \(m\), then \(m\to\infty\), needs no estimate
at a growing arithmetic order.

Differentiating the anchored moving-box coefficient once more gives, for
\(k\ge2\),
\[
 b_k''(q)=\frac1{(k-2)!}
   \int_{[0,q]^{k-2}}\det K[0,q,x_1,\ldots,x_{k-2}]\,d\mathbf x.
\]
The Gram bound gives \(|b_k''(q)|\le q^{k-2}/(k-2)!\), so the derivative
series converges uniformly on compact positive intervals and
\(|D''(q)|\le e^q\). Thus one may use
\(\omega_q(d)\le e^{q+d}d\) for \(0<d<q\).
At zero use the right derivative: the repository's extension to negative
widths is constant one and is not two-sided differentiable at zero.

## The isolated third factorial-cumulant obligation

[PrimeWindowThirdFactorialMoment](Analysis/PrimeWindowThirdFactorialMoment.lean)
defines
\[
 H_{3,T}(q)=6b_{T,3}-6b_{T,1}b_{T,2}+2b_{T,1}^{\,3}.
\]
`windowBinomialMoment_three_iff_thirdFactorialCumulant` proves that, given
convergence of orders one and two to their stated sine coefficients,
order-three convergence is equivalent to convergence of this expression to
\(6b_3-6b_1b_2+2b_1^3\). The pointwise declaration
`stationarySineGram_third_connected` isolates the cycle
\(2K_{12}K_{23}K_{13}\). Its integrated model value is \(2p_3(q)\), as computed
above. No arithmetic provider of this limit is supplied.

The same module proves `abs_fallingCubic_sub_edge_le`: for \(c\ge0\) and
\(|r|\le\rho\),
\[
 |\Phi_3(c)-\Phi_3(c-r)|
 \le \rho(3c^2+6c+2)+\rho^2(3+3c)+\rho^3.
\]
Consequently, if \(m_j=T^{-1}\int_0^T C_T(t)^jdt\) and
\(|R_T(t)|\le\rho_T\), integration yields on paper
\[
 \left|b_{T,3}-\frac1{6T}\int_0^T\Phi_3(C_T-R_T)\,dt\right|
 \le\frac{\rho_T}{6}(3m_2+6m_1+2)
      +\frac{\rho_T^2}{2}(1+m_1)+\frac{\rho_T^3}{6}.
\]
The existing uniform right-edge bound makes \(\rho_T=O_q(1/\log T)\).
A bounded normalized second moment suffices for this particular error to
vanish. That boundedness must be supplied when invoking the averaged
consequence; the new Lean inequality itself is pointwise.

For an alternative arithmetic formulation, define the unmarked occurrence
sum \(S_T(u)=\sum_j e^{iu\gamma_j}\). Inclusion-exclusion over labels gives
the exact identity
\[
 \sum_{\substack{i,j,k\\\text{pairwise distinct}}}
 e^{i(u\gamma_i+v\gamma_j-(u+v)\gamma_k)}
 =S_T(u)S_T(v)S_T(-u-v)
  -|S_T(u)|^2-|S_T(v)|^2-|S_T(u+v)|^2+2N.
\]
This identity is recorded here on paper. It exhibits the additional
phase-sensitive cubic observable, with all tied labels retained. A direct
nonzero-frequency prime rectangle can carry horizontal marks; their removal
requires its own theorem. The frequency-zero count-increment formulation
used in the checked criterion avoids that additional substitution.

**Open arithmetic premises.** The unrestricted order-two sine comparison,
the connected third-order comparison, and every higher fixed order remain
open. An upper moment bound supplies size control, not their sine constants.
The resulting theorem concerns the one-gap marginal. A full sine process or
joint gap-block law requires additional joint observables.

## Sources

- [Published finite void slope and moment modules](https://github.com/Cnoack3/RiemannResearch/commit/d8342d2dcded40fb0695c8013a7229514d6d972a).
- [Arias de Reyna and Rodgers, §§5.2–5.4](https://arxiv.org/html/2311.13441v2#S5.SS2). Palm spacings, Fujii's moment bound, and equivalences of the full GUE hypothesis.
- [Schubert and Venker, *Empirical spacings of unfolded eigenvalues*](https://doi.org/10.1214/EJP.v20-4436). Fredholm representation of the Gaudin spacing law.
- [Rudnick and Sarnak, *The n-level correlations of zeros of the zeta function*](https://www.math.tau.ac.il/~rudnick/papers/RudnickSarnakCRAS1994.pdf). Fourier-support restriction in Theorem 1.2.
