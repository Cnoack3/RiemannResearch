# Legal tail-mean capacity closure update

**Current status, December 18 (Pacific).** The new inverse polynomials produce explicit finite trials from two-step witnesses. The boundary estimate improves the quarter-interval constant. Independent saturation remains open.

## Constructive inversion of the dilation difference

The linear taper and telescoping proof follow the user-provided argument
after commit 9f46bf47. Assume \(0<b<1\) and write \(u=1,\ T=cD_b,\ e=u-Tu-x,\ \varepsilon=\|e\|\),
\(r=\sqrt b,\ q=|c|r\). These are error transfers for a supplied \(x\).
**Open.** Produce inputs of arbitrarily small error independently of RH, or
equivalently prove saturation by other means. No residue trials are used.

### Two explicit polynomials

For \(f(0)=0\), put \(P_m(f)x=\sum_{j<m}f(m-j)T^jx\) and
\(\Delta f(k)=f(k)-f(k-1)\). Exact telescoping gives
\[
 f(m)u-P_m(f)x=T P_m(\Delta f)u+P_m(f)e.
\]
One may put mass at time zero by replacing the left endpoint coefficient
\(f(m)\) with \(f(m+1)\) and the first term on the right with
\(P_{m+1}(\Delta f)u\). For \(q=1,\ b<1\), let \(A=(1+r)/(1-r)\).
The pairing at lag \(j\ge0\) is \((cb)^j\).
The finite energy estimate for nonnegative weights \(g\) retains a boundary term
\[
 \|v\|^2+r|\langle u,v\rangle|^2\le A\sum_{k=1}^m g(k)^2,\qquad v=P_m(g)u.
\]

* With \(f(k)=k/m\), \(m>0\), the averaging term is \(m^{-1}\sum_{k=1}^mT^ku\).
  The norm bound is \(\sqrt{A/m}+(m+1)\varepsilon/2\). When \(cb=r\)
  the exact squared norm of the averaging term is
  \[
  \frac{(1-r^2)m-2r(1-r^m)}{(1-r)^2m^2}.
  \]
  At \(r=1/2\) this becomes \((3m-4+4\cdot2^{-m})/m^2\).
* With \(f(k)=k(k+1)/((m+1)(m+2))\), the residual probabilities on
  \(j=0,\ldots,m\) are \(2(m+1-j)/((m+1)(m+2))\). The norm bound is
  \[
  \sqrt{A\,\frac{2(2m+3)}{3(m+1)(m+2)}}+\frac m3\varepsilon.
  \]
  The squared-weight sum is minimal among real profiles with the same support,
  endpoints and coefficient sum. The exact excess is the sum of squares of
  the differences of the increments. This optimizes this energy estimate
  at that budget. It makes no global optimality claim for the true Gram norm.
  For a positive error budget \(\varepsilon\), the integer
  \(m=\lfloor(3A/\varepsilon^2)^{1/3}\rfloor\) gives
  \(\|u-P_m(f)x\|^6\le9 A^2\varepsilon^2\), including \(m=0\).

### Integer choice for the linear estimate

For \(\varepsilon>0\) let \(t^3\varepsilon^2=A,\ t>0\). The continuous
bound \(F(s)=\sqrt{A/s}+(s+1)\varepsilon/2\) has the exact excess
\[
 F(s)-F(t)=\frac{s\varepsilon}{2}
 \left(\sqrt{t/s}-1\right)^2\left(2\sqrt{t/s}+1\right),\qquad
 F(t)=\frac{(3t+1)\varepsilon}{2}.
\]
The secant sign on either side of \(t\) proves that the best positive
integer bound is \(\min(F(k),F(k+1))\) with \(k=\max(1,\lfloor t\rfloor)\).
This comparison optimizes the displayed linear estimate. The exact
geometric correction above can lower the error further.

### Endpoint correction and true finite optimality

For \(cb=r\) the unnormalized best noiseless residual has endpoint
weights \(1,1\) and interior weights \(1-r\) on \(0,\ldots,m\), \(m\ge1\).
The sum is \(D_m=(1-r)m+1+r\). The inverse coefficients in reverse order
are \(f(j)=((1-r)j+r)/D_m\) for \(1\le j\le m\). At \(m=0\) take the
zero polynomial. The exact residual vector before normalization satisfies
\(v_0=(1+r)u\), \(v_{m+1}=u-rTu+Tv_m\). Each of its pairings against
\(T^j u,\ 0\le j\le m\), is \(1+r\), so it is orthogonal to the span
of the first \(m\) differences. At zero input noise, the minimum squared error
among real inverse polynomials of degree below \(m\) is \((1+r)/D_m\). At nonzero noise one obtains
\[
 \|u-P_m(f)x\|\le\sqrt{(1+r)/D_m}+\tfrac m2\varepsilon.
\]
At \(b=1/4,\ c=2\) this reads \(\sqrt{3/(m+3)}+m\varepsilon/2\).
The quadratic taper uses a smaller amplification budget. The two estimates
can be compared at any given horizon and tolerance.

### Coefficients and rational denominators

For \(x=\sum_{i=1}^n d_iG(a_i)\), set \(S=\sum_i d_i a_i\) and
\(w_j=f(m+1-j)c^j\) at length \(m+1\). The exact trial is
\[
 \sum_{j=0}^m\sum_i w_j d_iG(a_i b^j)
 -\sum_{j=1}^m w_j S G(b^j).
\]
The correction disappears if \(S=0\). For \(a_i=A_i/D_i,\ b=U/V\),
put \(N=A_i U^j,\ Q=D_i V^j,\ g=\gcd(N,Q)\). The reduced numerator and
denominator are \(N/g,Q/g\). If each \(D_i\mid L\), all denominators divide
\(LV^m\), including the correction denominators. This is an upper bound
on a common denominator. Under pairwise cross-coprimality the main terms
realize the unreduced denominators. For the quarter dilation the latter
grow as \(D_i4^j\) and are already reduced if \(A_i\) is odd and coprime
to \(D_i\).

The grouped list has \((m+1)n+m\) entries and coefficient mass
\[
 H=\sum_i |d_i|\sum_{j=0}^m |w_j|+ |S|\sum_{j=1}^m |w_j|.
\]
At any cutoff \(B\), using any unbounded supply of primes and any \(Q_0\ge1\),
a trial with distinct prime denominators above \(B\) differs from this vector
by at most \(H/Q_0\). Add that quantity to the norm bound. This step imposes
no upper bound on the chosen primes. For an additional budget \(\eta>0\),
take \(Q_0=\max(1,H/\eta)\). More directly, for a positive input budget
\(\varepsilon\), every positive final tolerance \(t\) satisfying
\(9 A^2\varepsilon^2<t^6\) is attainable over the given prime supply.
The difference between \(t\) and the actual polynomial error pays for rounding.

### Projection and strict contraction

Assume \(x\in V\), the continuous Nyman closed span. Write
\(z=u-P_V u,\ \delta=\|z\|^2=1-C_*,\ s=\Re\langle z,e\rangle\).
Dilation invariance gives
\[
 \|z-Tz\|^2+(1-q^2)\delta=2s.
\]
At positive critical normalization the boundary vector \(w=u-rTu\) is
orthogonal to the range of \(T\), has squared norm \(1-r^2\), and
\(\Re\langle w,z-Tz\rangle=(1-r)\delta+rs\). Therefore
\[
 ((1-r)\delta+rs)^2\le2(1-r^2)s,\qquad
 (1-r)^2\delta^3\le4(1+r)^2\varepsilon^2 .
\]
At the quarter dilation this improves the old factor \(64\) to \(36\).
Keeping the cross term yields \(\delta^3\le (6-2\delta)^2\varepsilon^2\).
These bounds apply to the distance. They do not assert that a given
finite polynomial realizes the projection.

For \(q<1\), the unweighted sum \(y_m=\sum_{j<m}T^j x\) satisfies
\[
 u-y_m=T^m u+\sum_{j<m}T^j e,\qquad
 \|u-y_m\|\le q^m+\frac{1-q^m}{1-q}\varepsilon,
 \qquad (1-q)^2\delta\le\varepsilon^2 .
\]

## Critical dilation differences

Put \(D_b f(t)={\bf1}_{t\le b} f(t/b)\), \(0<b<1\), and \(d^2=1-C_*\).
For a complex coefficient \(c\) with \(|c|\sqrt b\le1\) and a physical
Nyman trial \(x\), define \(e=1-cD_b1-x\). The physical error for this
target controls the actual capacity deficit:
\[
 |1-cb|^4(1-C_*)^3\le 4\|e\|^2.
\]
The trial may lie anywhere in the continuous closed span. Finite proper
rational generators qualify. At \(b=1/4,\ c=2\), the target is \(-1\)
on \((0,1/4]\) and \(+1\) on \((1/4,1]\), giving
\((1-C_*)^3\le64\|e\|^2\).

Write \(v=P_V1,\ r=1-v,\ T=cD_b\). Dilation preserves \(V\), so
\(\langle r,e\rangle=\langle r,r-Tr\rangle\). The exact signed identity is
\[
 \|r-Tr\|^2=(|c|^2 b-1)d^2+2\Re\langle r,e\rangle .
\]
Also \(\langle1,r\rangle=d^2\) and \(\langle1,D_b r\rangle=b d^2\).
Cauchy–Schwarz first gives \(|1-cb|d^2\le\|r-Tr\|\), then gives the displayed
bound after squaring and cancelling when \(d>0\). At the critical value
\(|c|\sqrt b=1\), the first term of the signed identity vanishes exactly.
For comparison, approximating 1 by \(y\) yields the admissible filtered
trial \(y-cD_b y\) with error at most \((1+|c|\sqrt b)\|1-y\|\).
For any prescribed unbounded supply of primes and any lower cutoff on
the denominators, the published prime-trial closure theorem permits one
proper numerator per distinct prime. With \(1-cb\ne0\), membership
of the two-step target in that closure is equivalent to RH. The numerators
are unrestricted in this equivalence. Neither RH nor simplicity is an
assumption of the forward implication.

**Sharpness of the exponent on paper.** In the model invariant hyperplane
orthogonal to \(t^{s-1}\), \(s=1/2+u\), \(u>0\) real, let
\(\delta=2u/(1/2+u)^2\). Direct projection gives squared distances
\(\delta\) for 1 and \(E=\delta(1-b^u)^2\) for the critically filtered
target \(c=b^{-1/2}\). Thus \(E/\delta^3\to(\log b)^2/64\).
Wolfram checked this scalar limit. No estimate \(\delta\le K_b E^\alpha\)
with \(\alpha>1/3\) holds uniformly for these model spaces. This places
a limit on arguments using only dilation invariance and projection.

**Bounded numerators for the signed quarter-interval target (paper).**
Take \(b=1/4,c=2\) in the capacity estimate. Let a finite trial use proper
reduced fractions with numerators at most \(B\ge2\), put \(h=1/B\), and
group its coefficients by exact denominator, with total \(C_j\) at \(j\).
Write \(A\) for the parameter-weighted slope. In reciprocal coordinates
the target jumps from \(1\) to \(-1\) at 4. The right residual on the
first cell is \(1-A\); its left-minus-right differences at 2 and 4
are \(J_2=A-C_2\) and \(J_4=2+A-C_2-C_4\).
These formulas use the reduced-fraction jump identity and hold for complex
coefficients. Pairwise coprimality of distinct denominators prevents both
2 and 4 from being present. If 2 is absent, the sum of the first-cell
residual and \(J_2\) is 1. The inverse masses of the three disjoint cells
sum to \((1+h+8)/h\), so weighted Cauchy–Schwarz gives
\(E\ge1/(9B+1)\). If 4 is absent, \(J_4-J_2=2\). The four inverse
masses sum to \((2\cdot2^2+2\cdot4^2)/h=40/h\), giving
\(E\ge1/(10B)\). Hence every such coprime trial satisfies
\(E\ge1/(10B)\), and attaining \(E\le\varepsilon\) requires
\(B\ge1/(10\varepsilon)\). Here \(E\) is squared error against the signed
target. This floor concerns a restricted family of witnesses.

[Lean declarations](RH/NymanDilationDifference.lean).

**Remaining arithmetic obligation.** Find rational trials approximating
the two-step target in full physical norm, independently of RH. The
bound permits varying \(b,c\) when \(\|e\|/|1-cb|^2\to0\).
The earlier coprime jump estimates supply no such error estimate.

## Coprime reciprocal perturbations and endpoint concentration

The [exact integer-cell decomposition](RH/NymanIntegerCellEnergy.lean)
uses the slope \(A=\sum c_i b_i/d_i\) of the actual rational trial,
arbitrary complex coefficients, and \(0<h\le1/2\) with \(b_i h\le1\).
At \(k\ge2\) let \(x,y\) be the left and right residuals and set
\(u=k(k-h)/h,\ v=k(k+h)/h\). In addition to the first cell and the
integer-jump term, the full squared error contains exactly
\[
 \sum_{k\ge2}\frac{|v x+u y|^2}{uv(u+v)}
 +\int_{[1,\infty)\setminus\mathcal C_h}|R(s)|^2\,\frac{ds}{s^2},
\]
where \(\mathcal C_h\) is the union of the open cells.
Both series in the decomposition converge. At \(h=1/2\) the uncovered
set is countable and its integral vanishes. This width applies to all
unit-numerator trials.

The [two-denominator calculation](RH/NymanReciprocalPairEnergy.lean)
exhibits the loss in using jumps alone. Put
\(W_{p,q}=p g_{1/p}-q g_{1/q}\) with integers \(1<p<q\).
The parameter-weighted coefficient sum is zero. For coprime \(p,q\)
the jumps of \(aW_{p,q}\), up to a common sign, are
\(a(p{\bf1}_{p\mid k}-q{\bf1}_{q\mid k})\). Exactly,
\[
 \sum_{k\ge1}\frac{a^2(p{\bf1}_{p\mid k}-q{\bf1}_{q\mid k})^2}{k^2}
 =a^2\zeta(2)\bigl(2-2/(pq)\bigr).
\]
In physical coordinates \(W_{p,q}(t)=-qg_{p/q}(pt)\) almost everywhere,
with support in \((0,1/p]\). Dilation gives
\[
 \frac{\|W_{p,q}\|^2}{p}
 =\frac{\|g_{p/q}\|^2}{(p/q)^2}.
\]
The right side is continuous at each interior ratio. For \(q\ge2p\)
the trial is \(-ap\) throughout \((1/(2p),1/p)\); this interval alone
contributes \((1+ap)^2/(2p)\) to the affine error \(\|1-aW_{p,q}\|^2\).

A second choice gives a kernel-checked separation at every \(n\ge2\).
Take \(p=n^4,\ q=2p+1,\ a=1/n\). The jump energy is at most
\(2\zeta(2)/n^2\), while the affine error is at least \(n^2/2\).

**Consequence on paper.** Take \(q=2p+1\) and \(a=p^{-1/2}\). The integers
are coprime for every \(p\). The jump energy tends to zero, while the physical
squared norm tends to \(4\|g_{1/2}\|^2=\log 2\). Indeed \(2g_{1/2}(t)\)
is the indicator that \(\lfloor1/t\rfloor\) is odd. Its squared norm is
\(\sum_{j\ge0}(1/(2j+1)-1/(2j+2))=\log 2\).
For every continuous test on \([0,1]\), uniform continuity on the
shrinking support then gives
\[
 |aW_{p,2p+1}(t)|^2\,dt \ \rightharpoonup^*\ (\log 2)\delta_0 .
\]
The perturbations converge weakly to zero in \(L^2\) by Cauchy–Schwarz
on their shrinking support. The construction has no noninteger jumps.
It rules out a uniform reverse estimate of physical perturbation energy
by the integer-jump energy, even for two coprime reciprocal parameters.
These are explicit admissible perturbations. For actual least-squares
residuals, a separate estimate is needed to control energy at the endpoint.
The weak-* example assigns no value to their deficit.

**Remaining obligation.** Produce a rational sequence with full physical
error tending to zero, or prove an independent estimate excluding the
endpoint atom for the optimizers. For unit numerators the exact
decomposition identifies the additional term as the weighted squared cell
means. Existing rank-one and bilinear identities evaluate the same missing
coefficient. The factorial closed span and the product over actual zeros
with analytic multiplicity are already proved.

## A numerator obstruction for rational witnesses

Let \(a_i=b_i/p_i\) be proper reduced fractions, let \(c_i\) be arbitrary
complex coefficients, and put \(E=\|\mathbf1-\sum_i c_i g_{a_i}\|^2\).
Write \(C(d)=\sum_{p_i=d}c_i\), \(A=\sum_i c_i a_i\), and let \(R(u)\)
be the reciprocal residual. No coefficient moment is prescribed.

If \(0<v<1\) and every \(b_i v<1\), then at each positive integer \(k\)
\[
 R(k+v)-R(k-v)=-A+\sum_{p_i\mid k}c_i .
\]
The numerator condition isolates each jump even when the denominators are
arbitrarily large. It follows by Euclidean division of \(b_i k\) by \(p_i\).
The quotient gives the right floor value and divisibility decides whether
the left floor is one smaller. At \(k=1\) the left residual equals one.

Choose \(0<h\le1/2\) with every \(b_i h\le1\). Use the right cell at 1
and both cells at 2, 3 and 6, each of width \(h\). Write \(J_k\) for the
jump across \(k\). The two signed observations are exactly
\[
 R(1+h/2)-J_2=1-C(2),\qquad
 R(1+h/2)-J_2-J_3+J_6=1+C(6).
\]
The seven open cells are disjoint. A cell \((l,l+h)\) has reciprocal
mass \(h/[l(l+h)]\). The sum of the inverse masses is \(99/h+1\):
the first cell costs \((1+h)/h\) and each pair costs \(2k^2/h\).
Weighted Cauchy–Schwarz and the exact full-error integral give
\[
 \max\{|1-C(2)|^2,\ |1+C(6)|^2\}\le(99/h+1)E .
\]
Thus for \(B\ge2\) with \(b_i\le B\), omission of either denominator
forces \(E\ge1/(99B+1)\). This covers all prime-denominator trials and
all pairwise coprime denominator families. Increasing only the denominators
with bounded numerators can never give vanishing error. The earlier
endpoint bound \(E\ge1/P\) uses a bound on denominators and the zero
parameter-weighted moment. The reciprocal-only estimate remains useful
when every numerator is one. By continuity the same floor holds throughout
the closed complex span of any fixed such dictionary omitting two or six.
In particular the distance of one to the bounded-numerator prime dictionary
is at least \(1/\sqrt{99B+1}\). For a trial with error at most
\(\varepsilon\) in squared norm one must have
\(B\ge(1/\varepsilon-1)/99\).

[Lean declarations and guarded axiom reports](RH/NymanRationalJumpCost.lean).
Wolfram checked the inverse-mass sum and the signed cancellation. The
four disjoint groups also give a paper refinement
\[
 E/h\ \ge\
 |1-A|^2/(1+h)+|A-C(2)|^2/8+|A-C(3)|^2/18
 +|A-C(2)-C(3)-C(6)|^2/72 .
\]
This follows by weighted Cauchy–Schwarz on each pair separately.
When \(C(6)=0\), minimizing the right side over \(A,C(2),C(3)\)
gives \(1/(99+h)\); the imaginary parts contribute a nonnegative
quadratic form. The seven-cell relaxation alone therefore cannot improve
this constant for that case. Realizability of the minimizing values by
an entire trial would be a separate question.

**Open.** Produce unrestricted-numerator rational trials whose full
errors tend to zero, or establish the one-sided prime estimate at
unbounded centers. The numerator floor constrains the first route and
tends to zero as the numerator budget grows. The completed factorial span
and multiplicity-weighted zero product remain established.

**Verification.** The six public declarations above passed guarded axiom checks
with only `propext`, `Classical.choice`, and `Quot.sound`. The full project
checkpoint `job_AS7gp3PvvdjiEAT9uw-LGIwy5-GGVbx9` passed its source gate,
built `//:RiemannResearch` with BuildBuddy, and pushed the checked SHA
[`e148edb738e0e675b22557be354933b2a5d33fbd`](https://github.com/Cnoack3/RiemannResearch/commit/e148edb738e0e675b22557be354933b2a5d33fbd).
[Build receipt](https://app.buildbuddy.io/invocation/8f10f657-9e2c-4651-8565-d8de2097651f).

### All integer jumps and the zeta(2) distribution (paper proof)

The preceding six Lean declarations certify the seven-cell bound. Summing
over **all** integer jumps instead gives a stronger bound for pairwise
coprime reduced denominators. The infinite sum and its consequence below
are paper results; the jump identity and the full reciprocal energy
identity they use are in Lean.

Let \(D\) be the finite set of distinct denominators, let \(C_d\) be the
sum of coefficients at \(d\), and retain the actual slope \(A=\sum_i c_i a_i\).
For \(0<h\le1/2\) and \(b_i h\le1\), each interval \((k-h,k)\) and
\((k,k+h)\) has constant residual. The right interval at 1 contributes
\(h|1-A|^2/(1+h)\). For each \(k\ge2\), weighted Cauchy–Schwarz on the
two intervals at \(k\) gives at least
\(h|A-\sum_{d\mid k,\ d\in D}C_d|^2/(2k^2)\), since their inverse
masses add to \(2k^2/h\). All these intervals are disjoint up to endpoints.
Summing nonnegative contributions gives
\[
 E/h\ \ge\ \frac{|1-A|^2}{1+h}
 +\frac12\sum_{k\ge2}\frac{|A-\sum_{d\in D,\ d\mid k} C_d|^2}{k^2}.
\]

Put \(Z=\zeta(2)\) and give \(K=k\ge1\) probability \(1/(Zk^2)\).
Then \(\Pr(d\mid K)=q_d=d^{-2}\). For distinct coprime \(d,e\), the
joint probability is \((de)^{-2}=q_dq_e\), by summing over multiples.
Consequently the complete sum starting at 1 is exactly
\[
 Z\left(\left|A-\sum_{d\in D}q_d C_d\right|^2+
            \sum_{d\in D}q_d(1-q_d)|C_d|^2\right).
\]
The omitted \(k=1\) term is \(|A|^2\), because \(d>1\).
Write \(s_D=\sum_{d\in D}1/(d^2-1)\). Weighted Cauchy–Schwarz in
\(A=(A-\sum q_d C_d)+\sum q_d C_d\) bounds the expression in parentheses
below by \(|A|^2/(1+s_D)\). Thus with \(\gamma_D=Z/(1+s_D)-1\),
\[
 E/h\ge |1-A|^2/(1+h)+\gamma_D|A|^2/2
       \ge \frac{\gamma_D}{2+(1+h)\gamma_D}.
\]

To get a rational constant, assign one prime divisor to each \(d\).
Pairwise coprimality makes the assigned primes distinct. Therefore
\(1+s_D\le1+\sum_p1/(p^2-1)\), the total unnormalized weight of
one and all prime powers. These integers never have two distinct prime
divisors from \(F=\{2,3,5,7\}\). All divisibility events for primes in
\(F\) are independent under the stated distribution, by summing over
multiples of each squarefree product. The probability of at least two is
\[
 \delta_F=1-\prod_{p\in F}(1-p^{-2})
               \left(1+\sum_{p\in F}\frac1{p^2-1}\right)=\frac{57}{1225}.
\]
In particular \(1+s_D\le Z(1-\delta_F)\) and
\(\gamma_D\ge\delta_F/(1-\delta_F)>0\). Substitution of \(h=1/B\)
for \(B\ge2\) bounding the numerators gives
\[
 \boxed{E\ge \frac{57}{2393B+57}} .
\]
For unit numerators take \(B=2\), giving \(57/4843>1/92\). This improves
the earlier reciprocal-only six-cell constant on the same pairwise
coprime family. The argument also covers prime denominators with repeats
after grouping the coefficients at each prime. Continuity passes the
inequality to the closed span of any one fixed such dictionary.

Wolfram evaluated the finite rational product and the scalar minimum.
The distribution of \(K\) is an auxiliary exact summation measure.
Only the reciprocal integral represents the physical error.
[The integer-cell theorem](RH/NymanIntegerCellEnergy.lean) now supplies the
countable comparison. [The composite-family extension](NYMAN_PRIME_INTERACTIONS_20261216.md)
includes the finite orthogonal tests and their Lean declarations. The original
coprime evaluation and the five-prime probability table are paper deductions.
A separate [fifteen-test proof](RH/NymanSmallPrimeFloor.lean) gives the
stronger bound \(1/(39B+1)\) for the coprime family and all prime powers. The floor tends to zero with
unbounded numerator budget. The unrestricted capacity deficit remains open.

## A one-sided prime test for capacity saturation

For an integer center \(s\ge3\), put \(R_s=\sqrt{s(s-1)}\),
\(r_s=\sqrt{1-1/s}\) and
\(X_{s,k}=(k+1)(1+\lfloor s^k/(s-2)^k\rfloor)\). Define

\[
 D_s(k)=R_s^{k+1}\left(\frac1{(s-1)^{k+1}}-
    \frac1{k!}\sum_{p\le X_{s,k}}\frac{(\log p)^{k+1}}{p^s}\right),
 \qquad p\text{ prime}.
\]

Call the test successful at \(s,d\), with integral \(d\ge1\), if
\[
 \exists B\in\mathbb R\quad\forall L\in\mathbb N\quad
 \exists N\ge1\quad\forall j\in[N,N+L]\cap\mathbb N,\quad D_s(dj-1)\le B.
\]
Both \(B\) and \(d\) may depend on \(s\). No control is required outside the
selected blocks. The starting order may change at every length.

**Established.** [The prime moment expansion](Analysis/PrimeMomentBlocks.lean)
subtracts every pole on the closed disk, with multiplicity. The signed
remainder, including the omitted tail and higher powers, is bounded in \(k\)
for each fixed center. For every interior zero \(\rho\), some finite \(A,L_0\)
give, in every interval of \(L_0+1\) consecutive positive indices \(j\),
at least one excursion
\[
 D_s(dj-1)\ge \tfrac12 (R_s/|s-\rho|)^{dj}-A.
\]
A compactness argument makes all pole phases return near one together.
Boundary poles contribute bounded terms. This proves both directions of
the test for the open disk.

[Haar centering](Analysis/PrimeMomentHaar.lean) uses the polynomial
\[
 F_{s,k}(z)=\sum_{p\le X_{s,k}}
 \frac{2\pi\sqrt p\,(\log p)^k}{k!\,p^s}\,z_p.
\]
The signed term after subtracting the Haar mean and dividing by height
converges to the negative prime sum in parentheses above, including the
factor \(1/k!\). For a fixed finite block one can use a common height,
arbitrarily large. This preserves the order of limits.

[The capacity calculation](RH/LegalTailPrimeMoments.lean) uses
\[
 |s-\rho|<R_s\quad\Longleftrightarrow\quad
 \frac{2\Re\rho-1}{|\rho|^2}>\frac1s .
\]
Failure implies \(C_*<1-1/s\) by the Pareto Mellin bound. Success is
equivalent to \(J(r_s)=0\), where \(J\) is the logarithmic circle mean
of the pole-removed Cayley zeta function. The exact remainder is
\[
 -\log C_*-2J(r_s)
 =2\sum_{\Re\rho>1/2}m_\rho
   \min\!\left(\log\frac{|\rho|}{|1-\rho|},\log\frac1{r_s}\right).
\]
It lies between zero and
\[
 \frac{\Re(\xi'/\xi)(x_s)}{x_s-1/2},\qquad x_s=\sqrt{s-1}.
\]
Indeed, twice the minimum times either \(s-1\) or \((\Im\rho)^2\)
is at most one. Thus the minimum is at most
\(1/(s-1+(\Im\rho)^2)\). The two reflected kernels for \(\rho\)
and \(1-\rho\) pay this cost with the indicated factor of two. Their
full sum is an absolutely convergent real prime reading that tends to zero.
Hence successful tests at arbitrarily large centers give \(C_*=1\).

**Open.** Prove the displayed one-sided prime estimate at unbounded
centers. The verified height \(21927/1000\) gives all centers from
3 through 481 and every stride. It gives no unbounded sequence. The
cofinal statement is equivalent to saturation and therefore to RH.
Neither a local spacing law nor a simplicity assumption enters the argument.

### Why one growing initial block gives too little

Even without cancellation, positivity of the prime terms gives
\[
 D_s(k)\le\left(1+\frac1{s-1}\right)^{(k+1)/2}
 \le e\qquad (k+1\le2(s-1)).
\]
Thus an initial block whose length tends to infinity with the center is
automatic. The obstruction requires arbitrarily long blocks with the
center fixed. Only then may the center increase.

## Rational witnesses from a finite shell and from reflected intervals

For a finite trial with proper parameters on an integer period \(Q\), assume
\(\sum_i c_i(1-a_i)=2\). Write \(E=\|\mathbf 1-\sum_i c_i g_{a_i}\|^2\),
\(D(u)=|r(u)|^2\) for its reciprocal loss, and
\(J(t)=\int_1^t D(u)\,du/u^2\). Here the cutoff is \(t\) itself.
For \(T=nQ\), \(n\ge1\), set \(S=J(2T)-J(T)\),
\(l(n)=1-(2n+1)^{-2}\), and \(h(n)=1+[2n(n+1)]^{-1}\).
The theorem [dyadic_shell_tail_bounds](RH/NymanDyadicShell.lean) gives
\[
 \frac{l(2n)}{2h(n)-l(2n)} S
 \ \le\ E-J(2T)\ \le\
 \frac{h(2n)}{2l(n)-h(2n)} S .
\]
Writing \(V=Q^{-1}\int_0^Q D(u)\,du\) and
\(\theta(t)=E-J(t)-V/t\), the signed error is exactly
\(E-[2J(2T)-J(T)]=2\theta(2T)-\theta(T)\).
The proof eliminates the common \(V\) from the two aligned bounds. At \(n=1\) the factors are \(48/77\) and \(39/25\). As
\(n\to\infty\) they are \(1-9/(8n^2)+O(n^{-3})\) and
\(1+3/(4n^2)+O(n^{-3})\). Thus \(2J(2T)-J(T)\) estimates \(E\) from two
finite integrals with error \(O(S/n^2)\), uniformly in the coefficients.

A separate obstruction holds when \(\sum_i c_i a_i=0\).
If all \(a_i\le b\le1\), the trial vanishes on \((b,1]\) because
\(\lfloor a_i/t\rfloor=0\) there. Its full squared error equals \(1-b\)
plus the squared residual integrated on \((0,b]\). In particular, proper
rational parameters with denominators at most \(P\) force \(E\ge1/P\).
This applies to arbitrary numerators and coefficients on the stated moment
slice, including distinct prime denominators.
[zero_moment_endpoint_split and denominator_cap_error_lower](RH/NymanTrialEndpoint.lean).

### Exact evaluation on the first half-period

[reflected_interval_mass and reflected_boundary_mass](RH/ReflectedIntervalMass.lean)
sum the weights of all period translates of an interval and its reflection,
and of the two boundary cells. The interval endpoints can be real. The proofs
use the repository's digamma series and reflection identity. The older
[discrete cotangent theorem](RH/CotangentBridge.lean) treats symmetric
Pareto profiles on integer cells. [DLMF 5.5.4](https://dlmf.nist.gov/5.5.E4). For the related evaluation of fractional-part inner products by Vasyunin sums, see [Bettin and Conrey, p. 225](https://msp.org/ant/2013/7-1/ant-v7-n1-p08-p.pdf#page=12).

The following finite partition argument applies these weight identities to
the physical trial. This assembly and the comparison with \(H\) below are
paper deductions. For integer \(Q\ge3\), partition \([1,Q/2]\) at all
jumps of \(\lfloor u\rfloor\) or \(\lfloor a_i u\rfloor\), retaining the
two endpoints \(1=x_0<\cdots<x_m=Q/2\). Let \(D_j\) be the constant
squared residual in the open interval \((x_j,x_{j+1})\), and set
\(w_Q(x)=(\pi/Q)\cot(\pi x/Q)\). Then
\[
 E=1-w_Q(1)+\sum_{j=0}^{m-1}D_j
              \bigl(w_Q(x_j)-w_Q(x_{j+1})\bigr).
\]
Indeed the proper generator parameters give \(r=1\) on \((0,1)\).
Periodicity and reflection balance give \(D(kQ+u)=D(u)=D(Q-u)\) almost
everywhere. The boundary intervals \((kQ-1,kQ+1)\), \(k\ge1\), have
loss one and total weighted mass \(1-w_Q(1)\). The remaining intervals
in \(u>1\) are exactly the translates of the partition intervals and their
reflections, up to countably many endpoints. Integrating \(u^{-2}\)
and summing gives the displayed formula. Each term in the sum is
nonnegative. For \(Q=3,\ a=1/3,\ c=3\), the interior loss vanishes and
\(E=1-\pi/(3\sqrt3)\).

With \(H=\int_1^{Q/2}D(u)\,du/u^2\) this gives
\[
 1-w_Q(1)+H\ \le E\ \le 1-w_Q(1)+(\pi^2/4)H .
\]
Indeed \(-w_Q'(u)=(\pi/Q)^2\csc^2(\pi u/Q)\) and
\(2v/\pi\le\sin v\le v\) on \(0\le v\le\pi/2\).
The boundary term is \(\pi^2/(3Q^2)+O(Q^{-4})\).
Wolfram checked the exact reflection simplification, boundary expansion,
and shell factors. All finite integrals in the shell bound remain rational
for rational parameters and rational real and imaginary coefficient parts.

**Open.** Construct balanced rational trials with \(Q\to\infty\) and
\(H\to0\) by independent arithmetic estimates. The product formula and
the approximation thresholds allow a positive limiting deficit. The lower
bound \(E\ge1/P\) constrains the denominator size on the zero-moment slice.
It leaves the limit as \(P\to\infty\) undetermined.

## Rational grid witnesses with bounded within-cell fluctuations

Write \(M_Q\) for the cell projection and \(P_Q\) for the folded-head
projection. For \(y=M_Qx\), put \(w=y-P_Qy\), \(G_Q=\|w\|^2\) and
\(z_Q=P_Qy-M_QP_Qy\). The following signed identity holds for every
\(v\) in the completed head:
\[
 G_Q=\langle M_Qw,y-M_Qv\rangle+
       \langle z_Q,v-M_Qv\rangle .
\]
In particular, if the cell-mean error is at most \(r\), then
\(\|z_Q\|\|v-M_Qv\|\ge G_Q-r\sqrt{G_Q}\).
Write \(d=\|x-P_{\mathcal N}x\|\). For every \(0\le r<d\) and
\(b<d(d-r)\), all sufficiently large grids satisfy the uniform lower
bound \(\|z_Q\|\|v-M_Qv\|>b\) for such witnesses. Since \(z_Q\to0\),
a fixed positive improvement over the limiting distance requires
unbounded within-cell fluctuation. The previous scalar leakage estimate
uses a lift with exactly prescribed cell means.

For every fixed budget \(B>0\) and every \(r>d\), all sufficiently large
grids admit an actual finite rational trial whose clipped vector \(v\)
satisfies \(\|y-M_Qv\|<r\) and \(\|v-M_Qv\|<B\).
The trials have proper parameters in the common denominator grid and
both coefficient moments zero. The proof first uses \(P_Qy\), whose
spill tends to zero, and then approximates it inside the two strict
inequalities. The barrier applies to every head vector, hence also to
coprime-denominator subfamilies whenever their parameters lie on the
grid. The existence statement allows all proper grid parameters.

For the unit vector \(d^2=1-C_*\). Proving cofinal arbitrarily small
cell-mean error at any one fixed positive fluctuation budget, independently
of RH, remains open. [Lean declarations and axiom checks](RH/NymanFoldedWitnessTolerance.lean).

### A coefficient bound for the fluctuation budget (paper proof)

For \(Q\ge3\), \(0<a<1\), and \(0<h<1\), the single-generator estimate is
\[
 \|(I-M_Q)\operatorname{clip}_Q g_a\|^2
 \le h+\frac{2}{Q}+\frac{1+a}{Qh}.
\]
Indeed \(g_a(t)=a\lfloor 1/t\rfloor-\lfloor a/t\rfloor
=\{a/t\}-a\{1/t\}\) has modulus at most one. On the retained bins use a
piecewise constant competitor equal to the generator on each good bin and
zero on the others. Discard bins meeting \((0,h)\), of total length at most
\(h+1/Q\), and allow \(1/Q\) for the omitted last bin. Below \(2/Q\) the
clipped target is already zero. Above \(h\), the only interior breaks are
\(1/k\) and \(a/k\), numbering at most \((1+a)/h\). Each spoils at most
one further bin of length \(1/Q\). A break at a bin endpoint costs nothing
in \(L^2\). The cell projection minimizes the squared error, giving the bound.

In particular, with \(h=\sqrt{2/Q}\), any finite trial \(u=\sum c_i g_{a_i}\)
satisfies
\[
 \|(I-M_Q)\operatorname{clip}_Q u\|
 \le \left(2\sqrt{2/Q}+2/Q\right)^{1/2}\sum_i |c_i|.
\]
Wolfram checked the minimum of \(h+2/(Qh)+2/Q\). Thus a uniform
\(O(Q^{1/4})\) coefficient-mass budget suffices for bounded fluctuation,
also for proper parameters at distinct primes on a common grid. The
mean-error estimate for the same zero-moment trials is still required.
This explicit rate is a paper bound. The threshold and the signed
projection pairing above are proved in Lean.

## Completed factorial stages and the cost of approaching the projection

* In [LegalTailNymanProjection.lean](RH/LegalTailNymanProjection.lean), `rescaledFactorialLegal_closedSpan` identifies the complex closed span of the union of the images of the **completed** factorial legal kernels under the reciprocal-cell isometries and real-to-complex embedding. The range of each actual stage is its real mesh. Each triangular row lies in a single factorial stage, and their complex span is dense in Burnol's continuous space.
* The published [BurnolNymanHardyRange.lean](RH/BurnolNymanHardyRange.lean) already proves `physical_hardy_range`, `capacity_eq_zero_tprod`, and `burnol_projection_mellin`. In particular \(C_*=B(1)^2\), including the analytic multiplicity of every right zero in the product. This settles the reverse-inclusion and projection questions in older entries. [Burnol, Theorem 1.2 and equation (2.3)](https://arxiv.org/abs/math/9910055).
* In [NymanProjectionTrialCost.lean](RH/NymanProjectionTrialCost.lean), `trial_sample_excess` gives a computable inequality in terms of any interior Mellin sample and the trial's coefficient mass. `bounded_mass_excess` supplies a strictly positive excess over \(1-C_*\) for every fixed coefficient budget, uniform in dictionary size and all parameters in \((0,1)\). `coefficient_mass_tendsto_atTop` forces the mass to tend to infinity for every sequence attaining the optimum. The proof uses boundary continuation of the normalized product and the certified first critical-line zero. Free rational numerators and distinct prime denominators satisfy the same bounds.
* [Finite coefficient budgets at the Nyman projection optimum](NYMAN_OPTIMAL_TRIAL_COST.md) gives a separate paper proof of a logarithmic lower bound on **excess** by a finite sum over line zeros. The subsequent [NymanFiniteZeroLogCost.lean](RH/NymanFiniteZeroLogCost.lean) proves `finite_zero_liminf_cost` for every fixed finite set of line zeros and `optimizing_exponential_budget` for sequences approaching the true optimum.

## Certifying strict gains between rational witnesses

For a trial with common period \(Q\ge3\), write \(J_{nQ}\) for its integrated reciprocal loss on \((1,1+nQ]\) and \(E\) for its full squared error. [NymanPrefixComparison.lean](RH/NymanPrefixComparison.lean) proves
\[
J_{nQ}\le E\le J_{nQ}+\frac{2J_Q}{n+1}.
\]
The upper bound sums the published translated-cell majorant only over the omitted cells. Wolfram checked the telescoping factor \(2/(n+1)\). The enclosure holds for arbitrary coefficients and includes free numerators at coprime denominators. With rational parameters and rational real and imaginary coefficient parts, the prefix integral can be evaluated by partitioning at the finitely many floor-function jumps.

`rationalTrial_lt_iff_prefix` proves that **every strict full-error comparison** of two such trials is witnessed at a finite common number of periods, even when the two period lengths differ. If the gap is \(g>0\), any \(n>(2J_Q+2J_R)/g\) suffices. Comparing two explicit trials does not determine a strict gain between completed legal stage capacities.

## A one-period binary-digit upper bound

Write \(b(y)=\lfloor2y\rfloor-2\lfloor y\rfloor\in\{0,1\}\).
For a finite trial \(x=\sum_i c_i g_{a_i}\) with \(Qa_i\in\mathbb Z\), define
\[
H_Q=\int_1^{1+Q}\left|1-\sum_i c_i
   \big(b(a_i u)-a_i b(u)\big)\right|^2\frac{du}{u^2}.
\]
For every integer \(Q\ge3\), `rationalTrial_digit_upper` proves \(\|1-x\|_2^2\le6H_Q\).
The identity behind the estimate is exact: if \(r(u)\) is the residual in reciprocal coordinates, the expression inside the modulus is \(2r(u)-r(2u)\).
The integral of \(|r(2u)|^2/u^2\) on \(u\ge1\) is twice the original error beyond \(u=2\).
The inequality \(4|z|^2\le3|2z-w|^2+(3/2)|w|^2\) therefore bounds the full error by three times the full digit loss. Periodicity supplies the remaining factor two. For rational parameters and rational complex coefficients this upper certificate uses only rational cell endpoints, squared losses and reciprocal weights.

There is also a coefficient obstruction. For \(2/3<t\le1\), the digit sum is exactly \(\sum_{t/2\le a_i<t}c_i\) in the physical variable \(t=1/u\).
On any \((v,w]\subseteq(2/3,1]\), its integrated squared discrepancy from one is at most \(6\|1-x\|^2\).
If the coefficient mass in \((v/2,w)\) is at most \(M\le1\), then
\((w-v)(1-M)^2\le6\|1-x\|^2\), uniformly in all other coefficients.
In particular trials omitting \((1/3,5/6)\) have squared error at least \(1/36\).
These results apply to free rational numerators at distinct prime denominators. The integral discrepancy and this interior-mass test use \(0\le a_i\le1\).

`rh_of_small_digit_periods` reduces saturation to an independent family of legal rational trials with arbitrarily small \(H_Q\). The estimate is unconditional; existence of that family is open. [Lean proofs](RH/NymanSlidingParameterBand.lean).

## Finite Möbius inversion and signed mass near \(1/6\)

Let \(x=\sum_i c_i g_{a_i}\), where the family is finite, \(0\le a_i\le1\), and \(c_i\in\mathbb C\). Put \(A=\sum_i a_i c_i\), \(T(t)=\sum_{a_i\ge t}c_i\), and \(E=\|\mathbf 1-x\|_2^2\). For the explicit generator representatives, finite Möbius inversion gives
\[
\sum_{k=1}^{N}\mu(k)x(kt)=A-T(t)\qquad(0<t\le1,\quad 1/t<N+1).
\]
The proof uses the finite divisor identity at the integer \(\lfloor a_i/t\rfloor\). Subtracting the sixth-order tests at \(t\) and \(7t/6\) cancels \(A\). Write \(B(t)=T(t)-T(7t/6)\). On \(1/7<t\le1/6\), the residual identity has nine nonzero signed samples. Cauchy–Schwarz and change of variables give
\[
\int_{1/7}^{1/6}|1+B(t)|^2\,dt\le\frac{1242}{35}E .
\]
For \(M=\sum_{1/7<a_i<7/36}\max(-\Re c_i,0)\le1\), this gives \(E\ge (5/7452)(1-M)^2\). In particular, trials whose coefficients have nonnegative real part in that band have \(E\ge5/7452\), regardless of signs outside the band. Every vanishing-error sequence must have \(\liminf M\ge1\). These estimates apply to free rational numerators, coprime denominators and arbitrary real parameters. The existence of signed trials with vanishing error remains open. [Lean declarations](RH/NymanMobiusParameterBand.lean)

### An upper estimate in terms of cumulative coefficients (paper deduction)

For \(0<t\le1\) put \(D(t)=T(t)-A+\sum_{k\le1/t}\mu(k)\), and extend \(D\) and \(r=\mathbf 1_{(0,1]}-x\) by zero for \(t>1\). The threshold identity gives \(D(t)=\sum_{k\le1/t}\mu(k)r(kt)\). Finite divisor inversion therefore recovers \(r(t)=\sum_{j\le1/t}D(jt)\), since \(\sum_{k\mid n}\mu(k)=\mathbf 1_{n=1}\).

For rational trials with common denominator \(Q\ge3\), set \(I=(1/(Q+1),1]\). By change of variables the one-period loss is \(J_Q=\int_I |r(t)|^2dt\). For each \(1\le j\le Q\), \(\|D(j\,\cdot)\|_{L^2(I)}\le j^{-1/2}\|D\|_{L^2(I)}\) by the zero extension. Minkowski's inequality, followed by the published one-period bound \(E\le2J_Q\), gives
\[
 E\le 2\left(\sum_{j=1}^Q j^{-1/2}\right)^2\int_I|D(t)|^2dt
 \le 8Q\int_I|D(t)|^2dt .
\]
The last inequality follows by comparing the sum with \(1+\int_1^Q u^{-1/2}du\). All jumps of \(D\) on \(I\) occur at trial parameters or reciprocals of integers, so its integral is a finite weighted sum for each rational trial. Uniformly discarding the cross terms in the dilation sum loses too much to prove saturation by this estimate.

Indeed, \(T\) is constant almost everywhere on \((1/Q,2/Q)\) because every parameter belongs to \(Q^{-1}\mathbb Z\). For \(\lceil Q/2\rceil\le n\le Q-1\), the full cell \((1/(n+1),1/n)\) lies in this interval and has length at least \(Q^{-2}\). Write \(d_n\) for the constant value of \(D\) there. Adjacent cells satisfy \(d_n-d_{n-1}=\mu(n)\). Summing \(|\mu(n)|^2\le2(|d_n|^2+|d_{n-1}|^2)\) gives the independent lower bound
\[
 Q\int_I|D|^2\,dt\ \ge\ \frac1{4Q}
 \sum_{\lceil Q/2\rceil<n<Q}\mu(n)^2 .
\]
The classical density \(6/\pi^2\) of squarefree integers gives a liminf of at least \(3/(4\pi^2)\) for the left side as \(Q\to\infty\), uniformly over the coefficients. Thus the sufficient condition \(Q\int_I |D|^2\to0\) is impossible on common-denominator grids. The original squared error still allows cancellation among \(D(jt)\). The inversion estimate and the grid obstruction in this subsection are paper deductions.

## Exact reflection and a corrected half-period certificate

Take a finite trial with \(0<a_i<1\), \(Qa_i\in\mathbb Z\), \(Q\ge3\) integral and arbitrary \(c_i\in\mathbb C\). In reciprocal coordinates set
\[
 r(u)=1-\sum_i c_i(a_i\lfloor u\rfloor-\lfloor a_i u\rfloor),\qquad
 H=2-\sum_i c_i(1-a_i),\qquad L=\int_1^{Q/2}|r(u)|^2\,\frac{du}{u^2}.
\]
Almost everywhere \(r(Q-u)=H-r(u)\). Both unit cells at the period boundary can be evaluated exactly. Thus
\[
 B=\frac{|H-1|^2}{Q(Q-1)}+\frac1{Q(Q+1)},\qquad
 J_Q=L+\int_1^{Q/2}\frac{|H-r(u)|^2}{(Q-u)^2}\,du+B .
\]
For \(v=Q-u\), the sum of the paired integrands is
\[
 \frac{|H|^2}{u^2+v^2}
 +\frac{|(u^2+v^2)r(u)-u^2H|^2}{u^2v^2(u^2+v^2)} .
\]
Writing \(A=(Q/2-1)|H|^2/Q^2\), Lean gives \(A+B\le J_Q\le3L+8A+B\). Along \(Q\to\infty\), the original trials have vanishing squared error exactly when \(L\to0\) and \(H=o(\sqrt Q)\), by \(L\le J_Q\le E\le2J_Q\).

A single additional generator at \(1/Q\) with coefficient \(QH/(Q-1)\) makes the reflection sum zero. Its residual on the first half is \(r(u)-H\lfloor u\rfloor/(Q-1)\). The reflected half then costs at most the first half, giving
\[
 1-C_*\le 4\int_1^{Q/2}\left|r(u)-\frac{H\lfloor u\rfloor}{Q-1}\right|^2
       \frac{du}{u^2}+\frac4{Q^2-1}.
\]
The bound applies to arbitrary input trials on the grid, including free numerators over pairwise coprime denominators. The added parameter may break pairwise coprimality. The conclusion concerns unrestricted capacity. [Lean proof and axiom checks](RH/NymanPeriodReflection.lean)

For arithmetic use, writing \(m_i=Qa_i\) gives the corrected residual in the form
\[
 1-\frac{2\lfloor u\rfloor}{Q-1}
 +\sum_i c_i\left(\left\lfloor\frac{m_i u}{Q}\right\rfloor
       -\frac{m_i-1}{Q-1}\lfloor u\rfloor\right).
\]
This last expansion follows by collecting the floor terms. An independent estimate making its weighted squared integral tend to zero on growing half-periods remains open.

The correction preserves vanishing error uniformly. If \(F_Q\) denotes the corrected integral, then `correctedHalfLoss_le` gives \(F_Q\le2(J_Q-B)\). Indeed, for \(w=\lfloor u\rfloor/(Q-1)\) the corrected residual is \((1-w)r(u)-w(H-r(u))\), with \(0\le w\le1\) and \(w(Q-u)\le u\). This controls its loss by twice the paired loss without a coefficient budget.

## Exact coefficient moments with distinct prime denominators

Choose any unbounded supply of primes, a lower denominator cutoff and any complex pair \((s,t)\). Among finite trials \(x=\sum_i c_i g_{a_i}\) with proper numerators at strictly increasing primes, imposing
\[
 \sum_i c_i=s,\qquad \sum_i a_i c_i=t
\]
preserves the entire Nyman closure. In particular the infimum of the squared unit-vector error in each exact slice is \(1-C_*\). The older prime-trial density theorem allowed these two moments to vary. The slice is taken on actual finite representations.

To correct discrepancies \((d,e)\), append two fresh primes \(p<q\) and use parameters \(a=1/p,\ b=1-1/q\). The coefficients are \(u=(bd-e)/(b-a)\) and \(v=(e-ad)/(b-a)\). For \(k\ge1\), primes exceeding \(8k^2(1+\log k)\) and 3 suffice to give norm cost at most \(4(|d|+|e|)/k\). The interpolation matrix stays invertible while both generators tend to zero. Wolfram checked the two moment identities and their difference. [Lean proof](RH/NymanPrimeMoments.lean)

In the slice \((2,0)\) the reflection sum and the linear drift both vanish. On a common grid with \(Q\ge3\), Lean gives
\[
 1-C_*\ \le\ 4\int_1^{Q/2}
  \left|1+\sum_i c_i\lfloor a_i u\rfloor\right|^2\frac{du}{u^2}
 +\frac4{Q^2-1}.
\]
There is an endpoint cost. For a zero first moment and all \(0\le a_i\le b\le1\), the residual is identically one on the physical interval \((b,1]\). The squared error is exactly \(1-b\) plus its integral on \((0,b]\). Hence vanishing-error trials in this slice must have parameters approaching one.

### A tail estimate using pair periods

For \(a_i=b_i/p_i\) with \(0<b_i<p_i\) at distinct primes, put \(h_i(u)=\{a_i u\}-1/2\). In the \((2,0)\) slice the residual is \(-\sum_i c_i h_i\). Write \(L_{ij}=p_ip_j/\gcd(b_i p_j,b_j p_i)\), a positive real common period of the two rows. The classical centered sawtooth covariance over this period is \(K_{ij}/12\), where
\[
 K_{ij}=\frac{\gcd(b_i p_j,b_j p_i)^2}{b_i p_j b_j p_i}.
\]
This follows by rescaling to integer frequencies and applying Koksma's identity. [Aistleitner, Berkes and Seip, JEMS 17 (2015)](https://doi.org/10.4171/JEMS/537).

On the diagonal \(K_{ii}=1\). Off the diagonal the gcd simplifies to \(\gcd(b_i,b_j)\), giving \(0\le K_{ij}\le1/(p_ip_j)\) for every choice of proper numerators. Lean proves
\[
 \left|\sum_{i,j}K_{ij}\Re(c_i\overline{c_j})-\sum_i |c_i|^2\right|
 \le \left(\sum_i |c_i|/p_i\right)^2 .
\]
If all primes exceed an integer \(B\ge1\), this error is at most \(B^{-1}\sum_i|c_i|^2\) by Cauchy–Schwarz and \(\sum_{n>B}n^{-2}\le1/B\). [Arithmetic kernel proof](RH/NymanPrimeFloorKernel.lean)

The following weighted-tail comparison is a paper deduction. Write \(E=\|1-x\|^2\), \(J(T)=\int_1^T|r(u)|^2du/u^2\), and \(V=\sum_{ij}K_{ij}\Re(c_i\overline{c_j})/12\). For every real \(T\ge1\),
\[
 \left|E-J(T)-V/T\right|
 \le \frac1{8T^2}\sum_{i,j} L_{ij}|c_i|\,|c_j|.
\]
Indeed \(f=h_i h_j\) takes values in \([-1/4,1/4]\). Subtract its period mean and integrate from \(T\) to a moving upper endpoint. Full periods contribute zero. For the remaining length \(z\in(0,L_{ij})\), the primitive equals \(z(1-z/L_{ij})\) times the difference of the means on the remaining segment and its complement. Its absolute value is at most \(L_{ij}/8\). Integration by parts against \(u^{-2}\) gives the stated bound. The diagonal and off-diagonal periods are independent of the other denominators.

In particular a family with \(J(T)\to0\), \(\sum_i |c_i|^2=o(T)\) and \(\sum_i p_i|c_i|=o(T)\) as \(T\to\infty\) would saturate capacity. Here \(L_{ij}\le p_ip_j\) and Cauchy–Schwarz bounds \((\sum_i |c_i|/p_i)^2\) by \(\sum_i|c_i|^2\sum_{n\ge2}n^{-2}\). Obtaining the signed head estimate with the two budgets simultaneously remains open. The density of the moment slice gives no rate for either budget.

## Rational trial tails and the contribution from a complete period

In the moment slice \(\sum c_i=2,\ \sum a_i c_i=0\), put
\(h_i(u)=\{a_i u\}-1/2\), \(d_{ij}=\Re(c_i\overline{c_j})\),
\(r=-\sum_i c_i h_i\), and \(J(T)=\int_1^T |r(u)|^2\,du/u^2\).
The following declarations use finite trials and \(T\ge1\). The numerators
and denominators in the rational tail theorem can be any positive integers.

* [Periodic weighted integrals](Analysis/PeriodicWeightedTailIntegral.lean) and
  [sawtooth pair means](Analysis/SawtoothPairTail.lean) give the zero period
  mean of \(h_i h_j-K_{ij}/12\) by finite translation averages and Bézout.
  Fubini transfers an interval-primitive bound \(D\) and a pointwise bound \(M\)
  to the weighted bound \(\min(D/T^2,M/T)\).
* [Nyman trial tails](RH/NymanClippedPairTail.lean) proves the signed identity
  `centered_head_tail_form` and the two-sided estimate `rational_clipped_tail`.
  With \(V=\sum_{ij}d_{ij}K_{ij}/12\), the exact remainder is
  \[
    E-J(T)-V/T=\sum_{ij}d_{ij}\int_T^\infty
      \big(h_i(u)h_j(u)-K_{ij}/12\big)\frac{du}{u^2}.
  \]
  Its absolute value is bounded by \(\sum_{ij}|d_{ij}|B_{ij}\).
  For \(i\ne j\), \(B_{ij}\) is the smaller of
  \((9-K_{ij}^2)L_{ij}/(72T^2)\) and \((3+K_{ij})/(12T)\).
  For \(i=j\), writing \(p(z)=z^3/3-z^2/2+z/6\), use the smaller of
  \((1/(36\sqrt3)+|p(\{a_iT\})|)/(a_iT^2)\) and \(1/(6T)\).
  An integral phase eliminates the entire starting value of the primitive.
* For proper numerators on distinct prime denominators, `prime_budget_bound` bounds
  \(1-C_*\) by \(J(T)+(\sum |c_i|^2+(\sum |c_i|/p_i)^2)/(12T)
  +\sum_{ij}|d_{ij}|B_{ij}\).
  Only the implication from arbitrarily small such budgets to saturation
  uses a witness-existence hypothesis.

### A two-sided error bound at a common period

The theorem `reflected_tail_bounds` in [ReflectedPeriodTail.lean](Analysis/ReflectedPeriodTail.lean) applies to a nonnegative integrable profile on a period with almost-everywhere reflection symmetry and an integrable weighted tail. For proper legal rational parameters, `reflected_trial_tail` in [NymanPeriodReflection.lean](RH/NymanPeriodReflection.lean) derives these hypotheses from the single balance condition \(2-\sum c_i(1-a_i)=0\). Here \(r(u)=1-\sum_i c_i(a_i\lfloor u\rfloor-\lfloor a_i u\rfloor)\) is the actual reciprocal residual. The moment slice \((2,0)\) satisfies this condition. Suppose \(Q\) is a positive integer period and \(T=nQ\) with \(n\ge1\). For
\(d(u)=|r(u)|^2\), the reflection identity gives \(d(Q-x)=d(x)\)
almost everywhere, and the period mean is \(V\). On the cell starting at
\(s=T+kQ\), the exact weighted integral is
\[
 \int_0^Q d(x) w_s(x)\,dx,\qquad
 w_s(x)=\tfrac12\big((s+x)^{-2}+(s+Q-x)^{-2}\big).
\]
The minimum of \(w_s\) occurs at the midpoint and its maximum at the endpoints,
by reflection and convexity. The uniform mean of the weight is
\(b_s=1/[s(s+Q)]\). Exact division gives
\(w_s(Q/2)/b_s=1-Q^2/(2s+Q)^2\) and
\(w_s(0)/b_s=1+Q^2/[2s(s+Q)]\). Wolfram checked both identities.
Since \(d\ge0\) and \(\int_0^Q d=QV\), each cell is bounded by the
corresponding factors times \(QVb_s\). The factors have their largest
deviations from one at \(s=T\), and
\(Qb_s=1/s-1/(s+Q)\) telescopes. Therefore
\[
 \left(1-\frac{Q^2}{(2T+Q)^2}\right)\frac{V}{T}
 \ \le E-J(T)\le\
 \left(1+\frac{Q^2}{2T(T+Q)}\right)\frac{V}{T}.
\]
This comparison controls all cross terms through the single nonnegative
quadratic form \(V\). At \(T=Q\) the factors are \(8/9\) and \(5/4\).
For aligned cutoffs, a sequence has \(E\to0\) exactly when both
\(J(T)\to0\) and \(V/T\to0\). Constructing such trials independently
is open. In [NymanClippedPairTail.lean](RH/NymanClippedPairTail.lean), `aligned_period_error` gives both inequalities for the actual Hilbert-space error and `capacity_deficit_le_aligned_period` gives the finite upper certificate \(1-C_*\le J(Q)+(5/4)V/Q\). Here the formal period comparison takes \(V=Q^{-1}\int_0^Q |r|^2\). Only balance and legality are required in this comparison, so it also applies beyond the two-moment slice.

### Verification repair reconciliation (December 13, 2026)

**Resolved before publication.** The two failed draft checks below are historical
compiler failures, not outstanding limitations of the published tail theorems.
The retained successful follow-up checks and full-project checkpoint receipts
were reread on December 13. At reconciliation, GitHub `main` and the original
draft workspace were both clean at
`6400e9e987144bcbd06562f23ef22641d6315266`.

| Failed draft check | Repair in the published source | Successful follow-up and publication |
| --- | --- | --- |
| `job_mj3x1pikjGyn6FH9tvaKKo1cUFMLgqfH`, checking `NymanClippedPairTail.lean`; [failed invocation](https://app.buildbuddy.io/invocation/c50cb7e7-3432-43a0-b6ad-a7ff82df1295) | In `PeriodicWeightedTailIntegral.clip_of_primitive`, use `continuous_abs.measurable.comp hm` and explicitly instantiate `integrable_tail` with `g := fun u => abs (g u)`. This supplies integrability of the absolute-value integrand required by Fubini. | File check `job_E2ilRPu2grf_ZRaIq0k6yqOKp3XA_XOI` succeeded. Checkpoint `job_yC2eWLvROmPfjIZYMQpo0gqkGtpsP4SX` verified and pushed [601265be7359d57d101e2bfac99103fb4431f7c4](https://github.com/Cnoack3/RiemannResearch/commit/601265be7359d57d101e2bfac99103fb4431f7c4); [full build](https://app.buildbuddy.io/invocation/9e2a0f78-dec2-44a5-b6ac-6eb526ae2a9f). |
| `job_4eM68wFwJS3b-_Zn-PTq8jC9_sfIiUvV`, checking `NymanPeriodReflection.lean`; [failed invocation](https://app.buildbuddy.io/invocation/6b946244-f4bd-42d1-b583-0d27931d5720) | In `ReflectedPeriodTail.reflected_tail_bounds`, first `change` the final goal to the local `A`, `B`, `V`, and `F` expressions, then use `simpa only [div_eq_mul_inv, mul_assoc]` for both limit inequalities. The same draft's earlier failures were repaired with `add_le_add_right` and an explicit ring equality before the cell lower bound. | File check `job_YG3Ybx1MO4TYNB7U9i4j5GdPqj7Me-81` succeeded. Checkpoint `job__qJP2nUKdTHW4b3HFoa0y-3vpqUpo6jO` verified and pushed [6400e9e987144bcbd06562f23ef22641d6315266](https://github.com/Cnoack3/RiemannResearch/commit/6400e9e987144bcbd06562f23ef22641d6315266); [full build](https://app.buildbuddy.io/invocation/fed7fbc2-9e6b-4b3f-819d-6f83ced78907). |

Both publication receipts have terminal state `succeeded`, backend `bazel`,
scope `full`, target `//:RiemannResearch`, and `pushed: true`; each recorded
`source_commit` equals its published commit. Their command was
`bazel build --config=buildbuddy //:RiemannResearch` (with noninteractive output
flags). No newer-main integration changed either checked source before push.
The failed and successful file checks have matching *target-file* hashes in
each pair because the repairs were in imported dependencies; a target-file
hash alone does not identify the complete checked source tree.

The published modules retain guarded axiom checks for `clip_of_primitive`,
`reflected_tail_bounds`, and their downstream tail certificates. The failed
drafts' axiom-guard errors must not be attributed to these verified successors.
This reconciliation records existing exact-SHA verification; it changes no
Lean source or theorem hypothesis and is not a new compilation result.

**Remaining obligation.** Construct rational trials with \(J_Q\to0\), or prove another independent arithmetic upper estimate that forces \(1-C_*=0\). Existing one-period estimates already give \(1-C_*\le2J_Q\) for \(Q\ge3\). Weak-* compactness identifies the residual atom as \((1-C_*)\delta_0\); a positive atom is consistent with the lower bounds here.

## Kernel-checked progress

The continuous Nyman generator is represented in the actual complex
`Lp ℂ 2 (volume.restrict (Set.Ioc 0 1))` space.  The following declarations
are proved in `RH/NymanContinuousSpace.lean`:

- `generatorFunction_ae_tendsto`: for nonzero limiting parameter, pointwise
  convergence holds away from the countable set of floor discontinuities;
- `generatorFunction_unifIntegrable_of_abs_le`: a bounded parameter family
  is uniformly integrable at exponent two;
- `tendsto_generator` and `continuousAt_generator`: parameter convergence
  gives convergence of the actual L2 generators;
- `generator_mem_rationalClosedSpace`: every generator with parameter in
  `(0,1)` belongs to the rational-parameter closed span;
- `rationalClosedSpace_eq_closedSpace`: the rational-parameter closed span
  is exactly Burnol's full continuous Nyman closed space.

The density argument uses rational approximation inside `(0,1)); it does not
assume the Riemann hypothesis or a zero-free half-plane.

## Exact symbolic check

On a reciprocal cell where `floor (a/t) = n` and `floor (1/t) = k`,
Wolfram exact simplification gives

`FractionalPart[a/t] - a FractionalPart[1/t] = a*k - n`.

This is the cellwise identity underlying the rational residue transport.  It
does not by itself give a uniform capacity gain.

## Remaining obligation at the November 27 checkpoint

The analytic rational-density step is now closed.  The next missing theorem is
the rescaled discrete identification: prove that the cofinal (equivalently,
factorial) union of the transported legal zero-head stages has closed span equal
to the rational Nyman span.  After that, one still needs either Burnol's genuine
multiplicity-sensitive zero-product projection equality in Lean (confluent
Mellin derivative jets for repeated zeros), or an independent arithmetic
rational/coprime witness estimate forcing the limiting deficit to vanish.
No unconditional positive relative gain is currently proved, and saturation
remains open.

## Factorial rescaling update (2026-11-28)

The factorial parameter-space identification is now kernel checked:

- `scaleMeshParameters m` is the exact set of ratios `m / d` with `m < d`;
- `factorialMeshParameters_eq_rationalParameters` proves that the union of
  these meshes at scales `(n + 1)!` is exactly the rational part of `(0,1)`;
- `factorialMeshClosedSpace_eq_closedSpace` proves that the closed span of
  their continuous generators is Burnol's full continuous Nyman space.

For a reduced rational `a / b` in `(0,1)`, the proof takes a factorial
`m` divisible by `a`, sets `d = b * (m / a)`, and verifies exactly that
`m / d = a / b` and `m < d`. Wolfram independently simplified both
identities under `0 < a < b` and `a ∣ m`.

This closes the cofinal parameter-space span. It does **not** yet construct an
isometric linear transport from the completed discrete legal head kernel onto
the corresponding continuous mesh space. The finite dictionary in
`LegalTailNymanMesh.lean` supplies both algebraic directions, but continuity
and surjectivity on the completed stage remain the operator-level obligation.
The multiplicity-sensitive Burnol projection equality and a quantitative
arithmetic estimate excluding a positive limiting deficit also remain open.

## Physical weak-* compactness and triangular meshes (Christian Noack, 2026-11-28)

Write \(m=K+1\), \(e_K=t_K-v_K\), \(\Delta_m=1-C_K\), and \(C_*=\sup_K C_K\).
The mass \(m\|e_K\|^2=\Delta_m\) on the physical sites \(1/j\) defines the
positive functional \(\nu_m\) on \(C([0,1],\mathbb R)\).

* All \(\nu_m\) belong to the weak-* compact dual unit ball. Along every
  integer scale, \(\nu_m\to(1-C_*)\delta_0\) weak-*. A constant test recovers
  the missing mass. For the piecewise-linear triangular hats at \(i/N\),
  \(m\ge N\) gives zero weight at nodes \(i\ge2\) and the first two coefficients
  sum to exactly \(\Delta_m\). The first interior hat has weight at most
  \(N\Delta_m/m\). See `physicalTailEnergy_weakStar_compact`,
  `physicalTailEnergy_weakStar_tendsto` and `physicalTailEnergy_first_hat_pair`.
* The separate triangular array of generator parameters is
  \(T_N=\{a/b:1\le a<b\le N\}\). Each finite row has legal witnesses at
  the single physical stage \(N!\); the rows are nested and exhaust all
  rationals in \((0,1)\). See `triangularMeshRow_legal_witness` and
  `triangularMesh_closedSpan`.
* The normalized reciprocal-cell map takes the completed legal stage onto
  its real mesh, including \(m=1\). The fixed-head repair supplies the reverse
  inclusion. The real stage projection of one is the actual optimizer \(p_m\).
  In the common coordinate there is a strong limit \(p\) with
  \(\|p-p_m\|_2^2=C_*-C_{m-1}\) at every stage. The common-coordinate squared
  residual densities converge in total variation, with the explicit bound
  in `commonTailResidual_energy_variation`.
* Embedding the real optimizers into complex \(L^2\) and testing the limit
  on the triangular rational rows gives
  \(C_*=\|P_{\mathcal N}\mathbf1\|_2^2\) for Burnol's continuous space.
  See `normalizedLegalTailMeanCapacity_iSup_eq_nymanProjection`.
* The signed block average is the actual dilation adjoint \(D_m^*e_K\).
  If \(B_m(N)\) is its first \(N\) weighted negative parts and \(B_m(\infty)\)
  the complete sum, the parity witness and the signed dyadic correlation give
  \[
    B_m(\infty)\ge(1-1/\sqrt2)\Delta_m\ge(4/27)\Delta_m^2,\qquad
    B_m(N)\ge(1-1/\sqrt2)\Delta_m-\sqrt{\Delta_m/(N+1)} .
  \]
  For \(0<\varepsilon\le\Delta_m\) and \(N+1\ge64/\varepsilon\), some
  block among the first \(N\) overshoots one by at least \(\Delta_m/8\).
  Also \(B_m(N)\le(\sqrt{\Delta_m}-\Delta_m)/2\). The separate trial benchmark
  uses two conductors with the exact entries from `ResidueSmallGram`.
  See `tailBlockResidual_first_identity`, `tailBlockOvershoot_exists_block`
  and `twoGeneratorMesh_energy`.

**Open arithmetic step.** Establish
\(\liminf_{n\to\infty} B_{(n+1)!}(N)=0\) for every fixed \(N\ge1\).
The equivalence with RH is `fixedBlock_liminf_zero_iff_RH`. The upper
bound above still permits a positive limiting deficit. The continuous
multiplicity-sensitive Hardy projection product also remains open in Lean.

## GUE comparison in absolute ordered pairs

Let \(M=N(0,T)\), let \(m_\rho\) be analytic multiplicity, and let \(D_T\)
count ordered pairs of occurrences of different complex roots at the same
ordinate. The full horizontal diagonal is \(\sum_{\rho}m_\rho^2+D_T\).
At the bandwidth in `distinctRootGaussianPrecision`, define \(S_T\) by
subtracting the analytic diagonal and \(M G(a)\) from the full reconstructed
Gaussian power in count units, where
\[
G(a)=\int_{\mathbb R}e^{-a x^2}\bigl(1-\operatorname{sinc}^2(\pi x)\bigr)\,dx .
\]
The capacity and Gaussian comparison theorems use the original occurrence
labels, including analytic repeats. The deterministic bandwidth uses \(M\)
and the least positive unfolded gap capped at one. At that bandwidth each of
the unequal-height contribution and \(M G(a)\) lies in \([0,1/8]\).
The signed reconstruction costs at most \(1/4\), so \(|S_T-D_T|\le3/8\)
and \(\lfloor S_T+1/2\rfloor=D_T\). The signed integral is recorded in
`calibratedSineRootExcess_eq_landau_integral`.

For one right zero \(\rho=\beta+i\gamma\) of positive height, put
\(d_\rho=(2\beta-1)/|\rho|^2\). Every legal scale satisfies
\(B_m(N)\ge d_\rho/8\) as soon as \(N+1\ge64/d_\rho\). Every nonempty
cutoff \(T>1\) containing that zero satisfies \(S_T\ge2m_\rho^2-3/8\).

**Open arithmetic estimate.** Prove \(S_T<1\) for arbitrarily large \(T\).
The checked equivalence is `fixedBlock_liminf_zero_iff_calibrated_sine_excess`.
The GUE two-point law supplies the model term \(G(a)\). A bounded number of
ordered collisions has vanishing weight after division by \(M\), whereas
this estimate is in absolute ordered pairs.

## A signed observation on three reciprocal blocks

At physical scale \(m=K+1\), let \(A_{K,N}\) be the signed Pareto pairing
of the adjoint block residual with the indicator of the first \(N\)
positive sites. Put \(r_K=t_K-P_{S_K}t_K\), \(\Delta=1-C_K\) and \(h=N+1\).
The full signed remainder and its uniform bound are
\[
 h(\Delta-A_{K,N})=m\langle r_K,D_h r_K\rangle,\qquad
 |A_{K,N}-\Delta|\le\Delta/\sqrt h .
\]
This extends the base-space finite-head dilation identity to the actual
optimizers at every legal tail stage. The dilated fit still belongs to the
stage kernel, so its pairing with the residual is zero. The dilation norm
then bounds the remaining autocorrelation. See
`tailBlockResidual_prefix_identity` and `tailBlockResidual_prefix_error`
in [LegalTailBlockOvershoot.lean](RH/LegalTailBlockOvershoot.lean).

At \(N=3\) this gives \(\Delta/2\le A_{K,3}\le3\Delta/2\).
The theorem `tailBlockResidual_three_small_iff_RH` shows that
\(\forall\varepsilon>0,\ \exists K,\ A_{K,3}<\varepsilon\) is equivalent
to RH. The observable only uses the fitted values at physical sites
\(m\le j<4m\), weighted by \(m/[j(j+1)]\) against \(1-v_K(j)\).
An independent arithmetic upper bound making this signed sum arbitrarily
small remains open. The continuous multiplicity-sensitive projection
formula also remains an analytic input to the Lean numerical atom bound.

## Finite Blaschke factors on continuous half-line inputs

[BurnolVolterra.lean](RH/BurnolVolterra.lean) constructs the causal state
\(q_a(t)=e^{-\bar a t}\int_0^t e^{\bar a u}f(u)\,du\) and output
\(T_a f=f-2\Re(a)q_a\). For a finite list \(A\), `cascade_energy`
retains the separate endpoint loss \(2\Re(a)|q_a(R)|^2\) of each
occurrence, using that factor's actual input. For continuous inputs with
finite half-line energy and \(\Re(a)>0\), `state_norm_tendsto_zero` and
`cascade_energy_tendsto` prove that the state decays and the full energy
is preserved. A positive limiting loss would force a positive lower bound
on the sum of the input and output squared magnitudes throughout a tail,
contradicting bounded integrated energy.

At \(\Re(z)\ge0\), given an input transform limit \(F(z)\),
`cascade_laplace_tendsto` proves that the output transform is
\(F(z)\prod_{a\in A}(z-a)/(z+\bar a)\). Repetitions are allowed.
`unitInput_cascade` discharges the energy and transform hypotheses for the
specific input \(e^{-t/2}\) at \(z=1/2\). The output has energy one.
Taking \(a=\rho-1/2\) gives squared factor
\(|(1-\rho)/\rho|^2\) for each occurrence.

The continuous Nyman closed-span identification is already proved.
The remaining projection step is to identify its Hardy image with the
full multiplier range for the actual zero multiset and justify the infinite
passage, including exclusion of additional inner factors. The finite outputs
have prescribed factors; membership in the full legal Nyman space requires
a separate proof. The independent three-block arithmetic upper bound remains open.

## The zero product as an infinite half-line projection

Let \(k(t)=e^{-t/2}\) in \(L^2(0,\infty)\), and let \(F_n\) be a monotone
exhaustion of the actual zeros \(\Re\rho>1/2\) by finite sets. Start with
the Volterra factors of \(F_0\). At each step append the factors of
\(F_{n+1}\setminus F_n\) on the input side, repeating \(\rho-1/2\) with
its analytic multiplicity \(m_\rho\). Write \(W_n\) for the closed range of
the resulting isometry and \(W=\bigcap_n W_n\). Then \(P_{W_n}k\to P_W k\)
in Hilbert norm, and
\[
 \|P_Wk\|^2=B^2,\qquad
 \|P_{W_n}k-P_Wk\|^2=
 \prod_{\rho\in F_n}\left|\frac{1-\rho}{\rho}\right|^{2m_\rho}-B^2 .
\]
The scalar \(B^2\) is the actual infinite zero product. The construction
also covers an empty or finite zero set. Countability follows from positivity
and summability of the individual defects. See
[BurnolVolterraProjection.lean](RH/BurnolVolterraProjection.lean), especially
`exists_exhaustive_zero_tower`, `intersectionRange_projection_energy` and
`prefixProjection_error`.

**Remaining analytic identification.** For the logarithmic isometry
\(Uf(t)=e^{-t/2}f(e^{-t})\), prove \(U\mathcal N=W\) for the actual
continuous Nyman space. This is where one must account for all common
inner factors. The scalar projection theorem for \(W\) above holds
without this identification. The target for \(\mathcal N\) is Burnol's
[Theorem 1.2](https://arxiv.org/abs/math/9910055).

**Coprime witnesses.** Let \(a,b\) be the scaled predecessor optimizers
at any common multiple \(L+1\) of \(K+1\) and \(J+1\). Then
\[
 (L+1)\|a-b\|^2 \le 2[(C_*-C_K)+(C_*-C_J)].
\]
Thus their scaled squared disagreement tends to zero whenever both
predecessors diverge, uniformly over the common multiple, including
coprime predecessor scales. See `two_lift_discrepancy_le` and
`two_lift_discrepancy_tendsto` in
[LegalTailMeanCapacityDilation.lean](RH/LegalTailMeanCapacityDilation.lean).
An independent estimate making the actual signed three-block sum arbitrarily
small would exclude a positive deficit. Weak-* compactness still permits
the residual atom \((1-C_*)\delta_0\).

## Restricted rational trials and zero multiplicity of individual symbols

For any finite complex trial \(f=\sum_i c_i g_{a_i}\) with
\(0\le a_i\le A\), \(1/3\le A\le1/2\), put \(v=1/2-A\).
The full squared error satisfies \(\|1-f\|_2^2\ge v/(1+8v)\).
In particular trials supported on parameters at most \(1/3\) have
squared error at least \(1/14\), independently of denominators and
coefficient size. On the cells above \(A\), each generator equals
\(a_i\lfloor 1/t\rfloor\); the two-cell minimum is attained at the
common scalar \(z=(1+4v)/(1+8v)\).

More generally, for \(a_i\le 1/(N+1)\), \(N\ge1\), let
\(h=\sum_{j=1}^N 1/(j+1)=H_{N+1}-1\). Minimizing the exact error on
the first \(N\) reciprocal cells over the common scalar gives
\[
 \|1-f\|_2^2 \ge \frac{N}{N+1}-\frac{h^2}{N-h}.
\]
The right side tends to one by the classical harmonic sum estimate.
These estimates apply also to coprime rational parameters satisfying the
cutoff. Approximating one requires trials outside such restricted families.
See `smallParameter_trial_error` and `smallParameter_harmonic_error` in
[NymanWitnessCutoff.lean](RH/NymanWitnessCutoff.lean).

For each fixed \(0<a<1\), the actual symbol
\(M_a(s)=(a-a^s)\zeta(s)/s\) has exactly the analytic order of zeta at
every \(s\ne0\) with \(\Re s<1\). The numerator has the ordinate-uniform
lower bound \(|a-a^s|\ge a^{\Re s}-a\).
See `symbol_order_left_of_one` in [NymanWitnessCutoff.lean](RH/NymanWitnessCutoff.lean).
This verifies the multiplicity calculation for each symbol individually.
Identifying the whole logarithmic Nyman space with the Volterra
intersection still requires an operator or Hardy-space argument.
An independent upper bound on the unrestricted approximation error remains open.

## Pairwise coprime reciprocal conductors cannot saturate

For \(f(t)=\sum_{d\in S}c_d g_{1/d}(t)\), write \(f_n\) for its constant
value on \((1/(n+1),1/n]\). On that cell the generator equals
\(n/d-\lfloor n/d\rfloor\). The two linear functionals
\(2f_1-f_2\) and \(2f_1-f_3-f_5+f_6\) vanish when conductors 2 and 6,
respectively, are absent. Both functionals take the value one on the
constant target. Their squared dual norms for cell weights \(1/[n(n+1)]\)
are 14 and 92. Consequently omission of either conductor gives
\(\|1-f\|_2^2\ge1/92\). A pairwise coprime denominator set always omits
at least one, even when its size and its complex coefficients are unrestricted.
See `reciprocal_missing_two_or_six_error` and `pairwise_coprime_reciprocal_error`
in [NymanCoprimeReciprocal.lean](RH/NymanCoprimeReciprocal.lean).

This obstruction is specific to generators with parameter \(1/d\).
Families allowing both conductors, or general rational numerators,
remain available. The full Hardy range identification and an independent
estimate excluding a positive limiting deficit remain open.

## Coprime rational trials with free numerators

Let \(P\) contain arbitrarily large primes and fix any denominator cutoff
\(B\). Form finite trials with arbitrary complex coefficients and one
generator \(g_{b/p}\) per selected prime, where \(p\in P,\ p>B\) and
\(0<b<p\). The closure of this set of trials in complex \(L^2(0,1)\)
equals the full continuous Nyman space. Its squared distance to one
is exactly \(1-C_*\). This holds for any such \(P\), including all primes.
The closure is taken before adding arbitrary trials together. For addition,
approximate the first summand, then pass its largest denominator as the
cutoff for the second summand. Rounding \(a\) down to \(\lfloor pa\rfloor/p\)
has parameter error less than \(1/p\); continuity gives convergence in norm.
See `primeTrial_closure_eq_closedSpace` and `primeTrial_infDist_sq` in
[NymanPrimeDenominatorTrials.lean](RH/NymanPrimeDenominatorTrials.lean).

The six-cell lower bound \(1/92\) applies to the reciprocal family \(b=1\).
Producing prime-denominator trials whose residuals tend to zero still
requires an independent estimate for the full Nyman distance.

## Mellin evaluation on the physical generators

For \(0<a<1,\ 0<\Re s<1\), inversion and dilation of the convergent
fractional-part Mellin integral give the actual interval transform
\[
 \int_0^1 t^{s-1}g_a(t)\,dt=(a-a^s)\zeta(s)/s.
\]
Its analytic order at every point in this strip equals that of zeta.
On \(1/2<\Re s<1\) evaluation is represented by the interval \(L^2\)
kernel \(\overline{t^{s-1}}\). Every right zero therefore annihilates
the full completed continuous Nyman space under this evaluation.
These statements are `generator_interval_mellin`, `generator_interval_mellin_order` and
`closedSpace_le_mellin_ker` in [NymanGeneratorMellin.lean](RH/NymanGeneratorMellin.lean).

For the explicit meromorphic symbol \(M_a\), \(\sigma M_a(\sigma)\to a\)
as \(\sigma\to+\infty\). Thus no \(\tau>0\) permits an eventual bound
\(|M_a(\sigma)|\le C e^{-\tau\sigma}\). See `symbol_no_positive_delay`.
The full identification of the logarithmic Nyman image with the Volterra
intersection remains open in Lean. Pointwise annihilation and generator
multiplicities alone do not establish the reverse range inclusion or
exclude every singular inner factor. The product formula for the Volterra
intersection and the capacity formula for the Nyman space remain available
without assuming saturation. [Burnol, equation (2.3) and Theorem 1.2](https://arxiv.org/abs/math/9910055).

## Effective prime-denominator approximation

The qualitative rounding step now has an explicit physical L² modulus.
For 0 ≤ a < b ≤ 1 and δ=b−a, `generator_sub_norm_sq_le` proves
‖g_b−g_a‖² ≤ 2δ(4+log(1/δ)). The disjoint-jump theorem
`generator_sub_norm_sq_lower_floor` gives the matching harmonic lower bound
(δ/4)H_floor(a/(2δ)). Both are unconditional statements about actual generators.

`primeRoundedTrial_error` gives Σ |c_i| sqrt(2(4+log p_i)/p_i) as the
rounding cost for a specified finite trial. If A=Σ|c_i| and ε>0, choose
q=max(1,A/ε) and distinct increasing primes p_i≥16q²(1+log q), also
p_i>1/a_i and above the prescribed cutoff. Then the rounding cost is ≤ε.
Exact finite head integrals and the tail bound τ(1+A)² give finite residual
certificates. See [proof, declarations, and external arithmetic example](NYMAN_GENERATOR_MODULUS.md).

These results do not produce trials with residuals tending to zero.
Capacity saturation C_*=1 remains Open. The existing prime-trial distance
identity still equals the full capacity deficit 1−C_*.

## Interior Mellin multiplicities and one-period rational witnesses

On the open strip `1/2 < Re(s) < 1`, the minimum analytic order of the
physical Mellin transforms of all vectors in the completed Nyman space
equals the analytic order of zeta. Every vector inherits every vanishing
derivative, and the parameter `1/2` generator attains the minimum.
See `isLeast_closedSpace_mellin_orders` in
[NymanMellinMultiplicity.lean](RH/NymanMellinMultiplicity.lean).

For a rational trial with common denominator `Q ≥ 1`, let `J_Q` be its
squared residual integrated against `du/u²` over `1 ≤ u ≤ Q+1` in the
reciprocal variable. Its full squared error is at most `4 J_Q`, independently
of its coefficients. On all cells `kQ ≤ u < kQ+1`, `k ≥ 1`, the trial
vanishes for legal parameters, giving the lower bound
`Σ 1/[kQ(kQ+1)]`. Free numerators and pairwise coprime denominators are
allowed. The theorem `capacity_deficit_le_one_period` gives `1−C_* ≤ 4 J_Q`.
See [NymanRationalPeriod.lean](RH/NymanRationalPeriod.lean) and the
[proofs and continuation notes](NYMAN_MELLIN_MULTIPLICITIES_AND_RATIONAL_TRIALS.md).

The common interior divisor is now determined in Lean. Identifying the
whole logarithmic Nyman image with the Volterra intersection still requires
a range theorem. Burnol's projection formula is known in the literature.
Producing trials with vanishing one-period errors, or independently
excluding the positive weak-* residual atom, remains open.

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

See the [paper arguments](VOLTERRA_RANGE_AND_TRIAL_MASS.md) for the forward inclusion and the coefficient mass obstruction.

## Forward inclusion and the exact capacity gap

[BurnolNymanProductGap.lean](RH/BurnolNymanProductGap.lean) proves
`mem_productRange_iff_order` for every finite list of half-line factors.
The Laplace transform is holomorphic on the open right half-plane by
dominated differentiation, and one factor adds exactly one to the order
at its parameter. The single-factor range theorem permits stripping the
factors successively, including repetitions.

For the physical logarithmic map \(Ux(t)=e^{-t/2}x(e^{-t})\),
`logImage_inner` preserves inner products and `logImage_laplace` identifies
its Laplace transform with the Mellin transform at \(z+1/2\). Counting
each actual zero with its analytic multiplicity now gives
\(U\mathcal N\subseteq W\) for every monotone tower by
`logImage_mem_intersection`. This formalizes the forward inclusion from
the preceding paper argument by analytic orders. Wolfram simplified
\(e^{-zu}e^{-u/2}/e^{-u}-(e^{-u})^{z-1/2}\) to zero for positive \(u\).
The integral substitution itself is proved in Lean.

For every exhaustive monotone tower, with \(k(t)=e^{-t/2}\),
`product_capacity_gap` proves
\[
 B^2-C_*=\|P_W k-U(P_{\mathcal N}1)\|^2 .
\]
Here \(B^2\) is the product over all right zeros with analytic multiplicity.
Existence of a tower gives the unconditional \(C_*\le B^2\).
`capacity_eq_product_iff` identifies the remaining scalar obligation
precisely as \(P_W k\in U\mathcal N\). Full reverse inclusion is sufficient.
See [Burnol, Theorem 1.2 and Lemma 2.4](https://arxiv.org/pdf/math/9910055).

For each legal rational trial, including free numerators at distinct prime
denominators, `product_deficit_le_one_period` gives \(1-B^2\le4J_Q\).
The stronger existing estimate \(1-C_*\le4J_Q\) continues to require a
sequence with \(J_Q\to0\) to exclude a positive limiting deficit. Equality
\(C_*=B^2\) alone still leaves the value of the product to determine.

For \(Q\ge3\), the coefficient-independent witness bound improves to
\(1-C_*\le\|1-f\|^2\le2J_Q\) by `rationalTrial_one_period_upper_two`
and `capacity_deficit_le_one_period_two` in [NymanRationalPeriod.lean](RH/NymanRationalPeriod.lean).
On the first period \(1<u\le Q+1\), one has \(3u\le4Q\), so
\((3k+4)u\le4(u+kQ)\). The identity
\((3k+4)^2-8(k+1)(k+2)=k^2\), checked with Wolfram, bounds the
translated weight ratio by \(2/((k+1)(k+2))\). These bounds sum to two.
A trial with \(2J_Q<1-C_K\) therefore suffices for a strict gain at
some multiple of the predecessor scale. No such trial family is assumed.
