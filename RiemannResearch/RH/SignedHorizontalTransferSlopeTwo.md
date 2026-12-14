# The signed horizontal transfer through frequency \(2\log T\)

Let \(L=\log T\). Sum over all nontrivial zero occurrences \(\rho=\beta+i\gamma\) with \(0<\gamma\le T\), retaining analytic multiplicity. In the repository's angular-frequency convention define
\[
 P_T(u)=\sum_\rho e^{iu\gamma},\qquad
 Z_T(u)=\sum_\rho e^{u(\rho-1/2)},\qquad
 D_T(u)=\frac{P_T(u)-Z_T(u)}{T}.
\]
Thus a circle character \(e^{2\pi i k\alpha\gamma}\) has \(u=2\pi k\alpha\). These are the actual ordinate and centered Landau sums. [Repository definitions and reflection](../Analysis/ActualZeroOrdinate.lean#L121)

**Theorem.** As \(T\to\infty\),
\[
             |D_T(u)|\ll \frac{|u|^2}{L}
             \qquad (|u|\le 2L)
\]
with one constant. For \(0<|u|=o(\sqrt L)\) this gives convergence to zero. In the added range \(|u|\asymp L\) the conclusion is a bound of order \(L\). The high-frequency argument uses the signed Landau sum and retains all occurrences. The unsigned slope-two density estimate for \(\#\{\beta\ge\sigma\}\), and a slope-two bound on the absolute horizontal Taylor remainder term by term, remain separate analytic questions.

## Small frequencies

Use any fixed published one-logarithm density slope \(a>0\), for example Selberg's \(a=1/4\). If \(d_\rho=|\beta-1/2|\), reflection and that bound give \(H_T(t)=\#\{d_\rho>t\}\le C TL e^{-aLt}\) for \(0\le t\le1/2\). Put \(v=|u|\) and fix \(0<b<a\), for instance \(b=1/8\). Reflection at each ordinate gives \(Z_T(u)=\sum_\rho e^{iu\gamma}\cosh(u d_\rho)\). For \(v\le bL\), finite layer cake therefore gives
\[
 |D_T(u)|\le T^{-1}\int_0^{1/2} v\sinh(vt)H_T(t)\,dt
 \le C L\frac{v^2}{a^2L^2-v^2}
 \ll_{a,b} \frac{v^2}{L}.
\]
At \(u=0\) the two sums agree. Baluyot's Theorem 1.2.1 supplies every fixed \(0<a<8/7\) for this absolute majorization. The unsigned tail estimate has its own strict slope range. [Ford–Zaharescu, Lemma 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf) · [Baluyot, Theorem 1.2.1](https://hdl.handle.net/1802/32855) · [Lean transfer with its density premise](../Analysis/ActualZeroHorizontalHarmonicRate.lean)

## Intermediate frequencies

It suffices to treat \(u>0\). The reflected expression gives \(P_T(-u)=\overline{P_T(u)}\) and \(Z_T(-u)=\overline{Z_T(u)}\). Put \(x=e^u\). By Riemann–von Mangoldt, \(|P_T(u)|\le N(T)\ll TL\). If \(bL\le u\le(3/2)L\), the uniform Landau formula gives
\[
 \left|\sum_{0<\gamma\le T} x^\rho\right|
 \ll T\log(2x)+ x\log^2(2xT)+\frac{L}{\log x}.
\]
The nearest-prime-power term costs \(O(T\log(2x))\) including exact and arbitrarily close resonances. Dividing by \(T\sqrt x\) bounds \(|Z_T(u)|/T\) by \(O_b(L)\): the middle error costs \(O(T^{-1/4}L^2)\) since \(x\le T^{3/2}\). Because \(u\ge bL\), \(L\le b^{-2}u^2/L\). [Ford–Zaharescu, Lemma 1, equation (3.1)](https://ford126.web.illinois.edu/wwwpapers/fz.pdf)

## High frequencies, including \(x=T^2\)

We claim, uniformly for \(T^{3/2}\le x\le T^2\),
\[
               \left|\sum_{0<\gamma\le T}x^\rho\right|\ll xL.       \tag{1}
\]
Use \(c=1+1/\log x\), so \(x^c=ex\). Choose a fixed positive height \(t_0\) below the first positive zero ordinate. On the contour with real edges \(-1,c\) and imaginary edges \(t_0,T'\), integrate \((\zeta'/\zeta)(s)x^s\). Its residues are the zero occurrences in this rectangle, with their multiplicities. The pole and trivial zeros are below the rectangle. We take \(T'\in[T,T+1]\) with
\[
        \sup_{-1\le\sigma\le2}|(\zeta'/\zeta)(\sigma+iT')|\ll L^2 .
\]
Indeed the unit-height zero count is \(O(L)\) including multiplicity; remove intervals of radius a sufficiently small constant divided by \(L\) around the ordinates in \([T-1,T+2]\), leaving a point of \([T,T+1]\). Titchmarsh's local partial-fractions formula then gives the displayed estimate. [Titchmarsh, Theorems 9.2 and 9.6(A)](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf) · [Actual good-height bounds in Lean](../Analysis/ActualZetaGoodLandauHorizontals.lean)

The top integral costs \(O(L^2 x^c/\log x)=O(xL)\), retaining the factor \(1/\log x\) from horizontal integration. The bottom costs \(O(x/\log x)\) by compactness of the fixed zero-free segment. The functional equation and the absolutely convergent logarithmic derivative at \(2-it\) give \(|(\zeta'/\zeta)(-1+it)|\ll\log(2+t)\). Thus the left side costs \(O(TL/x)\). Finally the zeros with \(T<\gamma\le T'\) cost \(O(xL)\) by the same unit-height bound and \(\beta<1\).

On the right vertical line absolute convergence and integration of each mode give
\[
 \left|\int_{c+it_0}^{c+iT'}(\zeta'/\zeta)(s)x^s\,ds\right|
 \ll x^c\sum_{n\ge2}\frac{\Lambda(n)}{n^c}
               \min\!\left(T,\frac{1}{|\log(x/n)|}\right).
                                                               \tag{2}
\]
At \(n=x\) use \(T\). For \(n\notin[x/2,2x]\), the reciprocal logarithm is bounded. The contribution is \(O(x\log x)\), since \(\sum_n\Lambda(n)n^{-c}=-\zeta'(c)/\zeta(c)\ll1/(c-1)\).

On \([x/2,2x]\), the factors \((x/n)^c\) are bounded. The [finite interval sieve below](#an-unconditional-finite-interval-sieve) bounds the total \(\Lambda\)-mass within radius \(h\) of \(x\) by \(130h\) as soon as \(x^{1/3}\le h\). It includes all higher powers and has no upper restriction on \(h\).

Write \(h_0=x/T\). The lower cutoff \(x\ge T^{3/2}\) ensures \(h_0\ge x^{1/3}\). For \(|n-x|\le h_0\), the cost in (2) is \(O(Th_0)=O(x)\). Each annulus \(h<|n-x|\le 2h\), \(h=2^j h_0\), lies in two intervals of length at most \(h\); on this band \(1/|\log(x/n)|\ll x/h\). Each annulus contributes \(O(x)\). There are \(O(\log(2T))\) annuli, so (2) is \(O(xL)\). This proves (1).

Consequently \(|Z_T(u)|/T\ll \sqrt x\,L/T\ll L\) throughout \((3/2)L\le u\le 2L\). Together with \(|P_T(u)|/T\ll L\) and \(u\ge(3/2)L\) this yields the claimed \(O(u^2/L)\) bound right up to \(u=2\log T\). The same proof permits \(x\le A T^2\) for each fixed \(A\ge1\), with a constant depending on \(A\). The Lean proof [signed_transfer_two_log](../Analysis/SharpHorizontalTransfer.lean) includes both endpoints of the stated range. The only remaining analytic hypothesis is a single positive uniform Selberg slope. The following ordinary interval estimate, including higher powers, is now unconditional in Lean.
\[
 \sum_{n\in S}\Lambda(n)\le Ch,\qquad
 1\le x,\quad h>0,\quad x\le h^3,\quad S\subseteq[x-h,x+h]\cap\mathbb N.
\]

### An unconditional finite interval sieve

[The Lean estimate](../Analysis/MangoldtIntervalBound.lean) has \(C=130\).
It includes prime powers of every exponent, allows real \(x,h\), keeps
both boundary points and covers arbitrary subsets. Here is the finite proof.

Remove \(0\), which has zero weight, and put \(a=\max(0,\lceil x-h\rceil-1)\)
and \(b=\lfloor x+h\rfloor\). Then \(S\setminus\{0\}\subset(a,b]\),
\(b-a\le 3h\), and \(1\le b\le 2h^3\) since \(h\ge1\).
Set \(z=\lfloor h^{1/4}\rfloor\) and
\[
 G=\sum_{k\le z}\frac{\mu(k)^2}{k},\qquad
 w_d=d\!\sum_{\substack{k\le z\\d\mid k}}
           \frac{\mu(k/d)\mu(k)}{k},\qquad
 W(n)=\sum_{\substack{d\le z\\d\mid n}} w_d.
\]
All divisor and sieve indices are positive. Clearly \(1\le G\le z\)
and \(|w_d|\le z\), since \(d/k\le1\) in the sum. If the least prime
factor of \(n\) exceeds \(z\), then \(W(n)=w_1=G\).
Writing every positive integer as a square times a squarefree integer gives
\[
 \log(z+1)\le H_z\le G\sum_{j=1}^{z}j^{-2}\le 2G.
\]
The last step telescopes \(j^{-2}\le 2(1/j-1/(j+1))\).
Thus \(\log b\le13\log(z+1)\le26G\).

[The weight calculation](../Analysis/IntervalSelbergWeights.lean) uses
Möbius inversion on multiples to obtain
\(\sum_{d\le z,\,l\mid d}w_d/d=\mu(l)/l\).
Expanding \((d,e)=\sum_{l\mid d,\,l\mid e}\varphi(l)\) gives the exact diagonal form
\[
 A=\sum_{d,e\le z}\frac{w_dw_e}{[d,e]}
   =\sum_{l\le z}\varphi(l)\frac{\mu(l)^2}{l^2}\le G.
\]
For \(q=[d,e]\), write
\(R_q=\lfloor b/q\rfloor-\lfloor a/q\rfloor-(b-a)/q\).
[Counting multiples](../Analysis/TranslatedIntervalSieve.lean) gives
\[
 \sum_{a<n\le b} W(n)^2
 =(b-a)A+\sum_{d,e\le z} w_dw_e R_{[d,e]}
 \le (b-a)G+z^4.
\]
The signed remainder retains the difference of both endpoint errors and
\(|R_q|\le1\).

For each least prime factor \(p\le z\), only powers of \(p\) can have
nonzero weight. They all divide \(p^J\) where \(J=\lfloor\log_p b\rfloor\).
Their combined mass is at most \(\sum_{d\mid p^J}\Lambda(d)=\log(p^J)\le\log b\).
This also works for any subset of the powers. For larger least prime factors
use \(\Lambda(n)\le\log b\) and \(W(n)^2/G^2=1\). Consequently
\[
 \sum_{n\in S}\Lambda(n)
 \le z\log b+\frac{\log b}{G^2}\big((b-a)G+z^4\big)
 \le 26h+104h=130h .
\]
Here \(zG\le z^2\le h\), \(z^4\le h\) and \(G\ge1\).
This proves the interval input in [MangoldtLogWindows](../Analysis/MangoldtLogWindows.lean)
without invoking Brun–Titchmarsh.

### Where the last logarithm is saved

Write \(Q=e^{u/2}\) for \(u>0\). When \(Q L\le T\), the old moving-edge remainder \(O(Q L^2)\) already costs \(O(TL)\). Thus [signed_landau_interior](../Analysis/SharpHorizontalTransfer.lean) bypasses the sieve on \(1\le |u|\le 2L-2\log L\). For the remaining interval \(QL>T\) forces \(2u\ge3L\) eventually. [MangoldtLogWindows](../Analysis/MangoldtLogWindows.lean) gives
\[
 \sum_{|\log n-u|\le r}\frac{\Lambda(n)}n\ll r,\qquad r\ge1/T.
\]
For \(r\le1\) the physical radius \(3rx\) is admissible and \(n\ge x/3\). For \(r\ge1\) split the logarithmic range into unit intervals. [LogPrimeEdgeLayers](../Analysis/LogPrimeEdgeLayers.lean) sums the exact resonance core and at most \(\lceil4L\rceil\) doublings. Beyond the last radius the kernel saves \(1/L\) against the unconditional quadratic Dirichlet mass. [SharpMovingLandau](../Analysis/SharpMovingLandau.lean) keeps the factor \(1/u\) on the horizontal edges and uses \(LQ\le Tu\). The comparison with the actual cutoff retains each occurrence in the last height interval. The theorem [signed_landau_two_log](../Analysis/SharpHorizontalTransfer.lean) now bounds the signed sharp Landau sum by \(O(TL)\) unconditionally throughout \(1\le |u|\le 2L\).

## Smooth dyadic heights reach \(2\log T+2\log\log T\)

Let \(\psi\) be any fixed real-valued \(C_c^\infty((1,2))\) function. Define \(P_{\psi,T}\) and \(Z_{\psi,T}\) by multiplying each of the preceding summands by \(\psi(\gamma/T)\), summing over all positive zero occurrences, and put \(D_{\psi,T}=(P_{\psi,T}-Z_{\psi,T})/T\). Then
\[
  |D_{\psi,T}(u)|\ll_\psi |u|^2/L,\qquad
  |u|\le 2L+2\log L .                                               \tag{3}
\]
This extra bandwidth is for a smooth dyadic height weight. The preceding unweighted theorem uses a sharp upper height \(T\).

For \(|u|\le 2L\), apply partial summation to the sharp-height theorem. Indeed \(P_{\psi,T}-Z_{\psi,T}\) equals
\(-T^{-1}\int_T^{2T}\psi'(v/T)(P_v(u)-Z_v(u))\,dv\);
on this interval \(2\log v\ge2L\). Reflection reduces the remaining range to \(u>0\). There \(T^2\le x=e^u\le T^2 L^2\), so \(\log x\asymp L\). We will show
\[
             \left|\sum_\rho x^\rho\psi(\gamma/T)\right|\ll_\psi x. \tag{4}
\]

Keep \(c=1+1/\log x\) and the fixed bottom height \(t_0\). Write the residue integral for the sharp sum with upper edge at \(v\in[T,2T]\) except at the finitely many ordinates. Multiply the residue formula by \(-\psi'(v/T)/T\) and integrate in \(v\). This gives the Cauchy–Green formula here by averaging ordinary rectangles. Each residue gets weight \(\psi(\gamma/T)\), since the portion of \(v\) above \(\gamma\) integrates to precisely this value. The fixed bottom integral vanishes since \(\int_T^{2T}\psi'(v/T)\,dv=0\). Each vertical side now integrates the function \((\zeta'/\zeta)(\sigma+it)x^{\sigma+it}\) against \(\psi(t/T)\,dt\). The averaged top side has absolute value at most
\[
  \frac{\|\psi'\|_\infty}{T}
    \int_{T}^{2T}\int_{-1}^{c}
       x^\sigma |(\zeta'/\zeta)(\sigma+it)|\,d\sigma\,dt .           \tag{5}
\]
The bounds below prove absolute integrability, including across the isolated logarithmic-derivative poles. Hence ignoring the finite exceptional set of top heights and taking these integrals is justified.

On the right edge, two integrations by parts give
\(\left|\int \psi(t/T)e^{it\log(x/n)}dt\right|\ll_\psi T(1+T|\log(x/n)|)^{-2}\), including \(n=x\). Off \([x/2,2x]\) the corresponding prime-sum contribution is \(O_\psi(x\log x/T)\). On that band use \(h_0=x/T\) and the same short-interval estimate proved above. The central interval costs \(O_\psi(x)\); the shell with \(h=2^j h_0\) costs \(O_\psi(hT(1+2^j)^{-2})=O_\psi(x2^{-j})\). Summing gives \(O_\psi(x)\). The left edge contributes \(O_\psi(TL/x)\).

For (5), Titchmarsh's Theorem 9.6(A) bounds the absolute logarithmic derivative by \(O(L)+\sum_{|\gamma-t|\le1}|\sigma+it-\rho|^{-1}\) on the full rectangle. Each such singular kernel has a bounded area integral over \(-1\le\sigma\le c,\ |t-\gamma|\le1\), uniformly in \(\rho\): the translated rectangle is contained in a disk of fixed radius, where the polar integral of \(1/|z|\) is finite. On \(\sigma\le7/8\), bound \(x^\sigma\le x^{7/8}\); there are \(O(TL)\) poles in the enlarged height window. This portion of (5) costs \(O_\psi(x^{7/8}L)\). On \(7/8\le\sigma\le c\), the poles with \(\beta\le3/4\) have distance at least \(1/8\) from the evaluation point; their local count is \(O(L)\) by Riemann–von Mangoldt. This gives, together with the \(O(L)\) background, \(O_\psi(xL/\log x)\). For poles with \(\beta>3/4\), bound \(x^\sigma\le e x\) and use the same bounded area integral per occurrence. Their number through \(2T+1\) is \(O(T)\), already by any fixed positive Selberg density slope (or by Ingham at the fixed abscissa \(3/4\)). These poles contribute \(O_\psi(x)\) to (5). Thus all parts are \(O_\psi(x)\), giving (4).

Finally \(|P_{\psi,T}|/T\ll_\psi L\) by total counting, and \(|Z_{\psi,T}|/T\ll_\psi \sqrt{x}/T\le C_\psi L\) by (4). This proves (3), since in the additional band \(|u|^2/L\asymp L\). The finite interval bound and fixed-strip zero count suffice for (4). The comparison at low frequencies in (3) additionally uses a positive uniform Selberg slope.


### The averaged identity in Lean

The sharp and smooth estimates use the same centered exponential. Let
\(v>0,\ c=1+1/v,\ Q=\exp(v/2)\), and choose a fixed good bottom \(A\in[8,9]\).
Write \(g(t)=-\psi'(t/T)/T\) on \([T,2T]\), so \(\int g=0\).
Use \(H_v(t)\) for the left-to-right horizontal integral
\[
 H_v(t)=\frac1{2\pi i}\int_{-1}^{c}
 e^{v(\sigma+it-1/2)}(\zeta'/\zeta)(\sigma+it)\,d\sigma
\]
and \(\ell_v(A,t)\) for the upward left integral, including its normalizer.
The rectangle contributes \(H_v(A)-H_v(t)\) and subtracts \(\ell_v(A,t)\).
Define
\[
 W(\xi)=\int_T^{2T}g(t)\left(\int_A^t e^{i\xi y}\,dy\right)dt.
\]
The exact formula in [averaged_rectangle](../Analysis/AveragedLandauRectangle.lean),
specialized in [dyadic_rectangle](../Analysis/SmoothHorizontalTransfer.lean), is
\[
 Z_{\psi,T}(v)=
 -\frac{eQ}{2\pi}\sum_{n\ge 2}\frac{\Lambda(n)}{n^c}W(v-\log n)
 -\int_T^{2T}g(t)\big(\ell_v(A,t)+H_v(t)\big)\,dt .
\]
Here \(e=\exp(1)\). The theorem uses the left primitive inside the average.
It needs no interchange across a zero. Only the null set of zero ordinates
is excluded from the sharp rectangle identity. The fixed sum through \(A\)
and the bottom edge vanish separately by zero mass. In
[average_cutoff](../Analysis/AveragedLandauRectangle.lean) every copy at
\(0<\gamma\le2T\) gets the integral of \(g\) from \(\max(T,\gamma)\) to \(2T\).
[dyadic_cutoff_identity](../Analysis/SmoothHorizontalTransfer.lean) evaluates
this integral as \(\psi(\gamma/T)\), including both endpoints.

For \(g(T)=g(2T)=0\), \(|g|\le M/T\) and \(|g'|\le M/T^2\),
the elementary bound is \(|W|\le 2MT\). At \(\xi\ne0\), cancel the constant
of the primitive and integrate by parts once more to obtain
\((i\xi)^2 W(\xi)=-\int_T^{2T}g'(t)e^{i\xi t}dt\). Hence
\[
 |W(\xi)|\le\frac{8MT}{(1+T|\xi|)^2}
\]
also at resonance. [averagedKernel_bound](../Analysis/SmoothHeightKernel.lean)
feeds this into [smoothEulerSide_bound](../Analysis/SmoothEulerTransfer.lean),
the uncapped estimate used by `smoothEulerSide_extended_band`.
The class `DyadicTest ψ d e` takes two successive derivatives \(d,e\)
with \(e\) continuous, zero values of \(\psi\) on \((-\infty,1]\) and at 2,
and zero first derivatives at 1 and 2. The finite sums never sample arguments
above 2. This includes every real test in \(C_c^\infty((1,2))\).

### Integrable poles and the fixed strip

[LocalLandauPoles](../Analysis/LocalLandauPoles.lean) uses the checked
zeta23 disk expansion on the right and the functional equation on the left.
It places all poles in the positive cutoff through \(3T\) and uses
\(|t-\gamma|\le 2\), accommodating the actual disk radius \( (22/25)(91/50)\).
The sum of their local multiplicities and the regular part are \(O(L)\).
There is no extra partial-fraction premise.

For \(b\in\mathbb R\) put \(r_b(x)=|x-b|^{-1/2}\) when \(0<|x-b|\le4\),
zero otherwise. Its integral equals 8. Away from two null coordinate lines,
on the box of radii 4,
\[
 \frac1{|\sigma+it-\rho|}\le r_\beta(\sigma)r_\gamma(t).
\]
Thus the area integral is at most 64, uniformly in the pole.
[PlanarPoleMajorant](../Analysis/PlanarPoleMajorant.lean) proves the product
bound and integrability. This avoids any zero-spacing assumption.

For \(v\ge 2L\), write \(E(\sigma)=e^{v(\sigma-1/2)}\).
The bound used in [AveragedLandauTop](../Analysis/AveragedLandauTop.lean)
for one local pole is
\[
 \frac{E(\sigma)}{|\sigma+it-\rho|}
 \le 8E(\sigma)+Q\left(\frac4L+e\,\mathbf1_{\{\beta\ge3/4\}}\right)
             r_\beta(\sigma)r_\gamma(t).
\]
Indeed \(\sigma\le7/8\) gives \(E\le Qe^{-v/8}\le4Q/L\).
If \(\sigma\ge7/8\) and \(\beta<3/4\), horizontal separation pays for
the pole. Otherwise \(E\le eQ\). The regular and separated terms integrate
using \(\int_{-1}^{c} E\le eQ/v\), saving one logarithm. The remaining
sum of coefficients is bounded by
\[
 4N(3T)/L + eN_+(3/4,3T)\ll T.
\]
The fixed-strip count is now an explicit premise of `polePrice_budget`,
`averaged_left_top` and `smooth_landau_high`:
\[
 \exists B>0,\qquad N_+(3/4,X)\le BX\quad\hbox{eventually in }X.
\]
It can be supplied in two independent ways. The checked
[Ingham estimate](../Analysis/ActualInghamDensityBound.lean) gives
\(N_+(3/4,X)\ll X^{3/5}(\log X)^5\), which retains the unconditional
uncentered high-frequency theorem.

The requested Selberg route is formalized in
[FixedAbscissaSelberg](../Analysis/FixedAbscissaSelberg.lean).
If \(N_+(\sigma,X)\le C X^{1-a(\sigma-1/2)}\log X\), \(a>0\), and
\(1/2<\sigma\le1\), put \(\delta=a(\sigma-1/2)>0\). The elementary
bound \(\log X\le X^\delta/\delta\) proves
\[
 N_+(\sigma,X)\le \frac{C}{a(\sigma-1/2)}X.
\]
At \(\sigma=3/4\) this is exactly \(4CX/a\), with every threshold copy
retained. For a strictly-right count, use its inclusion in this inclusive
count. `smooth_signed_transfer` supplies its fixed-strip premise by
this conversion from the same explicit Selberg hypothesis already used
at low frequencies. There is no new moving-abscissa or slope-two input.

The \(M/T\) factor now gives \(O_M(Q)\) for the averaged top.
The existing left primitive is \(O(L)\) here. Thus the combined
left and top estimate uses only the displayed fixed-abscissa count.

For comparison with the uncentered paper calculation, if \(x=e^v\) and
\(v\ge2L\), the area bound can be written
\[
 \frac1T\int_T^{2T}\int_{-1}^{1+1/v}
 x^\sigma\left|\frac{\zeta'}{\zeta}(\sigma+it)\right|\,d\sigma\,dt
 \ll x^{7/8}L+\frac{xL}{v}
       +\frac{x\,N_+(3/4,3T)}{T}.
\]
Here \(L/v\le1/2\) and \(Le^{-v/8}\le4\), so the whole expression is
\(O(x)\). This is an area statement: a horizontal slice exactly at a zero
ordinate need not be absolutely integrable. The proof removes only the
null exceptional set and controls the actual two-dimensional singularities.

### Consequences for Compact Orbit

The [smooth transfer theorems](../Analysis/SmoothHorizontalTransfer.lean)
separate the unconditional upper band from the comparison near zero.

* The finite interval sieve gives the unconditional signed estimate
  \(|Z_{\psi,T}(u)|\ll_\psi e^{|u|/2}\) for **all** \(|u|\ge2L\).
  The theorem
  `smooth_dyadic_uncentered` proves (4) after undoing the centering. In the extension band
  \(e^{|u|/2}\le TL\). The trivial count bounds \(|P_{\psi,T}|\) by \(O_\psi(TL)\).
* The generic full-band theorems retain `UniformSelbergDensity a`
  at one fixed \(a>0\), via the sharp comparison at every height in
  \([T,2T]\). No limiting slope or constants uniform in the slope are needed.
* [ActualSelbergOne](../Analysis/ActualSelbergOne.lean), added at
  `ddf9381e4ed93cc0d3f51ad75d46e148707e0743`, supplies
  `uniformSelbergDensity_one : UniformSelbergDensity 1`.
  [SmoothHorizontalTransferClosed](../Analysis/SmoothHorizontalTransferClosed.lean)
  applies that proved provider in `smooth_dyadic_transfer_closed` and
  `smooth_orbit_transfer_closed`. These specializations retain the height-test
  conditions and discharge the density premise. Their source includes
  executable axiom guards for the ordinary Lean foundations.
* This updates the historical scope of the requested starting commit:
  `1c23e47b92f7cf41245f3d6b4ee461c8573a8644` checked the smooth Euler side;
  `a42a96f986f02b6cee894762e52fd34517bf959a` added the contour averaging and
  integrated horizontal proof; `eaf267f55613c315742f7fb43d69469a437b325f`
  discharged the arithmetic interval hypothesis, including all prime powers.

For orbit frequencies \(u_k=2\pi k\cdot\alpha\), take any finite set of
modes in the smooth band and complex coefficients \(b_k\). The checked
`smooth_orbit_transfer` gives
\[
 \left|\sum_k b_k D_{\psi,T}(u_k)\right|
 \le \frac{K}{L}\sum_k |b_k|\,u_k^2.
\]
Translations only rotate coefficients, so this is uniform in the translate.
It also applies to frequency differences in finite covariance expansions
when **the differences** lie in the band. The zero mode agrees exactly.
A growing family transfers with vanishing error whenever the weighted sum
on the right before division is \(o(L)\). In particular, a bounded
\(\ell^1\) family in an \(o(\sqrt L)\) band suffices. For a circle with
\(\alpha\ne0\), the inclusive harmonic cutoff is
\(\lfloor (L+\log L)/(\pi|\alpha|)\rfloor\).

At the endpoint the normalized estimate is only \(O_\psi(L)\). It does
not give pointwise decay there, a new arithmetic main term, or an estimate
for the sum of absolute horizontal remainders. The unsmoothed cutoff stays
at \(2L\). The unsigned slope-two problem is not resolved by the signed estimate.
The positive-slope density premise is discharged separately by the proved
exponent-one provider. The separate Lamzouri
energy and sublogarithmic constants keep their original hypotheses and
normalization. No RH, pair correlation or simplicity conclusion follows.


### Frequency conventions and remaining Compact Orbit requirements

For the circle character \(e^{2\pi i k\alpha t}\), the angular frequency is
\(u_k=2\pi k\alpha\). For prime coordinates \(p^{it}\), it is instead
\[
 u_k=\sum_p k_p\log p=\log(n/m).
\]
No additional factor \(2\pi\) belongs in the second formula. The smooth
frequency restriction is equivalent to
\(e^{|u_k|}\le T^2(\log T)^2\). It bounds the ratio \(n/m\), not the
numerator and denominator separately.

For real signed \(\psi\), the height-normalized comparison above remains
valid. If additionally \(\psi\ge0\) and
\(m_\psi=\int_1^2\psi(s)\,ds>0\), weighted Riemann--von Mangoldt gives
\[
 N_\psi(T)=\sum_\rho m_\rho\psi(\gamma/T)
 \sim \frac{m_\psi}{2\pi}T\log T.
\]
Therefore the same comparison after division by \(N_\psi(T)\) is
\(O_\psi(u^2/(\log T)^2)\). The safe vanishing windows supplied by this
bound are \(o(\sqrt{\log T})\) for the height-normalized signed correction
and \(o(\log T)\) for the occurrence-normalized comparison. These compare
ordinate and Landau readings; a uniform arithmetic main term also needs
its own small-frequency and arithmetic-height conditions.

The user's dyadic normalizer \(D_T=N(2T)-N(T)\) also satisfies
\(D_T\sim T\log T/(2\pi)\). Thus division by \(D_T\) gives the same
\(O_\psi(u^2/(\log T)^2)\) comparison even for signed \(\psi\); it is a
probability normalization only when the weights are chosen accordingly.

For mixed prime characters, cancellation can make a nonzero \(u_k\)
arbitrarily small. When \(0<|u_k|\ll1/T\), the phases are nearly constant
through the sampled window. Thus a small horizontal transfer error does
not imply that either reading is close to its fixed-frequency FMZ main
term. Keep the existing punctured-small-frequency criteria.

Finally, [Ford--Zaharescu, Theorem 4](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=5)
requires the sharp star-discrepancy bound \(D^*(T)=O(1/\log T)\) for its
extension to every absolutely continuous periodic test. Equivalently,
the height-normalized discrepancy primitive must remain bounded.
The individual mode estimate does not provide this. For arc coefficients
of size \(O(1/k)\), absolute summation to \(H\) modes has horizontal cost
\(O(H^2/\log T)\), whereas the usual truncation costs
\(O(\log T/H)\). The enlarged smooth endpoint alone does not close this
gap. Constants depend on the height test's derivatives, so replacing the
smooth test by a sharp indicator requires a separate uniform argument.
