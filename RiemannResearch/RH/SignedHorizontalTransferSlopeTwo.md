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

On \([x/2,2x]\), the factors \((x/n)^c\) are bounded. For every interval in this band of length at most \(h\), where \(x^{1/3}\le h\le 2x\), the sum of \(\Lambda(n)\) is \(O(h)\). In fact the Montgomery–Vaughan Brun–Titchmarsh bound gives \(O(h/\log h)\) primes after extending to an interval of length \(h\), and \(\log x/\log h\le3\). For \(n=p^j\) with \(j\ge2\), the possible integer bases form an interval containing \(O(1+h/\sqrt x)\) integers by the mean value theorem, uniformly for \(2\le j\le \log(2x)/\log2\). Hence all higher powers contribute \(O((1+h/\sqrt x)\log^2(2x))=O(h)\). [Montgomery–Vaughan, Theorem 2, equation (1.12)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Write \(h_0=x/T\). The lower cutoff \(x\ge T^{3/2}\) ensures \(h_0\ge x^{1/3}\). For \(|n-x|\le h_0\), the cost in (2) is \(O(Th_0)=O(x)\). Each annulus \(h<|n-x|\le 2h\), \(h=2^j h_0\), lies in two intervals of length at most \(h\); on this band \(1/|\log(x/n)|\ll x/h\). Each annulus contributes \(O(x)\). There are \(O(\log(2T))\) annuli, so (2) is \(O(xL)\). This proves (1).

Consequently \(|Z_T(u)|/T\ll \sqrt x\,L/T\ll L\) throughout \((3/2)L\le u\le 2L\). Together with \(|P_T(u)|/T\ll L\) and \(u\ge(3/2)L\) this yields the claimed \(O(u^2/L)\) bound right up to \(u=2\log T\). The same proof permits \(x\le A T^2\) for each fixed \(A\ge1\), with a constant depending on \(A\). The Lean proof [signed_transfer_two_log](../Analysis/SharpHorizontalTransfer.lean) includes both endpoints of the stated range. The two analytic hypotheses are a single positive uniform Selberg slope and the following ordinary interval estimate, including higher powers.
\[
 \sum_{n\in S}\Lambda(n)\le Ch,\qquad
 1\le x,\quad h>0,\quad x\le h^3,\quad S\subseteq[x-h,x+h]\cap\mathbb N.
\]
For \(h<x/2\), the short-interval argument above applies to both halves of the interval. For \(h\ge x/2\) the Chebyshev bound through \(x+h\le3h\) suffices. This derivation from Brun–Titchmarsh and classical counting is on paper. Lean proves the rest of the sharp-band transfer from the displayed hypothesis and the density input.

### Where the last logarithm is saved

Write \(Q=e^{u/2}\) for \(u>0\). When \(Q L\le T\), the old moving-edge remainder \(O(Q L^2)\) already costs \(O(TL)\). Thus [signed_landau_interior](../Analysis/SharpHorizontalTransfer.lean) needs neither analytic input on \(1\le |u|\le 2L-2\log L\). For the remaining interval \(QL>T\) forces \(2u\ge3L\) eventually. [MangoldtLogWindows](../Analysis/MangoldtLogWindows.lean) gives
\[
 \sum_{|\log n-u|\le r}\frac{\Lambda(n)}n\ll r,\qquad r\ge1/T.
\]
For \(r\le1\) the physical radius \(3rx\) is admissible and \(n\ge x/3\). For \(r\ge1\) split the logarithmic range into unit intervals. [LogPrimeEdgeLayers](../Analysis/LogPrimeEdgeLayers.lean) sums the exact resonance core and at most \(\lceil4L\rceil\) doublings. Beyond the last radius the kernel saves \(1/L\) against the unconditional quadratic Dirichlet mass. [SharpMovingLandau](../Analysis/SharpMovingLandau.lean) keeps the factor \(1/u\) on the horizontal edges and uses \(LQ\le Tu\). The comparison with the actual cutoff retains each occurrence in the last height interval.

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

Finally \(|P_{\psi,T}|/T\ll_\psi L\) by total counting, and \(|Z_{\psi,T}|/T\ll_\psi \sqrt{x}/T\le C_\psi L\) by (4). This proves (3), since in the additional band \(|u|^2/L\asymp L\). The proofs of (3) and (4) are analytic deductions from the same published density, local zero-count and short-prime-interval estimates as the sharp-height result.


### Formal scope of the smooth argument

[SmoothEulerTransfer](../Analysis/SmoothEulerTransfer.lean) proves the right-edge estimate for any complex kernel \(W(v)\) with \(|W(v)|\le AT/(1+T|v|)^2\). For a log-window constant \(C\), the absolute sum through radius \(2^j/T\) is at most \(AC(5-4/2^j)\) before multiplication by the contour prefactor. Thus the entire signed prime side is \(O_A(e^{u/2})\) with the implied constant also depending on the short-interval bound. In particular it is \(O_A(TL)\) up to \(2L+2\log L\). The passage from a smooth weight to this kernel, the averaging of rectangles and the integrated top-side argument in (5) remain paper steps. The unsigned one-log density bound at slope two is separate and remains open.
