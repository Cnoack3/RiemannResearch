# A signed log-modulus test on the right of the critical line

The Lean modules [ReciprocalMellinLeftReflection](../Analysis/ReciprocalMellinLeftReflection.lean) and [ReciprocalMellinMovingTop](../Analysis/ReciprocalMellinMovingTop.lean) concern the actual oriented contour. At regular heights the functional equation removes a second Euler right-side Abel score. The residual is the physical reflection-factor vertical plus the moving horizontal with their own zero-frequency history. Its dyadic mean has the RH threshold \(-2C_{\rm Euler}-C_{\rm bottom}\). The upper inequality at this threshold is open.

The [finite signed Littlewood identity](../Analysis/ReciprocalSignedLittlewoodMoment.lean) integrates in the left abscissa from one half to two. At regular heights it gives exactly \(\pi L(T)/2\) with the same normalized upper and lower logarithms throughout, where \(L(T)\) is the total energy through height \(T\). A [finite layer integral](../Analysis/RightLogExcessSquare.lean) supplies the squared weight. The [reflected curvature bound](../Analysis/ReciprocalMellinRightMoment.lean) gives the corresponding cosine-weighted moment, with a nonnegative error bound at each regular reciprocal height.

The following is a separate analytic derivation. Its distributional identity, growth estimates and application to \(\log|\zeta|\) have not been formalized in these Lean modules.

## Why the downward left and moving top must be combined

Write \(a=3/2,\ u=1/T\) and \(q(t)=(\chi'/\chi)(-1+it)\). The reflection-factor vertical by itself, with downward orientation and its own Abel count, gives
\[
 G(T)=-\frac{T^2}{2\pi}\int_1^T
 \{(\cosh(au)-1)\cos(ut)\Re q(t)+\sinh(au)\sin(ut)\Im q(t)\}\,dt .
\]
Indeed the unmarked Abel transform of the primitive of \(\Re q\) is its cosine integral, by integration by parts. The [explicit Stirling estimate](../Analysis/ActualLandauLeftLine.lean) gives \(|q(t)+\log(t/(2\pi))|\le6/t\) for \(t\ge8\). The imaginary term is \(O(T)\) because \(|\sin(t/T)|\le t/T\). The compact segment from \(1\) to \(8\) contributes \(O(1)\). Since \(T^2(\cosh(a/T)-1)=a^2/2+O(T^{-2})\), substitution \(t=Tv\) in the real term gives
\[
 G(T)=\frac{9\sin(1)}{16\pi}\,T\log T+O(T).
\]
Consequently its normalized quartic average has leading coefficient \(27\sin(1)/(32\pi)\) on \(Y\log Y\), since \(\int_1^2 s w(s)\,ds=3/2\). In the finite-energy case the moving top with its own Abel count must cancel that leading growth. Even exact cancellation at this scale would leave an arbitrary finite horizontal-energy contribution.

One more cancellation occurs within the upper side. Let \(\ell_\sigma(t)=\log|\zeta(\sigma+it)|\) and \(V(t)=\int_{-1}^2\ell_\sigma(t)\,d\sigma\). The spatial integration by parts of the \(\sinh\) term in the centered horizontal kernel produces \(+T\sin(1)V(T)/(2\pi)\) with the downward orientation. The history of its zero-frequency reading contributes exactly \(-T\sin(1)V(T)/(2\pi)\). For this history one may integrate \(V'\) across zero ordinates. Near a zero, isolate \(m\log|s-\rho|\); its spatial integral has an almost-everywhere time derivative bounded in magnitude by \(m\pi\). The smooth nonvanishing factor and the finitely many such local terms give local absolute continuity of \(V\). This argument across zero ordinates and the \(T\log T\) asymptotic above are analytic calculations, outside the Lean checks in this change.

## The right half-plane moment

Put \(x=\sigma-\tfrac12\), \(\ell(x,t)=\log|\zeta(\tfrac12+x+it)|\), and set
\[
 F(t)=\int_0^\infty \ell(x,t)\,dx,\qquad
 M(t)=\int_0^\infty x^2\ell(x,t)\,dx .
\]
The logarithm is real. An isolated zero on a horizontal segment gives an integrable logarithmic singularity. For \(t>0\) there is no zeta pole. Local analytic factorization and \(\Delta\log|z|=2\pi\delta_0\) give
\[
 M''+2F=2\pi\sum_{\beta>1/2,\,\gamma>0}
     m_\rho(\beta-\tfrac12)^2\delta_\gamma
\tag{1}
\]
as distributions in \(t\). To see the boundary at \(x=0\), pair \(\Delta\ell\) with \(x_+^2\varphi(t)\), where \(\varphi\) is a smooth compactly supported function on \(t>0\). Both the weight and its first derivative vanish at zero, and its second distributional derivative is \(2{\bf 1}_{x>0}\). Smoothing this weight is legitimate by local integrability of \(\ell\), boundedness of the smoothed second derivatives, and uniform convergence of the weights on compact sets. Cut it off at large \(x\) before smoothing. The cutoff terms vanish by absolute convergence of the Euler series for \(\log\zeta\), with exponential decay as \(x\to\infty\). Thus a critical-line zero contributes zero, with no evaluation of \(\zeta'/\zeta\) at that zero.

## The finite identity and the fixed endpoint

At a regular height \(T>1\) and a real frequency \(u\), integrate (1) against \(\cos(ut)\) from \(1\) to \(T\). The first derivative of \(M\) has locally bounded variation by (1). The boundary values at \(1,T\) are ordinary derivatives because both heights are regular. The base height contains no positive zero. This gives
\[
\begin{aligned}
 2\pi\sum_{\substack{\beta>1/2\\1<\gamma\le T}}
    m_\rho(\beta-\tfrac12)^2\cos(u\gamma)
 &=\cos(uT)M'(T)-\cos(u)M'(1)\\
 &\quad+u\sin(uT)M(T)-u\sin(u)M(1)\\
 &\quad-u^2\int_1^T\cos(ut)M(t)\,dt
       +2\int_1^T\cos(ut)F(t)\,dt .
\end{aligned}
\tag{2}
\]
In particular \(M'(1)=-\int_0^\infty x^2\,\Im(\zeta'/\zeta)(\tfrac12+x+i)\,dx\). Dropping this base term would change the threshold.

## Smoothing the moving terms

Use \(T=Ys\), \(u=1/T\) and \(w(s)=30(s-1)^2(2-s)^2\). Define the signed arithmetic observable
\[
 P(Y)=\int_1^2 w(s)\int_1^{Ys}\cos(t/(Ys))F(t)\,dt\,ds .
\]
The estimate \(\int_Y^{2Y}|M(t)|\,dt\ll Y\log(2Y)\) suffices. On \(\tfrac12\le\sigma\le2\), cover the strip segment by \(O(Y)\) disks of radius \(7/4\) centered at \(2+in\) with integer \(n\). For large \(Y\) they are pole-free and lie in \(\Re z\ge1/4\). Polynomial strip growth bounds the integral of \(\log^+|\zeta|\) on each disk by \(O(\log Y)\). Subharmonicity bounds the disk average of \(\log|\zeta|\) from below by \(\log|\zeta(2+in)|\ge-\log\zeta(2)\), so the same estimate holds for the negative part. The repository contains the needed [strip growth and center bound](WeilExplicitFormula/RvM/ZetaGrowth.lean). Beyond \(\sigma=2\) the absolutely convergent logarithmic Euler series gives an integrable bound for the \(x^2\)-weighted tail, uniformly in \(t\).

Since \(w(1)=w(2)=0\),
\(\int_1^2 w(s)M'(Ys)\,ds=-Y^{-1}\int_1^2 w'(s)M(Ys)\,ds\).
Thus this term is \(O(\log(2Y)/Y)\). The moving term \(M(T)/T\) has the same bound after averaging. A dyadic summation gives \(\int_1^T|M(t)|\,dt\ll T\log(2T)\), which handles the \(T^{-2}\) term. The finite set of exceptional heights in a fixed window has measure zero. Equation (2) now gives
\[
 P(Y)-\tfrac12 M'(1)=
 \pi\int_1^2 w(s)
   \sum_{\substack{\beta>1/2\\1<\gamma\le Ys}}
    m_\rho(\beta-\tfrac12)^2\cos(\gamma/(Ys))\,ds
 +O\!\left(\frac{\log(2Y)}{Y}\right).
\tag{3}
\]

## What would close the argument

For bounded total horizontal energy \(L\), reflection at the critical line gives right-side energy \(L/2\). Dominated convergence in (3) then gives \(P(Y)\to M'(1)/2+\pi L/2\). For unbounded energy, \(\cos(\gamma/(Ys))\ge\cos(1)>0\) over the entire sum, so \(P(Y)\to+\infty\). Consequently the outstanding problem in this formulation is
\[
                  \liminf_{Y\to\infty}P(Y)\le M'(1)/2 .
\]
The usual \(O(Y\log Y)\) log-area estimate removes the moving derivative terms. It provides no bound at this fixed signed threshold. For a fixed right-of-line zero the excess retained by (3) is at least \(\pi m_\rho(\beta-\tfrac12)^2\) in the limit. Termwise averaging the prime expansion on \(\sigma>1\) leaves the interval \(\tfrac12<\sigma\le1\) unevaluated.

For an independent occurrence of the same squared displacement, see [Shōta Inoue, Lemma 1](https://arxiv.org/abs/1909.03643). At order two the imaginary part of his zero term is \(\pi\sum_{\beta>\sigma,\,0<\gamma<t}m_\rho(\beta-\sigma)^2\). That formula includes its horizontal logarithmic integral.
