# Lower bounds for sharp positive gaps between occupied zeta heights

Let \(L_T=\log T/(2\pi)\), \(S=T L_T\), and unfold the occupied ordinates \(0<\gamma\le T\) to a set \(H_T\subset(0,S]\) of size \(h_T\). Here each height appears once, even if it carries multiple zeros. The repository's unweighted sharp pair statistic is
\[
 M_T(q)=\frac1S\#\{(a,b)\in H_T^2:0<b-a\le q\}.
\]
The denominator is the complete scale \(S\), asymptotic to the count of zero occurrences. The positive-gap sine law would give \(\lim_T M_T(q)=\int_0^q(1-\operatorname{sinc}^2(\pi u))\,du\) for every positive rational \(q\), where \(\operatorname{sinc}(x)=\sin(x)/x\). The two lower estimates below use only an occupied-height fraction and, for the second one, an occurrence-count variance bound. [Finite pair statistic](Analysis/MicroscopicPositiveGapProjection.lean#L15) · [Distinct law and PCC transfer](Analysis/MicroscopicDistinctGapMomentTransfer.lean#L35)

Take \(0\le\kappa\le1\) with \(\liminf_{T\to\infty} h_T/S\ge\kappa\). Every simple critical-line zero contributes a distinct height. The independent Lamzouri or Ye preprint estimate for the cumulative fraction of simple critical-line zeros therefore permits \(\kappa=\tfrac32-\cot(1/\sqrt2)/\sqrt2=0.6725007\ldots\). A positive proportion of distinct *complex zeros* alone does not give the same proportion of occupied heights. [Lamzouri, Theorem 1.1 and definitions](https://arxiv.org/html/2609.02882v2#S1) · [Ye, Theorem 1](https://arxiv.org/pdf/2611.31915#page=1)

## Every fixed width

For each real \(q>0\),
\[
 \liminf_{T\to\infty} M_T(q)\ \ge\ \sum_{j\ge1}(\kappa-j/q)_+ .
\]
List the occupied heights \(a_1<\cdots<a_h\). When \(h>j\), the \(j\)-neighbor gaps have total length \(\sum_{i=1}^{h-j}(a_{i+j}-a_i)\le jS\), since each elementary interval occurs at most \(j\) times. Thus at least \((h-j-jS/q)_+\) of these gaps are at most \(q\). The lower bound also holds when \(h\le j\), and the pairs from different ranks are disjoint. Sum over any fixed finite set of ranks, divide by \(S\), take the height lower limit and include all the positive terms. In particular the lower limit exceeds \(0.345\) at \(q=3\) with the independent preprint proportion. This estimate uses no count variance or pair-correlation hypothesis.

## A larger coefficient as the fixed width increases

Define \(c=-\inf_{x\in\mathbb R}\operatorname{sinc}(x)=0.2172336\ldots\). For \(\kappa\ge c/(2(1+c))\),
\[
 \liminf_{q\to\infty}\ \liminf_{T\to\infty}\frac{M_T(q)}q
 \ \ge\ \kappa^2-c\,\kappa(1-\kappa).
\]
For the independent preprint proportion the right side exceeds **0.4044**. The height limit is taken first at each fixed width. The full sine law would give coefficient one in this order of limits.

To prove this, let \(X_b(t)\) count all unfolded occurrences and \(D_b(t)\) the distinct unfolded heights in \((t,t+b]\), clipped to \((0,S]\). Average over \(0\le t\le S\) with \(dt/S\); write this average as \(\mathbb E_T\). Riemann–von Mangoldt gives \(\mathbb E_T X_b\to b\). Selberg's unshifted \(L^2\) approximation and the prime diagonal give \(\limsup_T\mathbb E_T(X_b-b)^2\ll\log(2+b)\), uniformly in the choice of fixed \(b\ge1\). The cited repository calculation compares the square root of the variance with \(\big[\pi^{-2}\int_0^{2\pi b}(1-\cos u)\,du/u\big]^{1/2}\) up to an absolute additive constant. [Selberg estimate in Goldston, Theorem 8 (10.5)](https://arxiv.org/pdf/math/0412313#page=21) · [Prime diagonal, clipping and variance](CONTINUOUS_DPP_SPECTRAL_RIGIDITY.md#L65)

For each fixed \(b\) and all sufficiently large \(T\), the first positive ordinate unfolds beyond \(b\). Each distinct height contributes exactly \(b\) to \(\int_0^S D_b(t)\,dt\), including heights in the final clipped window. Set \(z(t)=\min(D_b(t)/b,1)\) on \([0,S)\), and extend \(z\) periodically for Fourier analysis. Its mean \(\mu_T\) satisfies
\[
 \mu_T\ge \frac{h_T}{S}-\frac{\mathbb E_T (X_b-b)_+}{b},
 \qquad
 \liminf_T\mu_T\ge\kappa-O\!\left(\frac{\sqrt{\log(2+b)}}b\right).
\]
These follow from \(D_b\le X_b\) and Cauchy–Schwarz.

For \(q\ge2b\), unwrap the periodic translate whenever \(t+r\le S\). As \(0\le z\le1\), the part crossing the seam on \(0\le r\le q\) costs at most \(q^2/S\) in the integrated expectation for \(q<S\). Removing \(r\) outside \([b,q-b]\) costs at most \(2b\). On the remaining region the product \(z(t)z(t+r)\) is bounded by \(D_b(t)D_b(t+r)/b^2\). Every pair contributing to this product has positive gap at most \(q\). For a given pair \(a,a'\), the admissible \(t\) with \(a\in(t,t+b]\) have length at most \(b\). For each such \(t\), the admissible \(r\) with \(a'\in(t+r,t+r+b]\) have length at most \(b\). The resulting total weight is at most \(b^2\). Hence
\[
 M_T(q)\ \ge\ \int_0^q \mathbb E_T[z(t)z(t+r)]\,dr-2b-q^2/S.
\]

Use Fourier coefficients \(\widehat z_n=S^{-1}\int_0^S z(t)e^{-2\pi int/S}\,dt\). Parseval and the reality of \(z\) give the exact identity
\[
 \frac1q\int_0^q\mathbb E_T[z(t)z(t+r)]\,dr
 =\mu_T^2+\sum_{n\ne0}|\widehat z_n|^2\operatorname{sinc}(2\pi nq/S).
\]
The series converges absolutely since \(z\in L^2\). The mass of its nonconstant modes is \(\mathbb E_T z^2-\mu_T^2\le\mu_T(1-\mu_T)\). The last display is at least \((1+c)\mu_T^2-c\mu_T\). Set \(b=\sqrt q\) for \(q\ge4\). First send \(T\to\infty\); then \(q\to\infty\) removes both the truncation in the mean and the error \(2b/q\). All accumulation values of the means in these successive limits are at least \(\kappa\). The quadratic is increasing on \([c/(2(1+c)),1]\), which proves the displayed coefficient.

### Verification of the rounded lower bound

On \([\pi,2\pi]\), \(x\cos x-\sin x\) increases to a unique zero \(x_0\) in \((\pi,3\pi/2)\), and the minimum there is \(-1/\sqrt{1+x_0^2}\). For \(x\ge2\pi\), \(|\operatorname{sinc}x|\le1/(2\pi)\), smaller than the magnitude \(2/(3\pi)\) attained at \(3\pi/2\). The minimum on the real line is therefore obtained at \(x_0\). To certify \(c<0.21724\), it suffices to show \(x_0>4.4933\). The even truncation below is an upper bound for \(x\cos x-\sin x\); its alternating terms are decreasing beyond the truncation. Using \(\kappa>0.6725\) from the cited proportion gives the rigorous decimal comparison.

~~~python
from fractions import Fraction as Q
from math import factorial

x = Q("4.4933")
upper = sum((-1)**k * 2*k*x**(2*k+1)/factorial(2*k+1)
            for k in range(1, 13))
assert upper < 0
c_upper = Q("0.21724")
assert (1 + x*x)*c_upper**2 > 1
k_lower = Q("0.6725")
assert k_lower**2 - c_upper*k_lower*(1-k_lower) > Q("0.4044")
~~~

The count inequalities and cutoff checks above are a written analytic deduction. The unconditional full pair law for the distinct positive ordinates is still open.
