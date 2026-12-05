# The zeta zero sums for the signed contour

For the actual zeros, the horizontal term is a **strict count minus a Poisson-smoothed count**, up to a difference of gamma factors of size $O(q/(T\log^2 T))$. The Poisson sum tends to $q$. In the probe energy the pole at $s=1$ gives the leading squared sinc. These calculations isolate the sharp microscopic pair count. Its convergence to the sine prediction, and hence the proposed convergence $A_T(q)+E_T(q)\to0$, remain open.

The [subsequent signed contour calculation](SIGNED_PRIME_FILTER_BAND.md) separates the central mass from the horizontal Fourier power on all fixed bands, including the shell beyond one. The sharp upper estimate for the horizontal square remains open.

The formulas below apply to the [signed prime contour](SIGNED_PRIME_CONTOUR_GAP_TRACE.md). The [main Lean module](Analysis/SignedContourZeroSum.lean) contains the simultaneous substitution, the uniform error estimate, the fixed-width equivalence, and the axiom checks. No RH, simplicity, PCC, or GUE assumption is used in these results. The final section states a separate conditional criterion.

## Counting the same zeros at two resolutions

Let $L=\log T$, $D=TL/(2\pi)$, $T>1$, $q\ge0$. The anchors $a_i=\gamma_i$ run through the positive ordinates up to $T$, with one index for every analytic copy of every complex zero. Set $b_i=\min(T,a_i+2\pi q/L)$. Write $\rho=\beta+i\gamma$ and $m_\rho$ for a distinct nontrivial zero and its analytic multiplicity. In the inner sums use the full zero set, of both signs and all heights. Define the two masses
$$
p_\rho(a,b)=\mathbf1_{a<\gamma\le b},\qquad
k_\rho(a,b)=\frac1\pi\left[\arctan\frac{b-\gamma}{2-\beta}
                              -\arctan\frac{a-\gamma}{2-\beta}\right].
$$
Write $P_T(q)=D^{-1}\sum_i\sum_\rho m_\rho p_\rho(a_i,b_i)$ and $K_T(q)=D^{-1}\sum_i\sum_\rho m_\rho k_\rho(a_i,b_i)$. The first counts strictly positive gaps. Equal-ordinate pairs, including reflected roots, give zero. The second integrates the Poisson kernel of width $2-\beta$ by the real logarithmic derivative formula
$$
\operatorname{Re}\frac{\xi'}{\xi}(2+it)
=\sum_\rho m_\rho\frac{2-\beta}{(2-\beta)^2+(t-\gamma)^2}.
$$
In particular $\beta$ is retained for each root. Nonnegative terms and the continuous density justify integration on each interval. Put
$$
S_T(q)=\frac1D\sum_i\sum_\rho m_\rho
             [p_\rho(a_i,b_i)-k_\rho(a_i,b_i)]=P_T(q)-K_T(q).
$$
The inner series converges absolutely. The two endpoint evaluations of each arctangent are paired **before** the infinite sum. This avoids assigning separate values to divergent series.

Let $G_T$ denote the sampled integral of the exact critical-line gamma density $\mu$, and $R_T$ the sampled integral of $\pi^{-1}\operatorname{Re}L_{\rm arch}(2+it)$, both divided by $D$ and with the same endpoints. Here $L_{\rm arch}(s)=(\Gamma_{\mathbb R}'/\Gamma_{\mathbb R})(s)+1/s+1/(s-1)$. With $A_T$ the sampled argument increment, $H_T$ the sampled horizontal increment and $V_T$ the signed right edge, the exact identities are
$$
 A_T=P_T-G_T,\qquad H_T=S_T+(R_T-G_T),\qquad 2V_T=K_T-R_T.
$$
The horizontal increment uses right limits at both ends. In particular the jump at a clipped upper endpoint is included. The [pair formula](Analysis/ZeroPairTrace.lean) can also be written over distinct roots with the product of their analytic multiplicities. The [horizontal formula](Analysis/SumHorizontal.lean) holds at arbitrary ordered heights $1\le a\le b$ before sampling. The [right-line formula](Analysis/ZeroSumVertical.lean) establishes summability of the angular masses.

The [gamma comparison](Analysis/ZeroSumArch.lean) gives $|R_T-G_T|\le Cq/(TL^2)$ uniformly in $T>1$ and $q\ge0$. Vertical Stirling bounds the difference of the densities by $C'/t^2$, and the sum of inverse squared positive ordinates with multiplicity is bounded. In particular $H_T=S_T+O(q/(TL^2))$. For fixed $q>0$ we obtain
$$
 K_T\to q,\qquad L(q-K_T)\to 2(1+\log(2\pi))q,\qquad
 L^2(K_T-G_T)\to 2q\sum_{n\ge2}\frac{\Lambda(n)^2}{n^{5/2}}.
$$
The last coefficient is positive. The broad average at width $2-\beta$ in physical height therefore has an explicit asymptotic, while the sharp crossings on the $2\pi/L$ scale still depend on local spacings.

## The probe from the Guinand–Weil formula

Choose a smooth compactly supported window $\chi_N(v)$ on the logarithmic scale with $N=\lfloor T\rfloor$. It is zero for $v\le0$ and $v\ge\log(N+1)$, and is exactly one at $v=\log n$ for $2\le n\le N$. The lower transition ends at $\log(1+1/(N+1))$ and the upper starts at $\log N$. This interpolates the sharp arithmetic cutoff without changing a single weighted prime power. Define
$$
 W_{T,u}(s)=\frac1L\int_{\mathbb R}\chi_N(v)\exp((s-1)v+2\pi iuv/L)\,dv.
$$
Write $\Gamma_{T,u}$ for the explicit gamma integral of this test and $Z_{T,u}=\sum_\rho m_\rho W_{T,u}(\rho)$. The [exact formula](Analysis/ZeroSumProbe.lean) gives
$$
 F_T(u)=\frac1L\sum_{n\le T}\frac{\Lambda(n)}n e^{2\pi iu\log n/L}
       = W_{T,u}(1)+W_{T,u}(0)+\Gamma_{T,u}-Z_{T,u},
 \qquad E_T(q)=\int_0^q|F_T(u)|^2\,du.
$$
All complex roots enter $Z_{T,u}$ with their actual real parts. The series is absolutely convergent for each $T,u$. Its signed sum and the two pole and gamma terms are combined before the modulus is squared. The formula thus retains every mixed term in the energy.

For $T\ge2$ the [principal pole](Analysis/ZeroSumProbePole.lean) differs from $\int_0^1 e^{2\pi iux}\,dx$ by at most $4/(TL)$ uniformly in $u$. The continuum amplitude is $e^{\pi iu}\operatorname{sinc}(\pi u)$ with $\operatorname{sinc}(x)=\sin x/x$ continuously extended at zero. Write $m$ for `mertensCenter`. The [dual pole](Analysis/ZeroSumProbeDualPole.lean) is $1/L+O((1+|u|)/L^2)$. The [combined gamma and zero terms](Analysis/ZeroSumProbeGamma.lean) satisfy
$$
 \Gamma_{T,u}-Z_{T,u}=\frac{m-1}{L}+O((1+|u|)/L^2).
$$
This estimate controls the **difference**. It is derived from the full Weil identity and the centered Mertens estimate. An approximation for the transform of an individual zero with a uniform error cannot be summed over infinitely many roots without an additional summable bound.

## Substitution in the signed trace

Set $B(q)=\int_0^q\operatorname{sinc}^2(\pi u)\,du$ and $c(q)=m\operatorname{Si}(2\pi q)/\pi$. The exact trace and its uniform expansion are
$$
 A_T+E_T=S_T+\int_0^q|W_{T,u}(1)+W_{T,u}(0)+\Gamma_{T,u}-Z_{T,u}|^2du
              +(K_T-G_T),
$$
$$
 A_T+E_T=S_T+B(q)+c(q)/L+O(q/L^2).
$$
For every fixed $q\ge0$, $A_T+E_T\to0$ iff $S_T\to-B(q)$. Since $K_T\to q$ for positive widths, this is precisely $P_T\to q-B(q)=\operatorname{sineGapMass}(q)$. The pole and gamma computation evaluates the probe. The remaining comparison is a two-point statistic at actual ordinates. Absolute convergence at fixed height does not justify passing to a microscopic limit inside a growing double sum.

## A one-sided estimate for the squared Fourier sum

Let $Z_T(\alpha)=\sum_i e^{i\alpha\gamma_i L}$ and $Y_T(r)=D^{-1}\int_{\mathbb R}r^2\operatorname{sinc}^2(\pi r\alpha)|Z_T(\alpha)|^2d\alpha$. This is the full window second moment, including ties. The [finite Fourier formula](Analysis/ZeroSumFourier.lean) recovers $P_T(q)$ as $[Y_T(q+h)-Y_T(q)-Y_T(h)]/(2h)$ for all sufficiently small $h>0$ at **fixed** $T$. The third term removes all equal-ordinate contributions. There is no assertion of a common minimum gap as $T$ grows.

Write $Y_*(r)=r+2\int_0^r\operatorname{sineGapMass}(v)\,dv$. The [remaining upper estimate](Analysis/ZeroSumFilterBand.lean) asks, for every fixed rational $r>0$ and every fixed real $b\ge1$, for
$$
 \limsup_{T\to\infty}\frac1D\int_{-b}^b
  4 r^2\operatorname{sinc}^2(\pi r\alpha)(1+\sin^2(\pi r\alpha))
       |Z_T(\alpha)|^2\,d\alpha
 \le 8Y_*(r)-Y_*(2r).
$$
**This inequality is open.** Lean verifies that it is equivalent to convergence of the window second moments to their sine values and implies the requested rational-width cancellations. The multiplier is nonnegative. Its full-line integral gives $8Y_T(r)-Y_T(2r)$. The estimate at width one bounds $Y_T(1)$, controlling the tails by $O(1/b)$. [Dyadic iteration](Analysis/ZeroSumFilter.lean) gives both sides of the moment limit using $Y_T(2r)\le4Y_T(r)$ and the small-width lower bound from self-pairs. The criterion requires arbitrarily large fixed bands. Control restricted to $|\alpha|<1$ alone does not meet its quantifiers.

The [reflected xi identity](RH/WeilExplicitFormula/XiPrime/ExplicitFormula/ZeroFree.lean) and [Guinand–Weil identity](RH/WeilExplicitFormula/WeilEF/Main.lean) are the repository sources for the two zero sums. For the strict pair-count convention and its conjectural limit see [Goldston, Lee, Schettler and Suriajaya, equations (1.3)–(1.5)](https://arxiv.org/abs/2503.15449).
