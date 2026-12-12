# Reflected passage, exponential tilt and the Ingham window

## What the ordinary limit can miss

Take the first N = N(T) positive-height zero occurrences, with analytic multiplicity. On the cubic prime mesh, let Yₙ be the reflected origin in the usual soft-edge coordinates and let Hₙ be the deterministic critical cap. The existing reflected passage theorem defines

$$
d_n(ρ)=\frac{\log\max\{1,\operatorname{originAt}_n(ρ)\}}{\log p_{\rm next}(n)}.
$$

Here the raw origin in the maximum has already been divided by its critical-line bound. One has 0 ≤ dₙ(ρ) ≤ |Re ρ − 1/2| and dₙ(ρ) → |Re ρ − 1/2| at each fixed positive-height occurrence. The equality dₙ = 0 is equivalent to Yₙ ≤ Hₙ for every positive row count. These are properties of the reflected array. The unmarked score only uses the ordinate.

An ordinary CDF can change by at most 2/N after editing two copies. That scale vanishes even under a uniform CDF law. To retain a fixed copy, form the finite tilted law

$$
Z(τ)=\sum_c e^{τ d_c},\qquad
F_τ(s)=\frac{\sum_c e^{τ d_c}\mathbf1_{Y_c\le s}}{Z(τ)},\qquad
M(τ)=\frac{\sum_c d_c e^{τ d_c}}{Z(τ)}.
$$

For every s ≤ Hₙ the numerator in F is exactly the unweighted marked count through s. A single copy with reading d gives Fτ(s) ≤ N exp(−τd). If τ = u(T) log N, u(T) → ∞, and n(T) → ∞, an off-line zero forces Fτ(s) ≤ 1/N eventually, simultaneously for s ≤ Hₙ. Under RH the value at Hₙ is exactly one. Consequently cofinal mass above one half at the moving cap is equivalent to RH.

The same estimate forces escape at every fixed finite s since Hₙ → ∞. Under the ordinary one-point Airy limit and positivity at one s, convergence of the tilted CDF to that same value is equivalent to RH. The tilted limit is an additional arithmetic requirement. The ordinary Tracy–Widom theorem alone permits exceptional copies.

## Two bounded means

Write D = sup |Re ρ − 1/2| over all positive-height zeros, adjoining zero to the set. For p_c = exp(τd_c)/Z the finite entropy identity gives

$$
τM(τ)=\log(Z/N)+\sum_c p_c\log(N p_c).
$$

The formal identity uses the sum of the nonnegative supporting-line remainders of exp. In particular every fixed copy gives d_c − log N/τ ≤ M(τ) ≤ D when τ > 0. At τ = u(T) log N this proves M → D, even if D is never attained.

For a positive cutoff b the first moment satisfies

$$
M(v)\le b+\frac1{Tb^7}\sum_c |\Re ρ_c-1/2|^8 e^{v|\Re ρ_c-1/2|},
\qquad N\ge T,\quad v\ge0.
$$

The existing critical Ingham moment estimate drives the second term to zero for every fixed b and every 0 ≤ v ≤ (4/3) log T + r √log T, with r fixed. Letting b decrease to zero proves M(v) → 0. The same holds for the tilted moments of any real order p ≥ 1 because d_c ∈ [0,1/2]. This is an unconditional consequence of the repository's density estimate. The high-tilt minus low-tilt mean converges to D. Making this difference vanish is equivalent to RH.

## Beyond the central slope

The nonlinear Ingham exponent is 1 − 2t/(3/2 − t) at abscissa 1/2+t. Outside any fixed strip of half-width a > 0 the exponential decay rate per unit t is at least Q = 2/(3/2 − a). For 0 ≤ B < Q and 0 ≤ v ≤ B log T, layer cake yields

$$
M(v)\le a + O\left(\frac{Q}{Q-B}(\log T)^3 T^{-(Q-B)a}\right)
$$

uniformly over all positive row counts. Hence the uniform limsup is at most min(1/2, max(0, 3/2 − 2/B)) for B > 0. The bounds are 1/6 at B = 3/2 and 1/4 at B = 8/5. In particular M(v) tends to zero as long as v is eventually nonnegative and limsup v/log T ≤ 4/3, allowing arbitrary rates of approach. These are upper bounds on the tilted mean. They do not bound every zero by those widths.

## A variance test

Let L = log N, and V(τ) be the variance under the same finite tilted law. Differentiating yields M′ = V, with no asymptotic assumptions. For any ε > 0, one copy, and C > v/L, a rational slope v/L < q < C can be chosen with

$$
C d_c-1-C M(v)-ε < C(C-v/L)L V(qL).
$$

As v ranges over the Ingham window, for fixed C > 2 every nonnegative k < CD − 1 is eventually exceeded by C² L V(qL) at some rational q. The witness q may depend on T. Checking each fixed q separately cannot exclude this moving witness.

For a unit increase of physical tilt, the weighted squared loss at the old mean bounds the new variance, so V(t) ≤ exp(1/2)V(s) whenever 0 ≤ s ≤ t ≤ s+1. In particular a rational witness can be moved to an integer physical tilt at constant cost. Since C can be taken arbitrarily large, the following test is equivalent to RH.

* For each integer C > 2, at arbitrarily high T, simultaneously for all integers ⌊v(T)⌋ ≤ j < C log N(T), prove C² log N(T) V(j) ≤ 1.

The test involves O_C(log N) values at each sampled height. Certifying finitely many heights does not address the cofinal quantifier.

## Continuation

The main missing input is arithmetic control of high-tilt variability. First try to control the partition log-convexity ratio Z(j+1)Z(j−1)/Z(j)² on the integer grid. Its exact expansion is the tilted pair average of cosh(d_c−d_e) with the original partition squared as denominator. Since cosh(x) − 1 ≥ x²/2, subtracting one dominates V(j). This comparison retains the denominator, which is essential when rare readings receive large weights. A general upper bound obtained by replacing both copies with their absolute horizontal displacements is likely to lose precisely that cancellation.

## References and scope

* [Chourasiya and Simonič, Theorem 1](https://arxiv.org/abs/2507.15184) for the nonlinear Ingham exponent and logarithmic power. The Lean proof uses the repository's actual count estimate.
* [Tracy and Widom, Level-spacing distributions and the Airy kernel](https://arxiv.org/abs/hep-th/9211141) for the reference law.
* [Dauvergne, Ortmann and Virág, The directed landscape](https://arxiv.org/abs/1812.00309) for the Brownian passage and scaling context. The reflected arithmetic estimates require no Brownian or Airy convergence.

## Integer-grid conclusion

Define the normalized gap $G(t)=Z(t+1)Z(t-1)/Z(t)^2-1$. The identity in [ReflectedPassageHankel](Analysis/ReflectedPassageHankel.lean) gives
$$
 V(t)\le G(t)\le8(\cosh(1/2)-1)V(t).
$$
To check it, write the gap as the weighted pair average of $\cosh(d_i-d_j)-1$. Its quadratic term averages to $V(t)$, and the positive Taylor coefficients bound the quotient by its value at $|d_i-d_j|=1/2$. Thus the same cofinal grid test with $G$ in place of $V$ is equivalent to RH. For sufficiency use the lower comparison. Necessity follows from exact vanishing on the critical line.

At both ends the variance already goes to zero. Indeed $0\le V\le M(D-M)$ by averaging $d^2\le Dd$. The Ingham window has $M\to0$, and the regime $t/\log N\to\infty$ has $M\to D$. Thus even both endpoint estimates taken together leave a possible interior peak.

[The combined density profile](TiltDensityProfile.md) gives improved upper bounds at logarithmic tilts. [The complex partition](FisherZeros.md) gives another way of studying the moving peak. Those two notes use paper arguments. The deterministic estimates here do not assume Tracy–Widom convergence.
