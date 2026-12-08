# How far the coefficient-one slope-two bound reaches

Put \(L=\log T\) and \(y=(\sigma-\tfrac12)L\). Let \(N_+(\sigma,T)\) count the nontrivial zeros with \(0<\Im\rho\le T\) and \(\Re\rho\ge\sigma\), with analytic multiplicity. The coefficient is exactly one in each bound below.

## Closed intervals

For each row there is one height \(T_0\) such that, for every \(T\ge T_0\) and every \(0\le y\le A\),
\[
  N_+\!\left(\tfrac12+\frac{y}{\log T},T\right)\le T\log T\,e^{-2y}.
\]

| Source for the interval | Certified upper endpoint \(A\) | Analytic premise in the Lean declaration |
|---|---:|---|
| Conrey’s optimized fixed-strike stop loss | \(1.55584168166444711\) | Conrey’s stop-loss estimate |
| Cumulative Montgomery–Taylor proportion | **\(1.82364680975892\)** | None. The repository proves the cumulative proportion. |
| Knausgård, Theorem 1.3 | \(1.82523329155292840\) | Knausgård’s cumulative simple critical-line proportion |
| November 19 ten-point certificate | \(1.82538813913189579\) | The external cumulative distinct critical-line proportion |

The physical width of each interval is \(A/\log T\). A zero with real part exactly equal to the cutoff contributes its full order. At \(y=0\), the proof uses the total count. Reflection pairs the disjoint positive and negative tails for \(y>0\).

## Conrey’s optimized strike

Sample one of the \(N(T)\) zero occurrences uniformly and set \(X=L|\Re\rho-\tfrac12|\). At each fixed \(v\ge0\) the limiting upper bound for \(\mathbb E_T[(X-v)_+]\) is
\[
 F(v)=\log\frac{1-e^{-22v/7}}{1-e^{-8v/7}},\qquad F(0)=\log(11/4).
\]
Reflection gives \(2N_+/N(T)=\Pr_T(X\ge y)\) for \(y>0\). For \(v<y\), every occurrence with \(X\ge y\) contributes at least \(y-v\) to the stop loss. Since \(N(T)/(T\log T)\to1/(2\pi)\), a strict scalar margin \(F(v)<4\pi(A-v)e^{-2A}\) suffices on \(7/6\le y\le A\) whenever \(v\le 2/3\). On that interval \((y-v)e^{-2y}\) decreases. Reflection and the total count cover \(0<y\le7/6\).

Lean encloses the exponentials at \(v=0.66658889731080942816\) using a 31st-degree Taylor polynomial at one quarter of each argument and a proved remainder. It checks the strict margin with a directed lower bound for \(\pi\). This refines the earlier certified endpoint \(1.55584168\). [Conrey, §5](https://doi.org/10.1515/crll.1989.399.1) · [Derivation of the stop-loss profile](OptimizedHorizontalMoments20261119.md)

## Why these digits matter

At \(B=1.55584168166444712\), place mass \(p=0.559529449985116064\) at \(X=B\) and the remaining mass at \(X=0\). Its stop loss is \(p(B-v)_+\) at every \(v\ge0\). It satisfies
\[
 p(B-v)_+\le F(v)\quad\text{for all }v\ge0,\qquad
 p>4\pi e^{-2B}.
\]
The unit-coefficient count would require the reverse inequality for the survival probability at \(B\). This probability law therefore places the information limit of the Conrey profile within \(10^{-17}\) of the closed endpoint above. It is a comparison law for the scaled horizontal displacement. The actual zeta zeros can obey stronger arithmetic constraints.

For the certificate, \(F\) is convex on the positive half-line. Its tangent at \(r=0.66658889731080943635\) dominates \(p(B-v)\) at both ends of \([0,B]\), hence everywhere on that interval. The continued value \(F(0)\) covers the zero strike. For \(v>B\), the atom pays zero. All decimal constants in the certificate denote rationals.

## A larger interval from zeros on the line

If the limiting lower critical-line proportion is \(\kappa<1\), the right-hand count at a positive displacement is at most half the off-line count. With \(d=1-\kappa\), the proportion argument gives every closed interval of radius
\[
 A<\tfrac12\log\frac{4\pi}{d}.
\]
At an individual height with \(N(T)>N_0(T)\), the measured off-line count gives the closed positive radius \(\tfrac12\log(2T\log T/[N(T)-N_0(T)])\). If \(N(T)=N_0(T)\), every positive-threshold count is zero. [Finite-height reflection bound](../Analysis/ActualSelbergUnitBand.lean)

The full Montgomery–Taylor value is \(\kappa=\tfrac32-x\cot x\), \(x=1/\sqrt2\). Lean uses its cumulative critical-line theorem and verifies \(\kappa>0.67250070367941\) by enclosing \(\exp(ix)\). The resulting numerical interval has no analytic premise. Lamzouri independently proved the critical-line input. [Lamzouri, Theorem 1.1](https://arxiv.org/html/2609.02882v2#S1)

Knausgård supplies the fraction \(1669159/2478195\) for simple zeros on the line. The ten-point certificate supplies its exact rational fraction for distinct critical-line zeros. In each case those zeros contribute at least that many copies to the inclusive boundary count. Each Lean theorem records the external fraction it uses. [Knausgård, Theorem 1.3](https://arxiv.org/html/2610.08965v1#S1) · [Ten-point certificate and source](https://www.riemannzeta.fun/submissions/bakken-ten-hw-one-unit)

## The growing transition

The Conrey profile permits mass \(0.328\) at \(X=1.85\), with the rest at zero. Decreasing either the mass or the positive location preserves all the stop-loss bounds. In particular, for the proportions in the last three rows, placing the full permitted off-line mass \(d\) just beyond \(\tfrac12\log(4\pi/d)\) violates the slope-two survival budget while respecting the proportion and the complete Conrey profile. This identifies the limiting reach of those two scalar inputs for these values of \(d\).

All four numerical radii are fixed in the scaled coordinate \(y\). An unsigned coefficient-one estimate throughout a growing near-line transition still requires an additional bound on the actual zero distribution.

## Lean verification

[Conrey’s closed count](../Analysis/ConreySharpClosedWindow.lean) · [Two-atom obstruction](../Analysis/ConreyStopLossWindowObstruction.lean) · [Critical-proportion windows](../Analysis/CriticalProportionClosedWindow.lean)
