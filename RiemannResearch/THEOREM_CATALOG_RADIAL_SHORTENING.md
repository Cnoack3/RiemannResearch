# Radial shortening of actual zero ordinates

All declarations belong to `RiemannResearch.Analysis.ActualRadialShortening`. Each cost retains analytic multiplicity and uses the cutoff on the original positive ordinate.

| Lean declaration | Conclusion |
| --- | --- |
| `radialThresholdCount_eq` and `radialThresholdCount_zero` | The inclusive radial count is twice the right-hand count for positive thresholds. At zero the critical-line atom must be added to the radial count. |
| `radial_endpoint_count_iff` and `radial_endpoint_threshold_asymptotic` | The BGSTB endpoint is equivalent to a sublinear inclusive radial count. When $\gamma/T\to1$, its decrement threshold is asymptotic to $1/(8T\log^2 T)$. |
| `fourthMass_bound_of_selberg` | A uniform positive Selberg slope implies $\sum_{\gamma\le T}d^4\ll T/\log^3 T$. |
| `summable_quartic_div_ordinate` | The positive-height series $\sum_\rho d^4/\gamma$ converges with analytic multiplicities. |
| `radialQuadratic_error_uniform` and `sqrtLog_horizontal_transfer_iff_radial` | Changing the quadratic mark's phase from ordinate to radius costs $O(\log T\,|u|/T)$ and preserves every square-root-log transfer limit. |
| `eventually_radialBandCost_lower` | A fixed off-line occurrence gives the lower coefficient $e^{-2\pi d/b}$ at exponent $\theta d-1$. |
| `displacement_lt_of_frequently_small_band` | Cofinal arbitrarily small band costs imply $d<1/\theta$ for every occurrence. |
| `riemannHypothesis_iff_unbounded_radialBandCost` | Cofinal smallness at an unbounded set of positive fixed slopes is equivalent to RH. |
| `tendsto_log_pairCost_div_log` | The fixed-slope log pair cost divided by log height tends to $\theta D-1$ when $D>0$. |
| `tendsto_log_frequencyPairCost_div_schedule` | For $u\to\infty$ and $\log T/u\to0$, the log pair cost divided by $u$ tends to $D$ when $D>0$. |
| `riemannHypothesis_iff_bounded_log_sq_pairCost` | RH is equivalent to boundedness on one divergent sequence of heights at the frequencies $(\log T)^2$ and $(\log T)^2-1$. |

**External analytic input.** `radialBandCost_decay_of_bellotti` proves the closed-band estimate with $c=0.0005$ from `BellottiKorobovVinogradovNonvanishing`. The Ingham shell bound has a Lean provider. Formalizing the Bellotti input remains open. [Bellotti, Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3)

**Open RH obligation.** Establish boundedness of the log-squared pair cost on a sequence tending to infinity. [Research note](RH/RadialOrdinateShortening.md)

## Ingham–Selberg marked windows and irrational rotations

For a uniform start on $[-H,T]$, `ActualZeroOrdinate.endpointMarkedWindowMean_div_width` gives the inclusive mean per unit width exactly as $F(T)/(T+H)$. The equivalences `endpointLittleO_iff_markedWindowMean` and `endpointLittleO_iff_oneTurn_mean_per_m` use eventually positive widths with $H=O(T)$. The strong endpoint $F(T)=o(T/e)$ remains open. [Window formalization](Analysis/EndpointMarkedWindow.lean)

In the circle model `MarkedCircleRotation.irrational_rotation_samples_haar` gives Haar averages along the irrational orbit. `irrational_rotation_first_and_marked` gives limits $0$ and $1/2$ for the same orbit with first-harmonic weights $1$ and $1+\cos\theta$. The two reflected displacements have identical squared marks. Cancellation of the signed marked statistic for actual zeta occurrences remains open. [Circle formalization](Analysis/MarkedCircleRotation.lean)
