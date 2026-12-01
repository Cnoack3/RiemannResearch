# Radial shortening of actual zero ordinates

All declarations belong to `RiemannResearch.Analysis.ActualRadialShortening`. Each cost retains analytic multiplicity and uses the cutoff on the original positive ordinate.

| Lean declaration | Conclusion |
| --- | --- |
| `eventually_radialBandCost_lower` | A fixed off-line occurrence gives the lower coefficient $e^{-2\pi d/b}$ at exponent $\theta d-1$. |
| `displacement_lt_of_frequently_small_band` | Cofinal arbitrarily small band costs imply $d<1/\theta$ for every occurrence. |
| `riemannHypothesis_iff_unbounded_radialBandCost` | Cofinal smallness at an unbounded set of positive fixed slopes is equivalent to RH. |
| `tendsto_log_pairCost_div_log` | The fixed-slope log pair cost divided by log height tends to $\theta D-1$ when $D>0$. |
| `tendsto_log_frequencyPairCost_div_schedule` | For $u\to\infty$ and $\log T/u\to0$, the log pair cost divided by $u$ tends to $D$ when $D>0$. |
| `riemannHypothesis_iff_bounded_log_sq_pairCost` | RH is equivalent to boundedness on one divergent sequence of heights at the frequencies $(\log T)^2$ and $(\log T)^2-1$. |

**External analytic input.** `radialBandCost_decay_of_bellotti` proves the closed-band estimate with $c=0.0005$ from `BellottiKorobovVinogradovNonvanishing`. The Ingham shell bound has a Lean provider. Formalizing the Bellotti input remains open. [Bellotti, Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3)

**Open RH obligation.** Establish boundedness of the log-squared pair cost on a sequence tending to infinity. [Research note](RH/RadialOrdinateShortening.md)
