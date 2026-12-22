# Prime samples and Poisson peaks, 2026-12-21

Namespace `RiemannResearch.Analysis.PrimeSamplePoisson`.
See [the derivation and assumptions](PRIME_SAMPLE_POISSON.md).

## Established with the indicated hypotheses

| Module | Results |
| --- | --- |
| [PrimeSamplePoisson](Analysis/PrimeSamplePoisson.lean) | `hadamard` gives the exact linear sum under RH. `line_eq`, `poisson_peak`, `poisson_regular`, `poisson_cap_iff` identify the actual completed logarithmic derivative, its limiting peaks, and the pointwise upper test under RH. |
| [PrimeSamplePoisson](Analysis/PrimeSamplePoisson.lean) | `common_limit` and `powers_iff` connect the peak limit and a finite order of the absolutely convergent prime-power divided differences under RH. |
| [PrimeSampleEnergy](Analysis/PrimeSampleEnergy.lean) | `cubic_identity` and `energy_exact` give the finite correction formula at positive integer endpoints, unconditionally. |
| [PrimeSampleGrid](Analysis/PrimeSampleGrid.lean) | `nearestBelow_limits` justifies rounding down on the stated grid, unconditionally. `height_finite` follows from RH. |
| [PrimeSampleCompact](Analysis/PrimeSampleCompact.lean) | Under RH, `initial_eq`, `row_continuous`, `row_antitone` and `compact_rows` give the compact upper bound from strict bounds on the atoms. `mesh_bound` gives the converse for every threshold above one under simplicity. `power_grid_iff` and `power_grid_iff_poisson` give the one-grid-per-height equivalences with no analytic inputs beyond RH. |

## Conditional research reductions

| Declarations | Lean hypotheses in addition to RH |
| --- | --- |
| `prime_coefficient`, `coefficient_regular`, `sample_moving`, `compact_upper`, `both_maxima`, `grid_iff` | Open provider for `SampleExpansion`, uniform approximation of the complex prime sample by finite frequency sums. |
| `mellin_peak`, `mellin_cap_iff` | Open provider for `MellinBoundary`, the local prime series identity with continuous regular part. |
| `poisson_excess`, `poisson_square_iff` | Open providers for `PoissonPairIntegral` and `PoissonIntegrable`. The reduction to those two fixed-width facts includes summation and domination of all pairs. |
| `prime_parseval`, `prime_energy_iff` | Open providers for `SelbergSharp.CramerIdentity` and `CorrectionBounds`. The mean transfer itself requires only these two inputs. |

**Open simplicity estimate.** Prove one of `PoissonCap`,
`PrimePowerCap` or `PowerGridCap` independently. The alternatives `GridCap`,
`MellinPeakCap`, `PoissonSquareCap` and `PrimeEnergyCap` require the
corresponding analytic inputs as well. Neither GRH nor ERH is invoked as
a multiplicity estimate. There is no theorem here deducing simplicity
from the three zero-location hypotheses alone.
