# Brownian providers for the Pareto-core / Airy transfer

Initial read-only source audit, 10 December 2026. Repository provider sources
were read at `8eb0f16bc520e72d22f26a7d0b8c63a666f56e88`. A complete follow-through
candidate, `Analysis/ParetoCoreBrownianGridTransfer.lean`, was subsequently
prepared and passed its targeted module check in job
`job_lZIImz_BaE3ujEbL3QItz2ibENDfGwsv` (exit 0, no warnings), alongside the two
resolvent modules. This is targeted verification; the follow-through has not
yet received a published full-project checkpoint. The checked Pareto-core modules supply
exact recovery of the native rewards and fields. The probabilistic providers
below remain separate obligations.

## 1. What is already formalized

| Interface / result | Exact role | Source |
| --- | --- | --- |
| `SharedArray.CubicStrongRows` | Rows on one probability space, their specified field marginals, and expected uniform row-coupling errors. It does **not** assert `IsBrownianReal` or independence. | `Analysis/PrimeCubicRowTransfer.lean` |
| `SparseCells.BrownianRowsLaw` | Genuine Brownian certificate: every elapsed-time centered row satisfies Mathlib's `IsBrownianReal`; whole rows satisfy `iIndepFun`; the compact field is measurable and has the specified pushforward law. | `Analysis/PassageGridLawComparison.lean` |
| `SparseCells.ScalarKMTRow` | Separate iid reward and iid standard-normal sequences of length `3*m`, exact marginal laws, and the KMT maximal-partial-sum tail. This is an input structure, not an existence theorem. | `Analysis/PassageGridLawComparison.lean` |
| `SparseCells.InfiniteKMTCoupling`, `KMTTheoremOneAt` | Infinite scalar KMT source. `toScalarRow` proves the finite restriction. `kmtMomentConditions_rewardLaw` proves the native cosine law meets mean, variance and exponential-moment hypotheses. Actual KMT existence is still assumed. | `Analysis/PassageKMTTheoremOne.lean` |
| `FiniteRowProductLaws.independent_copies_matrix_law` | Constructs independent row copies on a finite product space and identifies the entire iid cell law. | `Analysis/FiniteRowProductLaws.lean` |
| `kmt_to_gaussian_grid` | Constructs the product of scalar KMT couplings and bounds the reward-grid / Gaussian-grid field discrepancy. No Brownian path constructor is required in this step. | `Analysis/PassageGridLawComparison.lean` |
| `normalizedCell_matrix_law` | From genuine independent Brownian rows, proves their normalized mesh increments have exactly the iid standard-normal cell law. | `Analysis/BrownianNormalMeshLaw.lean` |
| `physicalBridgeError_mean` | Derives an integrable Brownian interpolation error and an explicit logarithmic mean bound from `IsBrownianReal`. | `Analysis/PhysicalBrownianMeshError.lean` |
| `gaussian_grid_to_brownian` | Uses those Brownian increments and interpolation bounds to compare the Gaussian grid with the specified genuine Brownian passage field. | `Analysis/PassageGridLawComparison.lean` |
| `orbit_brownian_grid_test_discrepancy` | Assembles actual occurrence sampling → product Haar → Gaussian grid → genuine Brownian rows on the native cubic schedule. Accepts separate spaces for the KMT and Brownian constructions. | `Analysis/FourPrimeWeakAiry.lean` |
| `CompactDOVMoment`, `.weak`, `.unique` | Precise DOV compact coupling input, its weak-convergence consequence, and uniqueness of the resulting limit law. The input itself is not constructed. | `Analysis/FourPrimeWeakAiry.lean` |
| `JointComparisons` | Three bounded-Lipschitz comparison inequalities for the scalar/field pair. This is a proposition to instantiate, not a Brownian constructor. | `Analysis/PrimePhaseDirectedPassage.lean` |

`BrownianRowsLaw` uses

\[
t\longmapsto v_i(t-1)-v_i(-1),\qquad t\ge0,
\]

as its standard Brownian process. Its independence field concerns these entire
processes, not merely fixed-time random variables. Starting constants cancel
from passage scores. Consequently a positive-time Brownian motion, extended
continuously to physical times below `-1`, suffices on the eventual compact
clock; a new two-sided construction is unnecessary for this finite-window
interface.

## 2. Exact normalizations and available error budget

Under product Haar the native reward is `sqrt 2 * cos(phase)`. Its mean is zero,
variance is one, and its absolute value is at most `sqrt 2`. There are `3*m`
increments per row on the physical clock `[-1,2]`, each divided by `sqrt m`.
Thus the comparison Brownian rows have variance parameter one per unit of
physical time.

For `n` rows the endpoint chart is

\[
a_n(x)=2x n^{-1/3},\qquad b_n(y)=1+2y n^{-1/3},
\]

and the field is

\[
F_n(w)(x,y)=n^{1/6}\left[
P_n(w;a_n(x),b_n(y))-2\sqrt n-2(y-x)n^{1/6}\right].
\]

Keep both factors `2`, the row direction `.decreasing`, and the same endpoints
in the reward, Gaussian and Brownian fields. `RowCoupling.eventually_endpoints`
puts both endpoints in `[-1,2]` in the right order on every fixed compact `K`.
This is the calibration in DOV Theorem 1.3.

Suppose the scalar KMT input has constants `C,D,r` with `C,D >= 0`, `r > 0`,
and raw maximum partial-sum tail

\[
\Pr\{M_{3m}>C\log(3m)+u\}\le D e^{-ru},\qquad u>0.
\]

The checked mean estimate uses

\[
A_{\rm KMT}=2C+\frac{D/r}{\log2},\qquad
A_{\rm bridge}=2+\frac{3+2\log12}{\log2}.
\]

For a bounded Lipschitz field test of Lipschitz constant `L`, the two field
comparisons sum to at most

\[
2L(A_{\rm KMT}+A_{\rm bridge})
\frac{n^{7/6}\log(2+m)}{\sqrt m}.
\]

This follows from the deterministic bound

\[
\|F_n(w)-F_n(v)\|_{C(K)}
\le 2 n^{1/6}\sum_{i=1}^n\|w_i-v_i\|_{\infty,[-1,2]}.
\]

The existing native schedule is
`n = floor((log log T)^(1/5))`, `m=n^3`, `D_cells=3*n*m`. It makes the displayed
coupling budget `O(n^(-1/3) log n)`, hence zero in the limit. The already-proved
arithmetic comparison contributes a test-dependent constant times
`fejerError n m + modeError n m T`; both terms tend to zero on this schedule.
Exact Pareto-core recovery adds **zero** to these budgets.

## 3. Smallest useful next providers

### A. Canonical finite Brownian rows

Define a concrete probability law `canonicalBrownianField K n` and construct

`BrownianRowsLaw K (canonicalRowMeasure n) n (canonicalBrownianField K n)`.

Use a finite product of a genuine continuous standard Brownian path law.
For a process with continuous paths for every sample, set the physical row to
`B_i(max(0,x+1)) - B_i(0)`. The tasks are finite-product independence, the
`IsBrownianReal` transport, measurability into continuous-path space, and
measurability of the compact passage field. The law should be the actual
pushforward of this field. Merely assigning the name “Brownian” to an arbitrary
`ProbabilityMeasure C(K,ℝ)` does not discharge this provider.

### B. The scalar cosine KMT source

Construct one `InfiniteKMTCoupling mu rewardLaw C D r` with the displayed signs,
or the corresponding `KMTTheoremOneAt mu rewardLaw`, on a sufficiently rich
probability space. The moment hypotheses are already proved. Do not assert this
coupling on an arbitrary fixed probability space: a Dirac space cannot carry
the required nondegenerate iid sequences.

### C. The genuine Brownian / Airy-sheet limit

For the canonical Brownian field, prove its compact weak convergence to an
independently identified Airy-sheet law. A stronger existing target is
`CompactDOVMoment K canonicalBrownianField sheet`; it requests couplings `q_n`
with the correct marginals and, for some `a>1`,

\[
\mathbb E_{q_n}a^{\|F_n-S\|_{C(K)}^{3/2}}\longrightarrow1.
\]

This is the moment form of DOV Theorem 1.3. The current repository uses it as
an input. An arbitrary limit law called `sheet` is not a formal identification
with the DOV Airy sheet. A full directed-landscape construction additionally
needs the coherent time-slab/metric-composition structure; a compact two-endpoint
field limit alone does not provide it.

### Recommended order

Supply A and B, then use the existing **two-space** comparison route.
`orbit_brownian_grid_test_discrepancy` already avoids having to attach Brownian
bridges to the KMT probability space. With C, bounded-Lipschitz convergence gives
the native field limit, and the exact core field-law identity gives the recovered
field limit. A direct constructor of `CubicStrongRows` on one fixed space for
all real heights is stronger than this minimal requirement.

A complete local candidate now extracts the native orbit marginal proof
appearing inside `four_prime_joint_weak_limit_of_tight_paper_inputs` (the `hB`,
`hbase`, `hd` assembly). `orbitFieldLaw_tendsto_of_brownian_grid` needs scalar
KMT rows, genuine Brownian rows, and Brownian weak convergence; it needs neither
`ScaledHorizontalTight` nor a zero-density input for the orbit marginal.
`coreFieldLaw_tendsto_of_brownian_grid` transports this through the checked
exact recovered law equality, and `coreFieldLaw_tendsto_of_scalar_kmt` supplies
all finite grids from one scalar KMT source. These three declarations passed
the targeted check; their statements retain the KMT, Brownian-row, and Brownian-limit
certificates as explicit assumptions. See `BROWNIAN_GRID_FOLLOWTHROUGH.md` for
the exact scopes. No new probabilistic provider is supplied by the wrappers.

## 4. What remains for the scalar × Airy product theorem

For independent standard Brownian physical rows, define

\[
G=n^{-1/2}\sum_i B_i,\quad R_i=B_i-G/\sqrt n,\quad
Z=\frac{G(2)-G(-1)}{\sqrt3}.
\]

Then `G` must be proved standard Brownian, `Z` must have exactly `N(0,1)`, and
the whole residual process must be independent of `G`. The repository already
proves `gaussian_average_indep_residual` for a jointly Gaussian vector process
whose cross-row covariance is `if i=j then kernel s t else 0`. It also proves
the common-path telescoping identity and `edge_common_path_error`. The remaining
provider must instantiate those Gaussian/covariance assumptions from the actual
Brownian product, push independence through the residual passage map, and give
an integrable, row-count-independent bound for `sup[-1,2] |G|`.

The resulting comparison is

\[
\|F_n(B)-F_n(R)\|_{C(K)}
\le 2n^{-1/3}\sup_{[-1,2]}|G|,
\]

so its bounded-Lipschitz expectation error is `O(n^(-1/3))`. This is the third
entry in `comparisonErrors`. `JointComparisons` still assumes the actual→Haar,
Haar→Brownian, and Brownian→normal×residual inequalities. The generic tensor-Fejér
coordinate bound, `RowCoupling.kmt_pushforward_test`, and the Gaussian/common-path
lemmas are ingredients for constructing that provider, but their presence does
not itself instantiate all three inequalities. The field-only grid theorems
also need corresponding pair-law wrappers if this two-space route is used for
the full scalar/field product.

## 5. Mathlib and upstream availability

The audited repository pins Mathlib to
`51e6992efd06126df61a496bebf8f49482a4e129` (`v4.33.0-rc2`). Its `Mathlib.lean`
exports two Brownian-motion modules:

- `Mathlib.Probability.BrownianMotion.Basic`: `IsPreBrownianReal`,
  `IsBrownianReal`, Gaussian finite laws, independent increments, covariance,
  and scaling/shift transformations.
- `Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily`: the centered
  Gaussian finite-dimensional family with covariance `min(s,t)` and its
  projective consistency.

No canonical `brownian`/`wienerMeasure` constructor was found in that pinned
Mathlib source. The repository manifest does not include the separate
`brownian-motion` project.

The upstream [BrownianMotion/Gaussian/BrownianMotion.lean](https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean)
does contain `ProbabilityTheory.brownian`, `continuous_brownian`,
`isBrownianReal_brownian`, `measurable_brownian_uncurry`, `covariance_brownian`,
and `wienerMeasure`. It builds a continuous modification using the Gaussian
projective limit and Kolmogorov–Chentsov machinery. This is a concrete source for
provider A, subject to dependency/version integration; it has not been compiled
against this repository in this audit. It does not discharge KMT or DOV.

## Sources

- [Repository provider source at audited SHA](https://github.com/Cnoack3/RiemannResearch/blob/8eb0f16bc520e72d22f26a7d0b8c63a666f56e88/RiemannResearch/Analysis/PassageGridLawComparison.lean).
- [Scalar KMT interface](https://github.com/Cnoack3/RiemannResearch/blob/8eb0f16bc520e72d22f26a7d0b8c63a666f56e88/RiemannResearch/Analysis/PassageKMTTheoremOne.lean).
- [Assembled grid discrepancy and DOV interface](https://github.com/Cnoack3/RiemannResearch/blob/8eb0f16bc520e72d22f26a7d0b8c63a666f56e88/RiemannResearch/Analysis/FourPrimeWeakAiry.lean).
- [Joint scalar/field interface and Gaussian decomposition](https://github.com/Cnoack3/RiemannResearch/blob/8eb0f16bc520e72d22f26a7d0b8c63a666f56e88/RiemannResearch/Analysis/PrimePhaseDirectedPassage.lean).
- [Pinned Mathlib Brownian definitions](https://github.com/leanprover-community/mathlib4/blob/51e6992efd06126df61a496bebf8f49482a4e129/Mathlib/Probability/BrownianMotion/Basic.lean).
- [Dauvergne–Ortmann–Virág, Theorem 1.3](https://arxiv.org/pdf/1812.00309).
- [Komlós–Major–Tusnády, 1976, Theorem 1](https://www.renyi.hu/~major/articles/KMT2.pdf).
