# Brownian-grid follow-through: exact conditional statements

**Status, 10 December 2026:** `Analysis/ParetoCoreBrownianGridTransfer.lean`
passed its targeted module check in job `job_lZIImz_BaE3ujEbL3QItz2ibENDfGwsv`
(exit 0, no warnings), alongside the generic and actual Mellin resolvent modules.
[BuildBuddy receipt](https://app.buildbuddy.io/invocation/c3f2b626-0e8d-4aa5-8034-84443f02d11d).
This is targeted verification, not a published follow-through checkpoint.
The module builds on the separately checked exact Pareto-core recovery.

## Common setting and notation

`K : Set (ℝ × ℝ)` is compact, and `C(K,ℝ)` carries a Borel measurable structure
and a second-countable topology, as in the existing native transfer modules.
`SharedArray.rows T` is `floor((log log T)^(1/5))` and
`SharedArray.mesh T = (rows T)^3`. All three statements use `.decreasing` row
order and return convergence of the **field marginal**, the second projection
of the specified scalar/field law.

For the first two theorems, the grid inputs are exactly:

```lean
(brownian : ℕ → ProbabilityMeasure C(K, ℝ))
(sheet : ProbabilityMeasure C(K, ℝ))
{Ω Ξ : ℕ → Type*}
[∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ξ n)]
(μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
(ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
{C D rate : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < rate)
(hKMT : ∀ᶠ n : ℕ in atTop,
  Nonempty (ScalarKMTRow (μ n) (n^3) C D rate))
(hRows : ∀ᶠ n : ℕ in atTop,
  Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
(hBrownian : Tendsto brownian atTop (𝓝 sheet))
```

The KMT constants are common to all sufficiently large row counts. The KMT
and Brownian spaces may differ and may vary with the row count.

## 1. Native orbit field

**Declaration:**
`RiemannResearch.Analysis.PrimePhasePassage.SharedArray.SparseCells.orbitFieldLaw_tendsto_of_brownian_grid`.

With precisely the common setting and grid inputs above, its conclusion is:

```lean
Tendsto (fun T => (jointLaw K (rows T) (mesh T) T .decreasing).map
  measurable_snd.aemeasurable) atTop (𝓝 sheet)
```

The proof rewrites with `orbit_sampleLaw`, composes the Brownian convergence
with `cubic_schedule_limits.rows_atTop`, and applies the bounded-Lipschitz
criterion to `orbit_brownian_grid_test_discrepancy`. The arithmetic-to-Haar,
KMT-grid and Brownian-interpolation errors are already proved inside that
existing discrepancy theorem.

## 2. Exact Pareto-core field transport

**Declaration:**
`RiemannResearch.Analysis.PrimePhasePassage.ParetoCore.coreFieldLaw_tendsto_of_brownian_grid`.

Its additional hypotheses are exactly:

```lean
(θ : ℝ → ℕ → ℝ) (hθ : ∀ T j, 0 < θ T j)
```

With the same grid inputs, its conclusion is:

```lean
Tendsto (fun T => (coreJointLaw K (θ T) (rows T) (mesh T) T .decreasing).map
  measurable_snd.aemeasurable) atTop (𝓝 sheet)
```

It uses `coreJointLaw_eq` pointwise in `T`, then theorem 1. Occupations may
vary with height. No upper occupation bound, summability, uniform lower bound,
or DPP-law assumption is needed for this exact finite recovery statement.

## 3. One infinite scalar KMT source

**Declaration:**
`RiemannResearch.Analysis.PrimePhasePassage.ParetoCore.coreFieldLaw_tendsto_of_scalar_kmt`.

It has the same compact setting, positive occupation hypotheses, `brownian`
and `sheet`. The grid-source hypotheses are replaced by:

```lean
{Ω : Type*} [MeasurableSpace Ω]
(μ : Measure Ω) [IsProbabilityMeasure μ]
(hKMT : KMTTheoremOneAt μ Cells.rewardLaw)
{Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
(ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
(hRows : ∀ᶠ n : ℕ in atTop,
  Nonempty (BrownianRowsLaw K (ν n) n (brownian n)))
(hBrownian : Tendsto brownian atTop (𝓝 sheet))
```

Its conclusion is exactly the recovered field convergence in theorem 2.
`kmtMomentConditions_rewardLaw` supplies the native cosine law's mean,
variance, and exponential moments; `InfiniteKMTCoupling.toScalarRow` supplies
the required cubic finite grids with common constants. The proof then applies
theorem 2.

## What this adds to the earlier abstract-law route

The conclusion remains the compact field weak limit. The improvement is the
**more explicit certificate interface and the assembled comparison proof**:

- `BrownianRowsLaw` requires each elapsed-time row to satisfy `IsBrownianReal`
  and requires independence of entire Brownian paths. `CubicStrongRows` itself
  only specified row marginals and coupling errors.
- The scalar KMT input concerns the actual cosine reward and iid normal
  increments. Existing finite-product and interpolation results derive the
  law comparison, so the caller need not supply an interpolated coupling on
  one probability space covering all heights.
- The orbit marginal requires neither `ScaledHorizontalTight` nor an extra
  zero-density premise. Those concern the modified horizontal-marked views.
- The result does not require or conclude scalar/field independence. It does
  not instantiate `JointComparisons` or construct a directed landscape.

This is a conditional research reduction. More explicit Brownian hypotheses
do not constitute a construction of their providers.

## Calibration and error rate

The physical clock is `[-1,2]`, with `3*m` rewards of mean zero and variance
one per row, each scaled by `1/sqrt(m)`. The endpoints and centered field are

\[
a_n(x)=2xn^{-1/3},\qquad b_n(y)=1+2yn^{-1/3},
\]
\[
F_n=n^{1/6}\bigl(P_n(a_n(x),b_n(y))-2\sqrt n
-2(y-x)n^{1/6}\bigr).
\]

The KMT and Brownian interpolation test errors are bounded by a constant times

\[
\frac{n^{7/6}\log(2+m)}{\sqrt m}
=O(n^{-1/3}\log n)\longrightarrow0\qquad(m=n^3).
\]

The existing arithmetic error is a test-dependent constant times
`fejerError n m + modeError n m T`, also tending to zero on the native schedule.
The exact Pareto-core law equality adds zero error. This is the DOV Theorem 1.3
normalization, with both endpoint factors `2` retained.

## Remaining provider obligations

| Obligation | Status and smallest target |
| --- | --- |
| Scalar cosine KMT existence | Open provider: construct the eventual `ScalarKMTRow` family with common constants, or one `KMTTheoremOneAt μ Cells.rewardLaw` on a sufficiently rich probability space. The moment hypotheses are already proved. |
| Genuine Brownian realization | Open provider: define the canonical Brownian field law and construct its `BrownianRowsLaw`. Mathlib's pinned Brownian modules supply predicates and finite-law tools; the separate upstream `brownian-motion` project contains a continuous canonical construction but has not been integrated here. |
| Brownian/Airy identification | Open provider: prove `Tendsto brownian atTop (𝓝 sheet)` for that concrete field and an identified Airy-sheet law. The existing stronger interface is `CompactDOVMoment`; the new wrapper needs only its weak-convergence consequence. |

The checked exact identities preserve horizontal marked fields too, but this
new marginal wrapper does not prove the cofinal reflected-origin upper bound,
uniform integrability for an unbounded mark statistic, or RH.

## Provenance

- Native marginal assembly: `Analysis/FourPrimeWeakAiry.lean`,
  `orbit_brownian_grid_test_discrepancy` and the marginal proof inside
  `four_prime_joint_weak_limit_of_tight_paper_inputs`.
- Exact recovery: `Analysis/ParetoCorePassage.lean`, `coreJointLaw_eq`.
- Scalar source specialization: `Analysis/PassageKMTTheoremOne.lean`.
- [KMT (1976), Theorem 1](https://www.renyi.hu/~major/articles/KMT2.pdf).
- [Dauvergne–Ortmann–Virág, Theorem 1.3](https://arxiv.org/pdf/1812.00309).
