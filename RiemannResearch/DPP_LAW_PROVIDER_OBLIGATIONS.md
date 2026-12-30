# Continuum DPP law providers: source audit and remaining obligations

## Summable continuum laws

For occupations in $[0,1]$ with finite sum, `OccupationLaw.continuum` mixes the continuous projection laws over the measurable finite Bernoulli selection. Its samples are finite simple counting measures. `totalVariation_le` controls the uniform event error of truncation by the omitted occupation sum. `factorial_window_kernel` gives all binomial window moments as integrals of the weighted kernel determinants, and `pgf_kernel_series` identifies the entire count PGF. The geometric and prefix-budget schedules are instances. [Selection](Probability/BernoulliFiniteSelection.lean) · [Mixture and cutoffs](RH/ParetoOccupationLaw.lean) · [Kernel identities](RH/ParetoOccupationCorrelations.lean)

The [factorial measure](RH/ParetoOccupationFactorialMeasure.lean) now identifies the expectation of each nonnegative Borel ordered-tuple test with the kernel determinant integral, including unbounded tests. Its [L¹ cutoff convergence](RH/ParetoOccupationCorrelations.lean) holds on the full frequency line. The [continuum variance law](RH/ParetoOccupationVarianceDefect.lean) separates intrinsic occupation noise from cross-window kernel energy for every Borel window.

The [paper](PARETO_OCCUPATION_LAWS.md) also identifies the PGF with the intrinsic trace-class operator Fredholm determinant and constructs the nonsummable harmonic law from compatible local total-variation limits. The [spatial Fredholm series](RH/ParetoSpatialFredholm.lean) is an absolutely convergent series of labelled principal minors. The [harmonic Lean module](RH/ParetoHarmonicLawTruncations.lean) supplies finite-rank laws and local trace-norm convergence. The intrinsic operator determinant identity and the harmonic configuration extension remain open in Lean.

For finite configurations, factorial inclusion–exclusion recovers every event from its subconfigurations and gives the $2^{k-1}$ bound in positive order. The finite product estimate retains the individual local mode masses. The harmonic operator tail also deducts the observed prefix mass from its logarithmic upper bound. Almost-sure unboundedness follows from diverging means and a variance of smaller order than the squared mean on a common probability space. The spatial configuration TV comparison and the compatible-law construction still require proofs. [Finite configuration differences](Probability/ConfigurationInclusionExclusion.lean) · [Harmonic tail](RH/ParetoHarmonicLocalRate.lean) · [Count separation](Probability/DivergentWindowCounts.lean)

The finite Bernoulli prefixes now have the full ordered factorial measures on the original Mellin reference space. For harmonic occupations these measures converge monotonically against every nonnegative Borel tuple test. The actual cutoff count PGFs have locally uniform disk bounds and a convergent labelled principal-minor series. [Local count limit](RH/ParetoOccupationLocalGenerating.lean) · Constructing the compatible limiting law on spatial configurations and proving local event total variation remain separate steps. [Cutoff law identification](RH/ParetoOccupationCutLaw.lean) · [Monotone correlations](RH/ParetoOccupationCutCorrelations.lean)

## Ordinary sine law

The [ordered sine construction](Probability/SineProcessExistence.lean)
now proves `OrderedPalm.sineProcessExists` and identifies the fixed
Janossy law unconditionally. The earlier audit below records the status
at its stated revision. In particular, the new proof of positivity uses
[finite Hermite projections](Probability/SineHermiteWindows.lean) and
[domination on the void algebra](Probability/VoidLimitPositivity.lean).
It does not require a provider of `ResolventFormula` or `SineCountMoments`.
The construction applies specifically to the ordinary sine kernel.
Arithmetic convergence of unfolded zeta ordinates remains a separate
hypothesis, `UnitLimit ordinarySine`.

## Source audit at `9d11c58f`

This is a read-only source audit of the current RiemannResearch workspace. It is not a new Lean verification result, a new existence proof, or evidence for an exact commit. No Lean jobs, source edits, remote mutations, or publication actions were performed for this inventory. Paths below are repository-relative; line numbers record the inspected source and may move in later commits.

The new positive occupation package supplies an actual bounded positive contraction, measurable integral kernels, and positive nuclear compressions with exact local trace-norm and truncation formulas. The remaining bridge is probabilistic: an actual continuum configuration law and its count/Fredholm identity. The inspected APIs provide a much shorter route for globally summable occupations than for harmonic occupations.

The finite weighted case now has a direct two-layer projection realization on the frequency line. It supplies one normalized law for all windows, its visible-window PGF and an intrinsic-plus-leakage count variance. Countable continuum sampling remains a separate formal provider. [Finite weighted law](RH/MellinFiniteOccupationLaw.lean) · [Trace and count consequences](MELLIN_OCCUPATION_COUNT_VARIANCE.md)

## 1. Actual finite continuous laws already exist

Namespace: `ProbabilityTheory.ContinuousProjectionDPP`.

| Source | Declaration | Hypotheses and conclusion |
| --- | --- | --- |
| `RiemannResearch/Probability/ContinuousProjectionLaw.lean:45` | `law` | Defines the labeled finite law with density `squaredDet ψ / n!` relative to the product base measure. |
| `RiemannResearch/Probability/ContinuousProjectionDensity.lean:164` | `isProbabilityMeasure_law_of_orthonormal` | A sigma-finite base measure, finitely many complex `MemLp` features with exponent 2, and integral orthonormality give an actual probability measure. No process-existence hypothesis. |
| `RiemannResearch/Probability/ContinuousProjectionLaw.lean:94` | `ae_injective_law` | Integrability of the squared determinant gives almost sure injectivity of the sampled tuple. |
| `RiemannResearch/Probability/ContinuousProjectionLaw.lean:104` | `configuration` | Converts the labeled finite tuple into its finite set of points. |
| `RiemannResearch/Probability/ContinuousProjectionLaw.lean:109` | `ae_card_configuration` | Under squared-determinant integrability, the finite set has cardinality `n` almost surely. |
| `RiemannResearch/Probability/ContinuousProjectionGenerating.lean:44` | `windowCount_generating_det` | For measurable `I` and every complex `z`, the actual finite-law count PGF equals `det (1 + (z - 1) • windowCompression μ ψ I)`. Requires the same square-integrability and orthonormality hypotheses. |
| `RiemannResearch/Probability/ContinuousProjectionGenerating.lean:85` | `windowCount_generating_spectral` | Factors the actual finite-law count PGF over the finite compression eigenvalues. |
| `RiemannResearch/Probability/ContinuousProjectionFredholm.lean:231` | `finiteKernelFredholmSeries_eq_det` | Identifies the finite kernel integral series with the finite cross-Gram determinant. Pairwise cross-product integrability suffices for this algebraic identity. |
| `RiemannResearch/Probability/ContinuousProjectionFredholm.lean:247` | `windowCount_generating_fredholm` | Identifies the actual finite continuous-law PGF with that kernel Fredholm series. |

These theorems support complex features and therefore fit the Mellin modes. The finite count identity is not merely a determinant identity with a hypothetical random variable.

## 2. Countable Bernoulli mode selection is already available

Namespace: `RiemannResearch.Probability.DPP`.

The following are in `RiemannResearch/Probability/DeterminantalDiagonal.lean`:

| Line | Declaration | Scope |
| --- | --- | --- |
| 60 | `diagonalLaw` | Actual Boolean law for a discrete mode family with occupations `p i ∈ Set.Icc 0 1`. |
| 65 | `diagonalLaw_probability` | The constructed measure is a probability measure. |
| 71 | `diagonalLaw_isDPP` | The discrete diagonal correlation kernel is the occupation sequence. |
| 79 | `diagonalLaw_configuration` | Every finite Boolean pattern has the independent Bernoulli product probability. |
| 155 | `diagonalLaw_expected_total` | For `p : ℕ → ℝ` and `Summable p`, expected total mode selection equals `∑' i, p i`. |
| 164 | `diagonalLaw_finite_ae` | Under the same summability hypothesis, the selected mode set is finite almost surely. |

Related support: `RiemannResearch/Probability/DeterminantalCardinality.lean:57`, `IsDPP.expected_setCount`, gives the discrete expected total cardinality under summability of the diagonal.

### Smallest summable-occupation implementation

For budget and prefix-budget occupations, all the mode-selection inputs above already apply. A new module could assemble:

1. A measurable finite-set-valued selection from the almost surely finite Boolean selection. Its value outside the almost sure finite-selection event may be chosen arbitrarily.
2. Conditional on a selected finite mode set `J`, the existing continuous projection law on the actual orthonormal family indexed by `J`.
3. A measurable mixture law on finite simple configurations, or on labeled variable-length tuples with a measurable configuration map.
4. The integrated determinantal correlations with kernel
   \[
   K_\theta(t,u)=\sum_j\theta_j\phi_j(t)\overline{\phi_j(u)}.
   \]
5. The count PGF/Laplace identity for the mixture and its identification with the relevant local Gram/kernel series.

This route does not need a new Bernoulli existence theorem, a new almost sure finiteness proof, or an infinite compact spectral theorem: the actual full modes already diagonalize the globally summable occupation operator. The measurable mixture and the correlation/PGF identities remain new work; they are not claimed proved by this audit.

## 3. Existing infinite discrete DPPs are different providers

`RiemannResearch/Probability/DeterminantalExistence.lean` exposes:

- `contractionDPP` at line132;
- `contractionDPP_probability` at line139;
- `contractionDPP_isDPP` at line148.

Its input is a real kernel on a discrete site type. Every finite point matrix `K_I` and `1 - K_I` must be positive semidefinite. Its output is a probability measure on Boolean site occupancies, with inclusion probabilities equal to finite determinants.

Positivity and contractivity of an integral operator on `L²(dt/(2π))` do not imply contractivity of every finite matrix obtained by evaluating its kernel at sampled points. A continuum kernel diagonal is an intensity density, rather than the inclusion probability of an individual site. Consequently this constructor cannot be directly instantiated with the frequency kernel.

Other discrete results do not remove that distinction:

- `RiemannResearch/Probability/DeterminantalWeakConvergence.lean:79`, `tendsto_boolLaw_of_kernel`, proves convergence on countable Boolean products for already-given DPP laws.
- `RiemannResearch/Probability/ZeroOrdinateInfiniteDPP.lean:108`, `lawOfSpace`, and `:123`, `lawOfSpace_isDPP`, construct an actual law on the discrete, locally finite set of actual zeta-zero labels. `limitingLaw` at line130 and `limitingLaw_isDPP` at line140 remain discrete.
- `RiemannResearch/Probability/DeterminantalBernoulliCount.lean` contains finite Bernoulli subset laws and finite-site spectral count identities, including `finiteLaw_count_eq_bernoulliSubset_count` and `IsDPP.window_count_law_eq_bernoulli`. These are not an infinite compressed-operator spectral count provider.

## 4. The sine Janossy construction provides reusable architecture

Generic algebra is already present in namespace `RiemannResearch.Probability.JanossyInsertion`:

- `RiemannResearch/Probability/JanossyInsertion.lean:112`, `op_add`;
- `:117`, `op_commute`;
- `:129`, `exp_restrict`.

These concern insertion against finite measures, independently of the Mellin operator.

The subsequent realization is specialized to the sine kernel:

| Source | Declaration | Actual scope |
| --- | --- | --- |
| `RiemannResearch/Probability/SineJanossyFiniteVolume.lean:122` | `density_restrict` | Spatial restriction identity for the signed sine Janossy densities. |
| Same file:143 | `density_normalization` | Their total signed mass is one. |
| Same file:185 | `ResolventFormula` | Assumes eigenvalues in `[0,1]`, convergence of the product of `1 - eigenvalue`, a common real positive-semidefinite kernel, and the Fredholm-minor factorization of every Janossy density. |
| Same file:196 | `ResolventFormula.density_nonnegative` | Deduces density positivity from that assumed factorization. |
| `RiemannResearch/Probability/SineJanossyPrefix.lean:288` | `finiteWindowLaw` | Given the resolvent formula, constructs an actual finite-window law with a fixed deterministic exterior. |
| Same file:296 | `finiteWindowLaw_void` | Gives the prescribed sine void probabilities inside that window. |
| Same file:346 | `finiteWindowLaw_clip` | Proves spatial restriction consistency of those finite-window laws with the same exterior. |
| Same file:545 | `trajectory_hasPrefixWeights_of_resolvent` | Resolvent formulas on all exhaustion boxes give the coded trajectory's specified finite-prefix masses. |

The analytic Fredholm-minor factorization in `ResolventFormula` is an input. It is not derived there from an arbitrary locally nuclear positive contraction. Also, `density` is hard-coded to `sineGram`; a generic complex-kernel version would require actual generalization.

The final identification still contains existence hypotheses:

- `RiemannResearch/Probability/SineJanossyPrefix.lean:607`, `positionLaw_spec`, assumes `SineProcessExists`.
- `:614`, `positionLaw_spec_of_countMoments`, assumes an already-given probability law with `SineCountMoments`.
- `RiemannResearch/Probability/SineJanossyPositionLaw.lean:490`, `trajectory_support_of_prefixWeights`, uses an already-given probability law on configurations with the specified prefixes.
- `RiemannResearch/Probability/SineCountMomentRealization.lean:187`, `sineProcessExists_of_countMoments`, converts an existing count-moment realization into the corresponding existence statement.

The unconditional definition of the coded probability measure must therefore not be reported as an unconditional proof of its intended determinantal correlations.

### Configuration-space restriction

`RiemannResearch/Probability/OrderedPointSetLaw.lean:20`, `OrderedPalm.PointSet`, requires a simple locally finite point set that is unbounded above and below. `RiemannResearch/Probability/OrderedPalmPositions.lean:24`, `OrderedPalm.Config`, similarly uses a strictly increasing, two-sided unbounded `ℤ`-indexed enumeration.

These types cannot represent the finite or empty configurations of a budget law. A general continuum occupation law needs a simple locally finite configuration space that allows finite/empty configurations, or a suitable counting-measure representation. Harmonic global trace infinity alone must not be substituted for the existing two-sided support requirements.

## 5. Harmonic occupations require a local construction

For `θ j = 1/(j+1)`, the checked analytic package has infinite global nuclear trace and finite nuclear trace on bounded spatial windows. The countable mode Bernoulli selection is not almost surely finite, so the finite global-mixture argument above does not apply.

The clean remaining obligations are:

1. Construct an actual finite configuration law for each bounded-window positive nuclear contraction. One route uses its compact positive spectral decomposition, countable Bernoulli eigenvalue selection, and a mixture of finite projection laws. A Janossy route instead needs a proved positivity/factorization theorem, not an assumed `ResolventFormula`.
2. Identify the law's correlations or bounded-window Laplace functional with the actual kernel/compression. Kernel identification is needed to make the law independent of choices of spectral representation.
3. Prove compatibility under spatial restriction for an exhaustion by bounded windows.
4. Realize the compatible laws on a general locally finite simple configuration space and prove the intended support properties.
5. Prove its count PGF/Fredholm identity. A first result for `0 ≤ z ≤ 1` or nonnegative Laplace tests is sufficient for a basic probability-law bridge; extension to every complex `z` requires the corresponding integrability control.

Rank truncation and spatial exhaustion are different indices. The existing exact local nuclear tail formula controls the former; it does not itself construct the latter's probability law.

## 6. Fredholm-series results are not yet an intrinsic operator determinant API

Namespace `RiemannResearch.RH.Pareto.SparseMellin`, in `RiemannResearch/RH/SparseParetoMellinFredholm.lean`:

- `fredholm_norm_summable`, line118;
- `prefixPolynomial_tendsto`, line147;
- `det_eq_prefixPolynomial`, line180;
- `count_pgf_tendsto`, line213;
- `localFredholm_error`, line256;
- `count_pgf_error`, line288.

These prove absolute convergence of an explicit series of finite principal Gram minors, convergence of finite determinants and actual finite-law PGFs to it, and quantitative errors. They do not construct the infinite configuration law or identify an independently defined infinite-operator Fredholm determinant.

`RiemannResearch/Probability/WindowFredholmComparison.lean:48`, `fredholm_difference_le`, and `:81`, `fredholm_tendsto_of_spectral_displacement`, are finite-matrix results uniform in rank. They are useful estimates for a future operator-determinant bridge, but do not themselves define that bridge.

An intrinsic operator Fredholm identity needs either:

- a nuclear-operator determinant together with an identification theorem for the positive Gram/kernel series; or
- a spectral-product determinant, its independence of spectral choices, and its identification with the same series.

No generic exposed provider for this step was found in the inspected DPP, continuous-projection, Fredholm, and nuclear-series modules. This is a scoped source-audit conclusion, not a theorem that no implementation exists elsewhere. Some final auxiliary filename queries timed out; the substantive source declarations above were read successfully.

## Recommended next checkpoint

Implement the summable-occupation mixture first, using `diagonalLaw_finite_ae` and `ContinuousProjectionDPP.law`. This gives the budget schedules an actual continuum probability interpretation with the smallest new infrastructure. Keep the harmonic local-to-global construction and intrinsic operator Fredholm identification as separately named obligations until their respective providers are proved.
