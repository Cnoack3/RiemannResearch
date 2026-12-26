# Prime-phase passage across three zeta research tracks

## Compact endpoint interpolation and the marked cubic fields

[CompactEndpointMesh](Analysis/CompactEndpointMesh.lean) proves
`EndpointMesh.Mesh.error_eq` and `Mesh.to_sheet` for arbitrary finite marks
with the uniform maximum metric. The compactum containing the stencil can
exceed the display compactum. Only positive weights require localization.
`modulus_lipschitz` and `modulus_tendsto` establish measurability and decay
of the limiting modulus. `in_probability` and `in_distribution` use a common
realization. `weak_of_weak` handles changing interpolation maps and
`weak_of_grid` permits different probability spaces with joint grid error
tending to zero in probability and a weakly convergent comparison law.

[CubicEndpointMesh](Analysis/CubicEndpointMesh.lean) checks the native
chart, one-cell bound `cubic_locality`, signed correction `center_drift`,
affine case `center_exact` and clipped bound `center_bound`. The declarations
`brownian_native` and `actual_native` compare literal normalizations.
`two_grid_RH` uses the common angular vector for Pareto and Ingham.

**Conditional research reduction.** `two_marked_cubic_weak` transfers the
cumulative two-mark occurrence law to two restrictions of one field.
Open inputs are the scalar cosine KMT source and the compact DOV moment
for the product Wiener law with canonical sheet identification. No GRH
input appears. Other prime families and dyadic clocks require their own
joint comparisons. See the [proof and scope](Analysis/CubicEndpointMesh.md).

## Two cuts of a weighted Haar row

[PrimeHaarSegment](Analysis/PrimeHaarSegment.lean) gives the exact signed
correction for a segment between two prefix cuts. In `PrimeHaarSegment`,
`level_cross` gives the inner product at block length 2h > 0 as
w(b)²/(2h) times the product of the tent heights when the two cuts
share an in-range block, and zero otherwise. A boundary has height zero.
For arbitrary real amplitudes, `segment_eq` subtracts twice the full
inner product, including the constant coordinate, from the two energies.
For M = 2^n, k,l in [0,M] on the integer grid, and w(b)² = K b for b > 0,
`segment_cost` consequently gives

    segment w n k l = K M (cost n (k/M) + cost n (l/M))
                      − 2 (K k l / M + crossDetails w n 1 k l).

Here cost is `PrimeHaarEnergy.cost`. This deterministic identity leaves
the probabilistic maximal comparison and arithmetic inputs separate.

## Weighted Haar coefficient norm for the passage mesh

[PrimeHaarCoefficients](Analysis/PrimeHaarCoefficients.lean) evaluates
the squared Euclidean norm of the prefix responses. In namespace
`PrimeHaarCoefficients`, `response_eq` evaluates a single coordinate
using the signed prefix in `PrimeHaarPrefix.level_prefix`. For real w
satisfying w(b)² = K b at each positive block count, `energy_eq` gives

    energy w N k = K 2^N · PrimeHaarEnergy.cost N (k / 2^N)

for 0 ≤ k ≤ 2^N, including the constant mode with amplitude w(1).
At N = n+2, `energy_le` gives the upper bound K 2^N · PrimeHaarEnergy.peak n.
For grid normalization w(b) = α_b/√q use K = A/q when α_b² = A b.
This deterministic identity requires no assumptions about phase laws.

## Energy of one cut across dyadic levels

[PrimeHaarEnergy](Analysis/PrimeHaarEnergy.lean) optimizes the scalar
recurrence for the squared prefix coefficients when squared amplitudes
at a level are proportional to its number of blocks. In namespace
`PrimeHaarEnergy`, start at t = min(x,1−x) and iterate t ↦ min(2t,1−2t).
The cost includes x² for the constant and the first n+2 squared iterates
starting with t. For x in [0,1] with 2^(n+2)x integral, `cost_le_peak`
and `peak_attained` give the exact maximum

    (n + 9 − a/2 + 3a²/8)/9, attained at x = 1 − a/4,

where a = apex n, apex 0 = 0 and apex (n+1) = (1 − apex n)/2.
The proof retains the full loss in `wave_identity` and controls deviation
by `loss_distance`. The identification with the Haar array and the
smoothing moment comparison are separate from this recurrence theorem.

## Discrete Haar prefixes in the smoothed passage rows

[PrimeHaarPrefix](Analysis/PrimeHaarPrefix.lean) works with signed real
coefficients on blocks of length 2h. In namespace `PrimeHaarPrefix`,
`pulse_prefix` and `level_prefix` give the exact clipped tent contribution
of a prefix. The estimate `tent_mass` bounds the total across one level
by h. Thus `level_bound` costs at most B √(2h)/2 when |zⱼ| ≤ B.
The factor 1/2 is attained by a midpoint cut in one block.
The theorem `row_prefix_bound` sums these costs over finitely many levels
and adds |c| √M for the separate constant mode on prefixes k ≤ M.
For the padded passage grid set 2h = M/b at a level of b blocks.
This deterministic estimate does not supply the smoothing law, the
arithmetic Fourier estimate or a process limit.

## Directed passage and the energy of traversed cells

[PrimeMeshPassage](Analysis/PrimeMeshPassage.lean) adds
`PrimePhasePassage.meshRow` and `PrimePhasePassage.mesh_passage_energy`.
For positive row count, finitely many columns j, continuous nondecreasing
functions hⱼ and a ≤ b, write Dⱼ = hⱼ(b) − hⱼ(a). Each row is the sum of
hⱼ times the corresponding signed real increment. For arrays x and y,
the absolute passage difference is bounded by

    √((∑ⱼ Dⱼ) (∑ᵢⱼ Dⱼ (xᵢⱼ − yᵢⱼ)²)).

At fixed cuts the row weights in column j telescope to Dⱼ. Weighted
Cauchy–Schwarz and the maximizing cuts for the two arrays give the bound.
For the clipped ramps in `primeRow`, with mesh 1/q on [−1,2] and
normalization included in the increments, ∑ⱼ Dⱼ = q(b−a) for endpoints
inside this interval. Changing increments in untraversed cells has zero
cost. The finite bound needs no hypothesis on zero locations, independence
or covariance. Arithmetic approximation and the limiting Brownian passage
law require separate arguments.

## Harmonic energy for a projected prime field

[PrimeWienerEnergy](Analysis/PrimeWienerEnergy.lean) controls the local
Wiener norms used in support truncation. For each distinct base p, let
x(p,k) be the amplitude at positive harmonic k (array index k − 1)
after combining signed contributions from both marks. Set η(p) = ∑ₖ x(p,k).
The cutoff n(p) may vary and may be zero. For arbitrary signed real
entries and any center, `square_identity` gives the exact weighted
square remainder including the upper endpoint. The choice of center
η(p) yields `local_bound`, namely η(p)² ≤ ∑ₖ k(k+1)x(p,k)².

For m bases, nonnegative η(p), and E an upper bound on the sum of these
weighted energies, `wiener_bound` gives

    ∑ₚ (exp(η(p)) − 1) ≤ √(m E) + exp(√E) E.

This leaves the normalized coefficient estimate and the arithmetic
comparison of the projected fields as separate tasks.

## Transport of the full phase vector

[FiniteHaarDistortion](Analysis/FiniteHaarDistortion.lean) gives a finite
lower bound before projection to prime block sums. For every fixed label i,
the measurable vector Xᵢ of m wrapped errors must have product uniform law
on (−π,π] in radians. Write Zᵢ = ‖Xᵢ‖². For t > 0, `laplace_le` bounds
E exp(−t Zᵢ) by b(t)^m where b(t) = √(π/t)/(2π). For a selector I on
the same probability space, real hᵢ and positive tᵢ, `weighted_lower` proves

    E Z_I ≥ E [(h_I + 1)/t_I] − ∑ᵢ exp(hᵢ) b(tᵢ)^m / tᵢ.

The selected cost and the selected first term must be integrable. There
is no independence assumption between the selector and the target, or
across labels. Repeated occurrences can be grouped with their total mass.
The bound leaves open the transport cost of the projected field.

## Entropy and the wrapped Laplace integral

[FiniteHaarEntropy](Analysis/FiniteHaarEntropy.lean) assumes measurable
selector fibers and integrable selected cost. Its cellwise proof of
`entropy_dual` allows null labels. With m > 0 angles, entropy H in nats
and summed squared error Z, `optimal_tilt`, `optimum` and `entropy_lower`
give E Z ≥ (2π/e) m exp(−2H/m). The separate tilts in `label_lower`
replace exp(−2H/m) by ∑ pᵢ exp(2 log(pᵢ)/m). The lemma `grouped_entropy_le`
compares fiber sums to occurrence masses. Only merge labels with identical
costs for the comparison used. The exact `laplace_eq` and `wrapped_lower`
use the integral over (−π,π] at every positive t.

[Entropy and the cubic mesh](RH/PrimePhaseEntropy.md) gives the analytic
optimization, dimension thresholds and Gaussian block argument. The phase
bound alone gives no lower bound on the error of a passage maximum.

## Uniform characters and a coupling of every prime phase

[PrimePassageSqrtBand](Analysis/PrimePassageSqrtBand.lean) proves
`uniform_character` for any finite set P of primes and all nonzero signed
modes in the box of radius J with J ∑ log p ≤ √(log T). The constant is
independent of the set and the radius. The argument uses the checked
slope-one Selberg density estimate and rational FMZ remainder.

[PrimePhaseJacksonEnergy](Analysis/PrimePhaseJacksonEnergy.lean) bounds the
period-one mean sum of squared geodesic displacements by D/H² and computes
the finite Fourier energy of the mixture. [SquaredAngularCoupling](Analysis/SquaredAngularCoupling.lean)
retains the sampled label through the correction to Haar. Squared distance
on a period-one circle changes by at most the distance moved.

[PrimePassageCubicCoupling](Analysis/PrimePassageCubicCoupling.lean) proves
`cubic_coupling`. For n = ⌊(log log T)^(1/5)⌋ and D = 3n⁴, every sufficiently
large real height admits a coupling of the uniform zero occurrence with
product Haar on the first D primes. The expected sum of squared angular
errors in radians is at most A D exp(−4n/3) for one fixed positive A.
No RH, simplicity, Gaussian approximation or Airy limit is assumed.

## Finite support and Gaussian grid approximation

[FiniteGaussianGridCoupling](Analysis/FiniteGaussianGridCoupling.lean)
bounds the success of a direct path comparison for the empirical
ordinate ensemble. A single label selects a deterministic array, possibly
using the entire target sample. For tolerance r ≥ 0, `gaussian_interval_le`
bounds a centered Gaussian's mass in any closed interval of radius 2r by
b = 4r / √(2πv), for variance v > 0. On a probability space with d jointly
independent, a.e. measurable target increments of this law,
`success_le_mass` bounds the probability of simultaneous error ≤ r by
the sum over labels of min(label mass, b^d). Identical arrays can be
grouped, keeping total occurrence mass. `success_le_card` gives N b^d for
N labels. The measure bounds also hold for outer measure. The estimate
does not provide a KMT coupling or control the law of a passage maximum.

The entropy refinement `success_entropy` gives P(success) ≤
a + (1−a) H/log(1/a) when a = b^d is between zero and one and
the selector fibers are measurable. The lemma `success_le_common_box`
bounds success by the exact Gaussian box probability raised to d when
each possible path has increments bounded by A. This second estimate
is independent of the number of labels.

## Reflection on the same occurrence

[PrimePhaseReflection](Analysis/PrimePhaseReflection.lean) proves `mirror_phase`
without RH. Under RH, `mirror_fixed`, `weighted_phase_sum`, `pathwise_passage`,
`finite_path_max`, `exact_field`, `discrepancy_zero` and `SparseCells.modified_exact`
retain the copy index and common data. `partition_count` and `finite_tilt_ratio`
remove the large-tilt restriction for positive row count at a populated cutoff.
**Conditional research reduction.** `tight_of_line` discharges horizontal
tightness under RH. `SparseCells.joint_of_RH_native_weak` transfers a weak
native Wiener limit to the four-cell diagonal triple.
**Open inputs.** RH is explicit. Supply the scalar KMT coupling and prove the
weak limit of the native product passage laws with the intended Airy law.

## AIR-14 · Two switching times on a common clock

**Established.** [Finite switching comparison](Analysis/PrimeSwitchLocalization.lean) proves `pathScore_sort`, `switchGap_le_deficit` and `localize_switch` for continuous ordered rows. The result is simultaneous over the whole endpoint rectangle and includes tied or near-optimal paths. `switch_shape_identity` retains both squared losses and `switch_shape_lower` proves the quadratic lower bound. `switchGap_of_four_bounds`, `switch_escape_measure_le` and `switchGap_measure_le` reduce escape at any finite set of cuts to one-sided scalar tails, with no independence or measurable optimizer assumption.

**Conditional research reduction in Lean.** [The written prime-row proof](RH/PrimeSwitchLocalization.md) gives a uniform cubic exponential tail for the two physical switches of the three disjoint blocks on one clock. The scalar estimates for this specific array are analytic. **Open in Lean** are the enlarged Fourier comparison with exponentially small error, the KMT and bridge tail at growing levels, the finite Brownian one-point tail and their assembly with row rounding and mark control. An arbitrary separately calibrated triple requires its own comparison. Compact slab convergence alone allows an escaping bump.

## A Tracy–Widom law from one sampled ordinate

**Established.** [Common rounding](Analysis/PrimePassageCommonShift.lean) proves `meshReward_average`, `all_rank_mesh_max` and `prime_mesh_max` for arbitrary positive rank and mesh. A common shift preserves every ordering and tie. The integral of the rounded score equals the continuous score, and the maximum of the integer path sums equals $\sqrt m$ times the interpolated passage. The site convention has the exact entering-column correction `siteReward_eq` and the resulting maximum error is bounded by the rank times the reward bound.

**Established.** [Uniform Fourier comparison](Analysis/ActualPrimeFieldAiryTransfer.lean) chooses its height cutoff independently of the bounded Lipschitz test. [Shrinking ramps](Analysis/PrimePassageUniformRate.lean) give `occurrence_grid_cdf_band` for actual zero copies with multiplicities. The polynomial cutoff $n^4$ suffices for the final rate. This proof does not claim the supplement's exponential distance to Haar.

**Conditional research reduction.** [Gaussian mesh comparison](Analysis/PrimePassageCDFBand.lean) proves `haar_wiener_cubic_band` from a scalar KMT coupling. The exceptional probability is $O(n^{-3})$ and the threshold displacement is $O(n^{-1/3}\log(2n))$. The finite Brownian model is the canonical independent Wiener product. [Uniform soft-edge transfer](Analysis/PrimePassageUniformRate.lean) proves `occurrenceCDF_uniform_rate` and `occurrenceCDF_kolmogorov` with one bound valid for all thresholds. `MovingHermiteEdge.full_line` extends the determinant estimate to the left of a moving cutoff.

**Open in Lean.** The scalar cosine KMT theorem, the Brownian–GUE identity simultaneously for every threshold at sufficiently large ranks, and the quantitative Hermite/Airy inputs remain hypotheses. The latter include convergence of the Fredholm series to a nonnegative monotone Lipschitz function, its upper bound $1/n$ at the cutoff and a uniform $O(n^{-2/3})$ Hermite estimate above that cutoff. The earlier pointwise hypotheses alone do not provide these rates.

**Established.** [Finite spectral estimates](Analysis/GUEHermiteGapDamping.lean) bound the difference of two gap products by their total spectral displacement multiplied by $\exp(1-\min(\sum p_i,\sum q_i))$. The one-sided form keeps the trace of just one spectrum. Eigenvalues equal to one are allowed. With nonnegative eigenvalues and trace at most $M$, the absolute degree-$j$ coefficient is at most $e^{2M}2^{-j}$.

**Conditional research reduction.** [Spectral form](Analysis/PrimePassageSpectralEdge.lean) derives the Airy series, global modulus, left tail and Hermite limit from `EdgeSpectra`. The theorem `occurrenceCDF_of_edgeSpectra` uses that data, scalar KMT and the finite Brownian identity. **Open in Lean.** Construct the finite spectral approximations to the Airy kernel with coefficient convergence, represent the Hermite gap by the paired spectra and prove both weighted spectral displacement estimates. The determinant and CDF consequences are proved separately from those inputs.

**Established.** The identity `gapTerm_one` identifies the degree-one coefficient with the negative trace. Consequently `EdgeSpectra.trace_limit` and `bounded_trace` follow from coefficient convergence, and `toClassicalSoftEdge` recovers the earlier pointwise interface.

**Resolution.** [Score atoms](Analysis/PrimePassageAtomRate.lean) proves `copyCDF_error_floor` unconditionally for any nonempty occurrence sample. Every continuous comparison has error at least $1/(2N(T))$. The theorem `count_mul_cubicRate_atTop` proves $N(T)n^{-1/3}\log(2n)\to\infty$. The cubic upper bound alone cannot supply the strict $1/N(T)$ hypothesis of [the simplicity criterion](Analysis/PrimePassageCDFResolution.lean).

**Conditional research reduction.** Under the same three inputs as `occurrenceCDF_of_edgeSpectra`, `occurrence_atom_rate` bounds the empirical mass of every individual score by $O(n^{-1/3}\log(2n))$ uniformly in its value. This includes collisions of scores at different heights.

[PrimePassageTwoRowMesh.lean](Analysis/PrimePassageTwoRowMesh.lean) proves that two interpolated rows attain their continuous passage maximum at a mesh tick. The two-row cubic array has nine candidate switches. [GUEHermiteSoftEdge.lean](Analysis/GUEHermiteSoftEdge.lean) identifies the labelled Hermite ensemble's lower orthant probability with the finite Gram determinant. At rank two and threshold zero it equals `1/4 - 1/(2π)`.

[PrimePassageTracyWidom.lean](Analysis/PrimePassageTracyWidom.lean) proves `occurrenceCDF_tendsto_airyFredholm` on the cubic schedule. The empirical CDF counts actual zeta occurrences with multiplicity. The statement takes the interpolated strong row coupling, the finite Brownian–GUE origin identity and classical Hermite-to-Airy asymptotics with Fredholm summability as inputs. The stronger paper form, `occurrenceCDF_tendsto_airyFredholm_of_kmt`, accepts the scalar KMT theorem for the cosine reward distribution and a finite independent Brownian row model. Lean deduces the grid and bridge comparisons, followed by the scalar continuity-point transfer. The exact bound `copyCDF_edit_bound` limits the effect of changing finitely many occurrence scores to their fraction of the total count. The [paper draft](RH/PrimePhaseTracyWidom.md) gives the analytic proof and the explicit two-row calibration.

## A fixed zero and its signed contour passage

[FixedZeroContourPassage.lean](Analysis/FixedZeroContourPassage.lean) uses the same prime-cosine rows at a fixed ordinate in both arrays. The raw signed Landau contour and its decoded ordinate phases determine the two common row increments on the strip `(t − u, t]`, where `u = 1/(n+1)`. No horizontal mark enters the definition.

`difference_eq_window` gives the exact finite zero sum. `difference_tendsto_energy` identifies its limit with the sum at the anchored height of the analytic orders times the squared horizontal displacements. `eventually_phase_error_bound` bounds the error after removing the common cosine factor by a constant times `u²`. `eventually_anchor_lower` allows the analytic order as the positive coefficient and has no additive error. On the certified prefix through `1007/50`, `difference_zero_through_certified_height` gives zero for every array size. A height containing at most one distinct zero also gives eventual exact cancellation, irrespective of its order.

`twoSidedDifference` uses the conjugate for a lower-half-plane anchor, so only its absolute ordinate enters either array. `eventually_unit_lower_at_every_zero` gives coefficient one for every nontrivial zero. The threshold in the array index can depend on the anchor. `twoSided_limit`, `twoSided_vanishing_subsequence_iff` and `all_zero_decay_iff_RH` state the full-sequence limit and the local and global decay criteria without an ordinate sign restriction.

**Open.** Prove a vanishing subsequence for every fixed positive-height zero. `vanishing_subsequence_iff` identifies the required condition at one height and `all_anchor_decay_iff_RH` proves the equivalence of the universal claim with RH. The unamplified contour discrepancy tends to zero unconditionally. Its quadratic coefficient remains after scaling.

The GUE/Pareto, Compact Orbit, and Ingham–Selberg tracks describe different data from the same zeta occurrences. This note gives a passage observable for each, shows what happens when they share primes, and constructs successive Airy-sheet increments on disjoint prime blocks. The assertions about the limits below are analytic deductions from the repository's prime-phase comparison and the published Brownian last-passage theorem. [Interactive site](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site) · [Prime-phase comparison and its formalization status](RH/PrimePhasePassageAirySheet.md) · [Dauvergne–Ortmann–Virág, Theorem 1.3 and Definition 1.4](https://arxiv.org/pdf/1812.00309#page=3)

**Finite clock update.** [The grid row recurrence](Analysis/PrimePassageGridRow.lean) maximizes the incoming profile plus a row increment over all legal entry ticks (`gridRow_isGreatest`). This validates one step of the finite Brownian-flow illustration. The path argument is deterministic and applies to any realized row. Continuum and Airy limits require their separate comparisons.

**Shared clock.** [Affine clock identities](Analysis/PrimePassageAffineClock.lean) show that moving every switching time by the same affine clock moves both passage endpoints exactly. Dividing all row heights by the square root of the duration divides the complete maximum by that factor (`passage_on_diffusive_clock`). This pathwise identity can be used alongside the separate Brownian scaling law.

**Conditional field limits.** [All three marginal laws on one sample](Analysis/ActualPrimeFieldAiryTransfer.lean) follow on the cumulative cubic schedule from the existing joint comparison. The theorem `all_three_marginals_of_strong_rows` uses the named strong Haar-to-Brownian row coupling and a compact Brownian field limit. Its coordinate projection reads the actual reflected, orbit or signed observation on the same occurrence. **Open in Lean** for the canonical identification are the strong coupling and the Brownian-to-Airy theorem; the paper-level inputs are KMT and DOV.

**RH equivalence.** [One normalized reflected passage at the origin](Analysis/ReflectedPassageOrigin.lean) is uniformly bounded by √2 for every critical-line occurrence. Given the prime-only hypothesis `ReflectedRowVisibility`, it diverges at every fixed off-line zero of positive height. A uniform upper bound for every zero in the cumulative prefix at cofinal cutoffs is then equivalent to RH (`cofinalReflectedOriginBound_iff_RH_of_visibility`). The passage is raw and divided by √m. No distributional comparison is assumed. **Open for the RH implication** is the cofinal uniform upper bound itself. The visibility input is discharged in ReflectedPassagePrimeRows, giving the unconditional equivalence `cofinalReflectedOriginBound_iff_RH`.

**Analytic notes.** [Origin growth](RH/ReflectedPassageOriginRigidity.md), [one tail threshold](RH/AiryTailAtOneThreshold.md), [a vanishing perturbation of the sampling law](RH/RobustAiryOrigin.md) and [four sparse prime cells](RH/SparsePrimePassageUniformIntegrability.md) distinguish pointwise bounds from conclusions at weak convergence scale. Their tail and uniform integrability estimates for the actual zeta data remain open.

**Four-prime formalization review.** The [dependency ledger](RH/FourPrimeWeakAiryDependencies.md) gives the exact probability laws and records which analytic inputs remain external.

**Two contour widths and the origin mean.** [Exact two-width contour](Analysis/FourPrimeContourMoment.lean) cancels the quadratic term at each fixed ordinate. Its normalized limit is the multiplicity-weighted fourth horizontal moment divided by 32. For either marked four-prime field, the cofinal first-moment bound is equivalent to arbitrarily late nonpositive contour readings at every positive zero ordinate. The [cumulative mean dichotomy](Analysis/SparsePrimeCellMoment.lean) also permits any fixed polynomial envelope on cofinal heights. **Open:** an arithmetic proof of such an envelope or of the sign condition at all ordinates.

**Finite-height upper bound.** [Four-prime contour majorant](Analysis/FourPrimeContourMajorant.lean) bounds the actual reflected mean by an explicit sum over the modified prime array times the mean squared displacement. Summing the quadratic signed-contour coefficients over distinct ordinates through a fixed height gives exactly the multiplicity-weighted numerator. A cofinal polynomial bound on this product suffices for a bounded mean in either marked view. **Open:** control of the product as the sampling height grows.

**Single-column path estimate.** [Column sensitivity](Analysis/PrimePassageColumnSensitivity.lean) gives the signed score difference on each path and the exact sum of all row overlaps in the column. Maximization preserves the bound, including for reversed endpoints. [Four actual replacements](Analysis/SparsePrimeCellPerturbation.lean) specialize it to a compact-uniform error of at most $4n^{-4/3}\exp((4Lh+r_T)|d|)$ with $r_T\to0$. Neither estimate uses a phase-distribution hypothesis on the replacement primes.

**Microscopic tail used by the four-cell comparison.** [Scaled horizontal tightness](Analysis/ActualScaledHorizontalTightness.lean) identifies the strict tail with the uniform occurrence count. The count satisfies an exponential bound under a fixed positive Selberg slope. A bounded microscopic first moment also suffices for tightness. The cumulative and [dyadic](Analysis/SparsePrimeCellDyadic.lean) discrepancy and weak-law transfers now accept tightness itself. **Conditional research reduction.** A proof of tightness for the actual zeros remains an arithmetic dependency. Ford–Zaharescu, Lemma 2 supplies it in the literature.

**Published symmetric density input.** [FordZaharescuFourCellTail.lean](Analysis/FordZaharescuFourCellTail.lean) restates Lemma 2 on its closed symmetric ordinate interval. Its formal implication bounds both sampled event probabilities by one constant times $e^{-u/4}$, simultaneously for every $u\ge0$. The positive-height comparison includes analytic multiplicity.

**Density and general spike growth.** [Near-line dyadic density](Analysis/ActualSimonicSelbergQuarter.lean) combines Simonič's numerical estimate through $0.569$ with the proved total count at $1/2$ and Ingham's estimate above $0.569$. It gives the global quarter slope with the published near-line estimate as its remaining input. [Sublogarithmic amplification](Analysis/HorizontalMarkSublogError.lean) proves vanishing in probability from a deterministic polynomial saving and tightness on the inverse-log-height scale. It permits every nonnegative coefficient $b=o(\log n)$ in the exponent $b\, L|d|$.

**Single-line arithmetic input.** [ActualSingleLineMarkTightness.lean](Analysis/ActualSingleLineMarkTightness.lean) reduces tightness alone to an $O(S)$ bound on the specified mollified zeta second moment at $1/2+1/\log(S^\theta)$ on $(S,2S]$. It uses the proved Littlewood transfer, the total count, dyadic iteration and reflection. The actual mollified moment bound remains to be proved.

**Simultaneous three-field envelope.** [SparsePrimeColumnWeakComparison.lean](Analysis/SparsePrimeColumnWeakComparison.lean) takes the maximum over all three views, retains the prime-rounding remainder and applies the general tightness argument directly with $C=4$ and $a=4/3$.

**Combined four-prime weak law.** [PassageKMTTheoremOne.lean](Analysis/PassageKMTTheoremOne.lean) states the joint cumulative law from the symmetric Ford–Zaharescu count, one scalar KMT coupling, and the Brownian-field realization and compact coupling of DOV. [FourPrimeWeakAiry.lean](Analysis/FourPrimeWeakAiry.lean) gives the finite-mesh and sampling-measure versions. The proof constructs independent row products, identifies their Gaussian grid law and bounds the Brownian bridge error. The cumulative law has one shared sheet in the orbit, reflected and signed coordinates. Both actual sampling measures have vanishing replacement discrepancy under microscopic tightness alone.

**Four-cell cumulative field law.** [The joint theorem](Analysis/SparsePrimeCellWeakLimit.lean) uses orbit, reflected and signed coordinates in that order. It derives their common diagonal limit from the near-line dyadic density estimate, a strong coupling for the original Haar rows and compact convergence in probability of the Brownian field in the Airy coupling. The unmodified zeta-orbit limit is discharged by the existing arithmetic comparison. The unmarked replacement bound is deterministic for every occurrence. The moving-window exponential bound uses the array at the upper window height. **Open in Lean** for identifying the limit without external inputs are the near-line Selberg estimate, existence of the KMT row coupling and the Brownian-to-Airy construction and convergence.

**Haar increments for strong approximation.** [PrimePassageHaarIncrements.lean](Analysis/PrimePassageHaarIncrements.lean) identifies the actual finite array with independent copies of a centered unit-variance circle reward. Its absolute value is bounded by $\sqrt 2$. The second moment follows from the exact second-harmonic identity. The strong coupling itself remains an input.

**Mesh and bridge errors.** [Physical interpolation](Analysis/PrimePassageMeshInterpolation.lean) gives the exact affine walk on each cell and the signed discrepancy from a reference path. A mesh bound and a uniform bridge bound add with constant one, including the right endpoint of $[-1,2]$.

**KMT tail to physical row mean.** [PassageMeshTailMean.lean](Analysis/PassageMeshTailMean.lean) integrates a shifted exponential tail to the explicit mean bound $a+K/\lambda$. It also derives integrability and the $O(\log m/\sqrt m)$ expectation for a row on the physical mesh.

**Brownian grid crossings.** [BrownianFiniteCrossing.lean](Analysis/BrownianFiniteCrossing.lean) partitions a finite grid crossing by its first time, then uses independence of the future increment and the symmetry of its Gaussian law. It gives a one-sided maximum bound with factor two, including a zero-length remaining increment.

**Continuous Brownian bridge error.** [BrownianPassageBridgeTail.lean](Analysis/BrownianPassageBridgeTail.lean) transfers the finite crossing bound to the whole clock using continuity. A fixed Chernoff parameter gives the elementary bound $4e^{1/2-u/2}$ on a standardized cell. Translation and Brownian scaling give the same bound for every physical mesh interval.

**Brownian mesh maximum.** [BrownianMeshBridgeMean.lean](Analysis/BrownianMeshBridgeMean.lean) defines a measurable supremum by a dense clock and derives the standardized mean bound $3+2\log(4k)$ over $k$ Brownian bridges. This step allows dependence between cells.

**Physical bridge budget.** [PhysicalBrownianMeshError.lean](Analysis/PhysicalBrownianMeshError.lean) matches the translated and rescaled Brownian coordinates to the physical clock and derives a common integrable bridge error of mean at most $[2+(3+2\log 12)/\log 2]\log(2+m)/\sqrt m$. The estimate only needs the standard Brownian law of the row.

**Brownian coupling by row number.** [The coupling moment comparison](Analysis/PassageCouplingMoment.lean) derives weak convergence from the compact stretched-exponential error in DOV Theorem 1.3 and the two marginal identities. A different coupling is allowed for each row number. The construction and identification of the canonical Airy law remain external.

**Finite paper couplings.** [SparsePrimeCellPaperCouplings.lean](Analysis/SparsePrimeCellPaperCouplings.lean) uses the original product Haar array, independent standard Brownian motions and a separate Brownian-to-sheet coupling at each row number. The conditional joint limit is assembled from microscopic tightness, mesh and bridge mean errors, matching marginals and the DOV exponential moment on the compact.

**Fixed zero in the sampling laws.** [Exact occurrence fractions](Analysis/CumulativeDyadicOccurrenceAtom.lean) give mass $m_\rho/N(T)$ in each populated cumulative prefix containing the zero, and zero in the dyadic window once its lower edge reaches the ordinate. The positive cumulative mass of that one zero tends to zero.

**Prime rows from the prime number theorem.** [Four rows at fixed fractions](Analysis/ReflectedPassagePrimeRows.lean) of the cubic array approximate phases separated by a quarter turn. At each fixed positive ordinate one entire row eventually has all cosines ≥ 1/2 and log-primes within a bounded additive distance of the first omitted prime (`reflectedRowVisibility_top`). The selection follows from the nth-prime asymptotic. This supplies the visibility input in the origin bound.

**Exact cumulative growth.** [The clipped origin maximum](Analysis/ReflectedPassageGrowth.lean) on every diverging row schedule has log-growth exponent equal to the supremum of all positive-height horizontal displacements (`prefixOriginMax_log_growth`). The normalization is raw passage divided by √(2m), the lower clip is 1, and the denominator is the log of the last included prime. Zero exponent is equivalent to RH. [The strip criterion](Analysis/ReflectedPassageSubpower.lean) identifies exactly the powers of the first omitted prime that can bound the whole prefix cofinally, and gives the fixed-mark log-growth exponent. The upper estimate of zero growth for the actual zeros remains **open**. [The fixed-prefix row trace](Analysis/ReflectedPrimeRowTrace.lean) retains the signed contributions of every positive-height occurrence through H. Its cofinal upper bound, simultaneous over rows for each H, is equivalent to RH by the first exceptional height argument. [The prime contour](Analysis/ReflectedPrimeRowContour.lean) identifies the same real trace using the regularized Landau prefix, including lower cutoff 1. [Analytic bounds](RH/ReflectedRowContour.md) and [the model Airy tail budget](RH/AiryTailAtOneThreshold.md) give further comparisons. The all-height arithmetic upper bound is **open**.

`SimultaneousPrimeRows` aligns all ordinates in a fixed finite prefix along a full row of large primes. `ReflectedRowTraceBounds` and `ReflectedRowTraceGrowth` identify the logarithmic growth exponent of the largest signed trace as the largest horizontal displacement in the prefix. `ReflectedFixedRowContour.fixedReflectedRowContourOne_iff_critical` transfers the local criterion to the inclusive signed contour with lower edge one. An unbounded set of heights suffices for RH. `ReflectedRowContourDiagonal` gives a dyadic table criterion with the zero-frequency count subtracted. `FiniteMarkedPrimePrefix` estimates a finite Dirichlet approximation of the right edge. The signed estimates at unbounded heights remain open.

`PositiveFractionPrimeRows` upgrades simultaneous alignment to a positive fraction of rows for each fixed prefix. `MeanPositiveRowTrace` gives the displacement exponent of the mean of positive row traces. `DyadicPositiveContour` recovers the supremum of horizontal displacement over all nontrivial zeros as the exponent of a single dyadic signed contour statistic. `RegularReflectedRowContour` gives a criterion with ordinary rectangles at regular rational heights. `FiniteReflectedPrimeRowContour` and `FiniteReflectedRowTable` quantify the error from truncating the right edge of each signed contour, uniformly over heights. `FiniteDirichletTaylor`, `ContourLeftMesh`, and `FiniteLandauRectangle` approximate all four edges by finite Dirichlet and Taylor sums evaluated on a finite mesh. `ArithmeticSignedRowTable.allArithmeticDyadicRowTables_iff_RH` replaces the signed contour tests by finite expressions at nested natural cutoffs. The signed inequalities and effective bounds on the four cutoffs remain open. `FiniteReflectedToeplitz` and `PrimeRowToeplitz` characterize criticality of a fixed prefix by positivity of a finite Toeplitz form built from signed harmonic readings, with an exact negative witness for a defective prefix.

`ReflectedXiRowContour` proves the original weighted two-edge identity for the completed ξ function. `EulerCorrectedZeta` and `EulerCorrectedQuotient` estimate the finite Dirichlet approximation with its integral tail and its logarithmic derivative. `EulerRegularRowHeight` detects regular heights by a denominator lower bound on these finite expressions. `XiRowKernelBounds` and `EulerTwoEdgeRowContour` quantify the uniform error of the signed two-edge integrals over prime rows at fixed height and give the [signed Euler criterion](RH/SignedEulerRowCriterion.md). Establishing the resulting one-sided bounds at unbounded regular heights remains open.

## What the ordinary primes certify about individual zeros

For derivative order $k$, retain the ordinary primes $p\le9^k$. The cofinal tangent-radius criterion uses integer Taylor centers $\sigma\ge2$. Six real prime readings give $N(15)=1$. The two-window estimate then puts every zero with $|\gamma|\le451/25$ on the critical line. Since $(451/25)^2+3/4=326.1916$, the critical coefficient bound holds for every integer from 2 to 326. The checked declaration also bounds the literal finite prime sum at every rational radius $0<q<\sigma-1/2$, uniformly in $k$ for that center and radius. [Finite certificate](Analysis/NineFinitePrimeHeightCertificate.lean) · [Ordinary-prime proof](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/prime-tests.html#finite-centers)

The prime criterion at arbitrarily large centers is equivalent to RH. The Airy transfer controls a calibrated field under a sampled-occurrence law. Its convergence alone supplies no bound on a fixed zero's cumulative horizontal charge. [Cofinal equivalence](Analysis/NineFinitePrimeLogarithmicMargin.lean) · [Mellin detector](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/mellin-rigidity.html#vanishing)

## A positive determinant for horizontal Mellin marks

[`MellinMarkedFredholm.lean`](Analysis/MellinMarkedFredholm.lean) uses one row per analytic occurrence, with weight sinh(L(β−1/2)) and phase Lγ. The determinant of the resulting two-dimensional Gram perturbation has an exact doubled-frequency expansion (`phaseGram_det_exact`). A fixed displacement contributes at least t(L|β−1/2|)² at every subsequent height (`actualDet_persistent`). Equal ordinates and opposite reflected amplitudes are allowed. For fixed L,t > 0, RH is equivalent to the determinant coming arbitrarily close to one at arbitrarily large heights (`riemannHypothesis_iff_cofinal_det`).

**Conditional research reduction.** The cofinal upper bound for this unnormalised determinant is open. Its identification with an actual-prime passage observable or Airy Fredholm determinant is also open. The finite determinant and persistence inequality require neither analytic input. Source: user-supplied *Tracy–Widom, Airy/KPZ, and Mellin Rigidity*, §§5–7.

The finite rank-one stress test gives the relative determinant exactly. For background mass b on one axis and mark mass a at angle φ, its ratio equals 1 + a sin²φ + a cos²φ/(1+b). A growing background erases an aligned mark, while an orthogonal mark remains visible at full strength (`relative_det_angle_exact`, `relative_det_angle_tendsto`).

## Consecutive zero occurrences and the sine-Palm gap sequence

`Analysis/ConsecutiveOrdinatePassage.lean` compares a prime field using one ordinate per row with the field using the anchor ordinate in every row. `valid_mean_error_le` bounds the mean compact-uniform discrepancy on valid labels, counting analytic multiplicities. `Analysis/ConsecutiveOrdinateAiryTransfer.lean` transfers a single-anchor limit to chronological rows on the cubic schedule. `Analysis/ConsecutiveOrdinateAiryGaps.lean` uses one-label stability and ergodicity of the rooted gap shift to obtain a product limit on the full two-sided sequence space. Its inputs include centered GUE block convergence, a strong coupling for the Haar rows, Brownian field convergence, and a unit-window Palm representation with ergodic time translation. See [Arias de Reyna–Rodgers, Theorem 2 and Section 4](https://arxiv.org/html/2311.13441v2), [Soshnikov, Theorem 7](https://arxiv.org/abs/math/0002099), and [Dauvergne–Ortmann–Virág, Theorem 1.3](https://arxiv.org/abs/1812.00309).

`centeredGUEBlocks_of_forward` derives all finite centered position laws from the forward `GUESpacings` law and stationarity under a one-point change of root. For each finite list of signed offsets, the proof shifts the label far enough to express every requested position as a difference of forward positions. `UniformLabels.shift_iff` accounts for the two boundary sums on finite samples. `valid_mean_reanchor_le` bounds the one-label field error by $3 n^{1/6}\sqrt{2m}\,H T/M$, using the exact telescoping endpoint span. [Centered gap patches](Analysis/ActualCenteredConsecutiveGapPatch.lean) · [Uniform label laws](Analysis/UniformLabelLimits.lean)

For the finite ordinary time law, `UnitRepresentation.campbell_telescope` gives the signed boundary difference almost everywhere and `integral_campbell_telescope` gives its zero expectation for bounded measurable real tests. `UnitRepresentation.measurePreserving` uses measurable-set indicators to prove stationarity of the rooted positions. The continuous gap map intertwines re-rooting with the shift on all integer labels, so it carries both stationarity and ergodicity to the entire gap sequence. [Campbell proof](Probability/PalmWindowErgodicity.lean) · [Gap map and product theorem](Analysis/ConsecutiveOrdinateAiryGaps.lean)

`consecutive_airy_independent_of_forward_spacings` gives weak convergence on $C(K,\mathbb R)\times\mathbb R^{\mathbb Z}$ and independence of the limiting projections. This is a **conditional research reduction**. **Open in Lean** for the canonical application are the full forward GUE spacing law of actual zeros, the strong Haar-row coupling, compact Brownian-to-Airy convergence, and existence of the ordinary continuum sine law realizing its unit intensity and Fredholm void probabilities on ordered configurations. The construction below supplies its Palm law and unit-shift ergodicity from that realization. [Joint theorem](Analysis/ConsecutiveOrdinateAiryGaps.lean) · [Arias de Reyna and Rodgers, Theorems 2 and 26](https://arxiv.org/html/2311.13441v2)

For the unit-intensity sine process, enumerate $x_0\le0<x_1$ on the simple, locally finite, bi-infinite configurations. The ordinary root is $r(\xi)_k=x_k-x_0$ and the window count is $c=\xi((0,1])$. For $m\ge1$ and $t>0$, the event $x_m\le t$ is $\{\xi((0,t])\ge m\}$. For $m\ge0$ and $t\le0$, the event $x_{-m}>t$ is $\{\xi((t,0])\ge m+1\}$. These count tests give measurable coordinates and hence a measurable root, including configurations with a point at zero. Unit translation relabels $x_k$ as $x_{c+k}-1$. Definition 19, with intensity one, identifies the Campbell sum over the points in $(0,1]$ with the full rooted position law. Soshnikov's mixing theorem supplies ordinary unit-translation ergodicity in the literature. [Arias de Reyna and Rodgers, Proposition 6, Definition 19, Proposition 21 and §5.1](https://arxiv.org/html/2311.13441v2) · [Last and Penrose, Theorem 9.1 and Lemma 9.2](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf) · [Soshnikov, Theorem 7](https://arxiv.org/abs/math/0002099)

The ordered configuration model constructs the Campbell measure by summing restricted pushforwards. Its mass is the expected count in $(0,1]$. The two-window Fredholm series factors as the separation grows, by sine-kernel decay, the unit determinant bound and summable factorial majorants. Bounded-window void events generate the ordered-position σ-algebra. The two-window formula therefore gives mixing on all measurable events and ergodicity under ordinary unit translation. [Ordered Palm positions](Probability/OrderedPalmPositions.lean) · [Fredholm factorization](Analysis/SineWindowClustering.lean) · [Void events and ergodicity](Probability/SinePalmWindowLaw.lean)

`consecutive_airy_independent_of_sine_realization` uses the uniquely determined ordinary law and its Campbell Palm positions. It assumes `SineProcessExists`, full forward GUE for the actual unfolded ordinates, strong Haar-row coupling, and Brownian-to-Airy convergence. In Lean, `SineProcessExists` asks for a probability on two-sided ordered configurations with unit expected count and the exact one- and separated two-window sine Fredholm formulas. With Fourier convention $e^{-2\pi i x\xi}$, the sine operator projects onto frequencies in $[-1/2,1/2]$. For a bounded Borel window $B$, restricting the Fourier transform to $B\times[-1/2,1/2]$ gives Hilbert–Schmidt norm squared $|B|$. Its positive compression therefore has trace $|B|$. Soshnikov’s Theorem 3 gives the ordinary continuum process and Theorem 2 gives the required window formulas by setting the count-generating variables to zero. The explicit probability and the remaining continuum identification in Lean are described below. [Specialized product theorem](Analysis/ConsecutiveOrdinateAiryGaps.lean) · [Soshnikov, Theorems 2, 3 and 7](https://arxiv.org/pdf/math/0002099)

### A witness from the sine projection

For a bounded box $B$, put $K_B=1_B K1_B$ on $L^2(B)$, with $K(x,y)=\sin(\pi(x-y))/(\pi(x-y))$ and $K(x,x)=1$. The positive compression has trace $|B|$. Its norm is strictly less than one. A unit eigenvector with eigenvalue one would extend by zero to a band-limited function supported in $B$. Such a function has an entire representative and vanishes outside $B$, hence is zero. Compactness of the compression then excludes norm one.

Set $L_B=K_B(I-K_B)^{-1}$ and $D_B=\det(I-K_B)$. The law of the unordered points of $B$ has $k$-particle density $D_B\det[L_B(x_i,x_j)]/k!$ on $B^k$, before forgetting the tuple order. It is nonnegative and its masses sum to $D_B\det(I+L_B)=1$. Equivalently its Janossy density before the $1/k!$ factor is

$$
j_{B,k}(x)=\sum_{r\ge0}\frac{(-1)^r}{r!}\int_{B^r}\det[K(z_i,z_j)]_{i,j=1}^{k+r}\,dy,\quad z=(x,y).
$$

Restricting a larger box to $B$ integrates this density over its surplus particles. The binomial expansion cancels the contributions from the larger box outside $B$ and returns $j_{B,k}$. Absolute convergence follows from the unit determinant bound. This gives compatible laws over $[-m,m]$, hence a probability $\Pi$ on locally finite configurations. Absolute continuity of the box laws gives simplicity. For an interval $I$, the void probability is at most $\exp(-\operatorname{tr}K_I)=e^{-|I|}$. Applying this to both tails implies unboundedness on both sides almost surely. [Soshnikov, Theorems 2–3 and (1.35)–(1.39)](https://arxiv.org/pdf/math/0002099)

Let $P=\operatorname{enumerate}_*\Pi$, with $X_0\le0<X_1$. Then the single-window void probability is $\det(I-K_W)$. For large $n$ the joint void probability on $U,V+n$ is $\det(I-K_{U\cup(V+n)})$. Separating the integration variables in the latter Fredholm series gives the repository's factorial weights $(-1)^{r+s}/(r!s!)$ and its mixed sine determinants. The one-particle density gives $\mathbb E_P\#(0,1]=1$. [Ordered coordinates, Proposition 6](https://arxiv.org/html/2311.13441v2)

The explicit probability `Janossy.positionLaw` decodes rational comparisons of the integer-labelled positions. The signed Janossy density satisfies pointwise restriction for every decomposition of a bounded Borel window into an interior and a disjoint shell. The proof writes the alternating series as the exponential of negative insertion and integrates the shell by positive insertion. The two shell operators cancel. Taking the interior empty gives total mass one. The same calculation with $r$ insertions gives all single-window binomial count moments in `countMass_binomial`. Repeated inserted coordinates have zero density. [Finite-volume identities](Probability/SineJanossyFiniteVolume.lean) · [Insertion operators](Probability/JanossyInsertion.lean)

The local analytic input in Lean is `ResolventFormula W`, consisting of a convergent determinant product and the positive-semidefinite kernel minor formula for the signed series. Its `density_nonnegative` theorem gives almost-everywhere nonnegativity in each sector. Soshnikov’s Theorem 3 establishes existence for the locally trace-class positive contraction, and (1.36)–(1.39) identify the finite-window densities. The Lean development leaves that operator-theoretic identification explicit. [Soshnikov, Theorem 3 and §1](https://arxiv.org/pdf/math/0002099) · [Local spectral hypotheses](Probability/SineJanossyFiniteVolume.lean)

A bounded box carrying these local spectral data defines a probability on finite configurations with a deterministic exterior. Its interior void probabilities equal the signed sine series. `finite_prefix_law` realizes all prefix events through any fixed stage from a single box, and `prefixWeight_split` gives the exact sum of the two extension masses. `trajectory_hasPrefixWeights_of_resolvent` identifies every cylinder probability of the raw infinite bit trajectory using only the local resolvent formulas. [Bounded-window laws and rational cuts](Probability/SineJanossyPrefix.lean)

`hasPrefixWeights_of_single_void` proves every rational-cut identity from the single-window void probabilities. It identifies a signed functional on measurable events from its values on the generating avoidance events, then uses finite counts to recover the anchored coordinates. Thus `positionLaw_eq_of_single_void` identifies any ordinary ordered realization with the explicit trajectory. For an unlabelled continuum law, `SineCountMoments` alone also suffices. [Prefix probabilities](Probability/SineJanossyPrefix.lean) · [Enumeration and transport](Probability/OrderedPointSetLaw.lean) · [Count-moment realization](Probability/SineCountMomentRealization.lean)

For a window of length $R$, `SineCountMoments.window_variance` gives mean $R$ and variance at most $R$. The generic count inequality is $\Pr(N_R\le k)\le R/(R-k)^2$ for $R>k$. Summability at $R=2^n$ gives almost-sure divergence of both sequences of counts. The support theorem applies to a raw locally finite set on any probability space and deduces unboundedness in both directions. [Count variance and dyadic support](Probability/SineCountSupport.lean)

`consecutive_airy_independent_of_janossy_positions` now assumes only `SineProcessExists` on the continuum side. It retains full forward GUE for the unfolded ordinates, the strong Haar-row coupling, and Brownian-to-Airy convergence. Its conclusion is joint convergence to the product with the two-sided Campbell Palm gap law and independence of the limiting factors. Constructing an inhabitant of `SineProcessExists` in Lean from local operator data remains open. [Specialized product limit](Analysis/ConsecutiveOrdinateAiryGaps.lean)

## The observations and their probability spaces

Draw a label uniformly from the nontrivial zeros with $0<\gamma\le T$, counting analytic multiplicity. Set $\rho=\tfrac12+d+i\gamma$, $L=\log T$, $u_p=\log p$, and $z_p=e^{i\gamma u_p}$. The three maps are evaluated on this random label. Its prime-phase pushforward can be compared to product Haar on a growing finite prime torus. The comparison runs in this direction. A reverse map sampling the true zero cloud from independent Haar coordinates would need its own construction.

| Track | Configuration and native quantity | Real step used here, at prime $p$ | Calibration and evidence |
|---|---|---|---|
| GUE/Pareto | Each projected height, with its copies, supplies the row $k\mapsto\cos(\gamma\log k)$. The reflected complex row retains the horizontal amplitude. Native questions concern ties, unfolded gaps, and Pareto reconstruction. | $X^{P}_p=\sqrt2\cosh(d u_p)\Re z_p$. For the projected row, set the amplitude to one. | In $L^2(w)$, $w=P$ or $Q$, recover $f(p)$ as $w(p)^{-1}\int\mathbf1_{\{p\}}f\,dw$. This cancels the atomic weight before forming unit-variance reference steps. The exact projected steps equal the Compact Orbit steps. |
| Compact Orbit | The occurrence gives one point $(z_p)_p$ of the prime torus. Product Haar supplies independent unit-circle coordinates for comparison. | $X^{O}_p=\sqrt2\Re z_p$. | Use disjoint primes for different cells, a growing-box character estimate at the chosen height, product Fejér approximation, a strong row coupling to independent Brownian motions and compact-uniform Brownian passage convergence. |
| Ingham–Selberg | Keep the signed mark $Ld$ and the ordinate. Thresholds of the mark give one-sided density counts. Prime explicit-formula tests use $p^{\rho-1/2}$. | $X^{I}_p=\sqrt2\Re(p^{\rho-1/2})=\sqrt2 e^{d u_p}\Re z_p$. | Keep the sign on the sampled label. Selberg's uniform density tail controls the mark before the nonlinear path maximum. Reflection averages the two amplitudes to $\cosh(d u_p)$ on linear tests. |

Here $P(k)=1/[k(k+1)]$ and $Q(k)=1/[\zeta(2)k^2]$ for positive integers $k$. These are laws on the integer coordinate index. Product Haar is a law on the phases. In particular the variance-one comparison for $\sqrt2\Re z_p$ uses a uniform circle angle. [GUE/Pareto](https://gue-pareto-ordinates.dreamymeter1.chatgpt.site) · [Compact Orbit](https://riemann-compact-orbit.dreamymeter1.chatgpt.site/proofs/gaussian-kpz.html) · [Ingham–Selberg](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site) · [Reflected Pareto transport](RH/ParetoReflectedTransport.lean) · [Actual marked torus law](Analysis/ActualPrimeTorusMarkedLaw.lean)

## One endpoint convention

For sufficiently large $T$, take $n=\lfloor(\log L)^{1/5}\rfloor$, $m=n^3$, $D=3nm$, and $J=n^4$. Assign $D$ primes in fixed row-major order to $n$ rows on $[-1,2]$, with $3m$ steps per row. Give the rows increment $X_p/\sqrt m$ over each interval of length $1/m$ and interpolate linearly. For continuous rows $W$, let

$$
P_n(W;a,b)=\max_{a=t_0\le\cdots\le t_n=b}
  \sum_{j=1}^n\big[W_{n+1-j}(t_j)-W_{n+1-j}(t_{j-1})\big].
$$

On each fixed compact $K\subset\mathbb R^2$, eventually $a=2xn^{-1/3}$ and $b=1+2yn^{-1/3}$ belong to $[-1,2]$ and $a<b$ throughout $K$. For each track form its **parabolic** field

$$
S_T(x,y)=n^{1/6}\{P_n(W;a,b)-2\sqrt n-2(y-x)n^{1/6}\}.
$$

Its reference limit is the unit-time Airy sheet $S$ of Dauvergne–Ortmann–Virág. $S(0,0)$ has distribution function $F_2$. The soft-edge Fredholm determinant describes this one evaluation. The sheet requires convergence as a function of both endpoints. [Row and mesh schedules](Analysis/PrimePhasePassageSchedules.lean) · [Prime-block Hermitian soft edge](RH/PrimeOrbitGUEExplicitHeight.md) · [Tracy–Widom](https://arxiv.org/abs/hep-th/9211141)

## Finite stability and the common-prime limit

**Lean declaration.** `RiemannResearch.Analysis.PrimePhasePassage.passage_stability_of_increment_bound` says that if each row-difference increment on $[u,z]\subset[a,b]$ has absolute value at most $\varepsilon(z-u)$, then

$$
|P_n(W;a,b)-P_n(V;a,b)|\le \varepsilon(b-a).
$$

For the same partition, the signed difference is exactly the sum of the row-difference increments; the occupied time intervals partition $[a,b]$. Comparing the two maximizing partitions gives the inequality. For piecewise-linear rows built on the same mesh, one can take $\varepsilon=\sqrt m\,\max_p|X_p-X'_p|$. The bound depends only on the step discrepancy and the elapsed time. [Finite passage theorem](Analysis/PrimePhaseDirectedPassage.lean) · [Full-project verification](https://app.buildbuddy.io/invocation/7f8b2ad6-ef06-4b51-b730-ed7629898e24)

Use the same primes and label for all three tracks. Put $H=\max_p\log p$ and $B=n^{1/6}\sqrt m$. For both perturbed steps,

$$
\max_p|X_p^{I}-X_p^{O}|\le\sqrt2(e^{|d|H}-1),\qquad
\max_p|X_p^{P}-X_p^{O}|\le\sqrt2(\cosh(|d|H)-1).
$$

Reflection, $N(T)\asymp T L$, and Selberg's uniform bound give $\Pr(L|d|>v)\ll e^{-v/4}$ for $0\le v\le L/2$. Bertrand's bound gives $H=O(D)$ even if the first $3D$ primes are used. Thus $BH/L\to0$ on the displayed schedule. To see the probabilistic conclusion, first restrict to $L|d|\le M$, apply the two inequalities with $MH/L$, then send $M\to\infty$. The maximum difference of the rescaled fields on $K$ goes to zero in probability since $b-a\le3$. Consequently in $C(K)^3$,

$$
(S_T^{P},S_T^{O},S_T^{I})\ \Longrightarrow\ (S,S,S).
$$

The three entries on the right are **the same realization**. Pointwise minima and maxima of the three normalized fields therefore also converge to this sheet. The argument controls typical labels at this mesh. It is compatible with exceptional off-line occurrences at fixed heights. [Ford–Zaharescu, Lemmas 1 and 2](https://ford126.web.illinois.edu/wwwpapers/fz.pdf#page=7) · [Reference field comparison](RH/PrimePhasePassageAirySheet.md)

[SharedPrimeArrayBounds](Analysis/SharedPrimeArrayBounds.lean) proves the step and field bounds and now gives `exceptional_fraction_ingham` and `mean_square_discrepancy_tendsto`. At the explicit cutoff $3\log L/L$, the exceptional fraction is $O(L^{-2})$ and the squared compact discrepancy of the triple from the orbit diagonal converges to zero in the actual occurrence average. [Mean-square proof and reflected rate](RH/ActualPrimePassageTransfer.md) · [Ingham–Selberg in the atlas](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/ingham-selberg)

[PrimePassageCellSensitivity](Analysis/PrimePassageCellSensitivity.lean) identifies the actual mesh and bounds each compact field by the sum of the individual cell changes. [PrimePassageTorusField](Analysis/PrimePassageTorusField.lean) gives the same observable on the growing torus, with its exact row-major prime indexing. [PrimePassageFejerMoment](Analysis/PrimePassageFejerMoment.lean) proves the normalized first-chord-moment estimate. [PrimePhaseTensorFejer](Analysis/PrimePhaseTensorFejer.lean) constructs the tensor convolution and bounds the empirical versus Haar comparison. [PrimePassageFieldLaws](Analysis/PrimePassageFieldLaws.lean) identifies the torus discrepancy with the actual field expectation difference.

[PassageRowCoupling](Analysis/PassageRowCoupling.lean) proves the row-level stability and integrated test bound. [PrimeCubicRowTransfer](Analysis/PrimeCubicRowTransfer.lean) packages the strong-coupling input on the cubic mesh. [PrimeOrbitMarginalTransfer](Analysis/PrimeOrbitMarginalTransfer.lean) reduces the three-view minimum to field-only comparison errors. [ActualPrimeFieldAiryTransfer](Analysis/ActualPrimeFieldAiryTransfer.lean) proves the comparison between the actual orbit field and its Haar law, and uses the interpolated strong row coupling and the Brownian compact limit to obtain the orbit marginal, joint diagonal and minimum. The KMT coupling construction and DOV identification of the Airy sheet are published analytic inputs. [Field marginal proof](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/orbit-limit)

[Actual zero recovery](https://prime-zero-airy-atlas.dreamymeter1.chatgpt.site/recovery) records the ambient Pareto reconstruction and the legal first-atom obstruction. [ParetoMacroscopicResidual](RH/ParetoMacroscopicResidual.lean) proves `rh_iff_cofinal_quarter_block_upper`, a one-sided cofinal criterion on two disjoint quarter-height bands. The arithmetic upper bound on this legal residual remains open.

[The dyadic rank coupling](Analysis/DyadicRankCoupling.md) concerns generic fixed-dimensional scales. [DyadicJointBinTransport](Analysis/DyadicJointBinTransport.lean) proves the rank, upward-cost and all-real Fourier budgets. [DyadicRankMixture](Analysis/DyadicRankMixture.lean) gives exact independent-height mixture marginals. [DyadicAngularCoupling](Analysis/DyadicAngularCoupling.lean) gives zero-cost common mass and an explicit plan for the remainders. [DyadicAngularSmoothingGlue](Analysis/DyadicAngularSmoothingGlue.lean) lifts this plan through a smoothing of the original marked source and bounds its excess by the smoothing cost plus $d/4$ times the density's $L^1$ discrepancy. The dyadic excess and the signed-law endpoint have different quantifiers.

The [normalized squared Fejér packet](Analysis/PrimePassageJacksonMoment.lean) and its [product kernel](Analysis/PrimePhaseTensorJackson.lean) give an angular first moment at most $d/H$ and Fourier support of coordinate radius $2(H-1)$. [DyadicMarkedAtomSmoothing](Analysis/DyadicMarkedAtomSmoothing.lean) supplies the finite marked angular plan. [DyadicBinSmoothing](Analysis/DyadicBinSmoothing.lean) and [DyadicRangeBinDiscrepancy](Analysis/DyadicRangeBinDiscrepancy.lean) control its weighted residual in the actual coordinates. [DyadicJointPrimalAssembly](Analysis/DyadicJointPrimalAssembly.lean) joins these plans to rank intervals. [ActualDyadicMetricEndpoint](Analysis/ActualDyadicMetricEndpoint.lean) proves `ae_actual_primal_excess_bound`, `ae_actual_wasserstein_excess_bound` and `actual_metricJointLaw` for every fixed dimension and almost every scale vector, uniformly at all sufficiently large real heights for that vector. Prescribed prime logarithms have a positive additional lower constant. The signed endpoint asks a different question.

## Disjoint primes give independent slabs in the limit

Use the first $3D$ primes in three disjoint consecutive blocks, one $n$ by $3m$ array for each track, still evaluated on one occurrence. The preceding estimates remove the marked amplitudes from the first and third arrays jointly. To compare the resulting **joint** fields to Haar, use a bounded 1-Lipschitz test on $C(K_1)\times C(K_2)\times C(K_3)$ with the sum metric. Changing one angle moves just one field by at most $\sqrt2\,n^{1/6}/\sqrt m$ times the circle distance: its coefficient in any path score is its fractional overlap with that cell. Product Fejér smoothing and the uniform rational character bound give a difference of expectations bounded by

$$
C\,3D\,\frac{n^{1/6}}{\sqrt m}\frac{\log(2+J)}{J}
    + C\,\frac{(2J+1)^{3D}}{L}.
$$

Indeed $J\sum_{p\le p_{3D}}\log p=O(JD^2)\le\sqrt L$ eventually. The first term is $O(n^{-4/3}\log n)$, and $3D\log(2J+1)=O(n^4\log n)=o(\log L)$. Under product Haar the three disjoint arrays are independent. Each Haar field admits the Brownian-row coupling with edge error $O(n^{7/6}\log(2+m)/\sqrt m)=o(1)$. The Brownian passage theorem now gives **joint convergence to three independent unit sheets** on arbitrary fixed compact endpoint sets. The joint growing-box estimate supplies asymptotic independence for a zero sample. [Growing Fourier boxes and row coupling](RH/PrimePhasePassageAirySheet.md) · [Brownian passage convergence](https://arxiv.org/pdf/1812.00309#page=3)

For three positive slab durations $\Delta_i$ set $A_{i,T}(x,y)=\Delta_i^{1/3}S_{i,T}(x/\Delta_i^{2/3},y/\Delta_i^{2/3})$. Use these in order. For fixed $R$ define

$$
H_{T,R}(x,y)=\max_{|u|,|v|\le R}
  \{A_{1,T}(x,u)+A_{2,T}(u,v)+A_{3,T}(v,y)\}.
$$

At fixed $R$ this is a continuous map of the three fields, with output error at most the sum of their uniform errors on the required compact sets. Therefore $H_{T,R}$ converges there to the same composition of independent restricted Airy slabs. Realize those slabs as consecutive increments of one directed landscape. As integer $R\uparrow\infty$, the restricted maxima increase pointwise to the duration-$\sum_i\Delta_i$ landscape kernel by metric composition. On any compact outer endpoint set the restricted maxima and the limit are continuous. Dini's theorem gives uniform convergence there almost surely. This proves the **iterated** limit in law (first $T$, then $R$). A deterministic sufficiently slow diagonal $R(T)\uparrow\infty$ also exists on each fixed compact by diagonalization. A particular rate or full finite-height unrestricted optimization needs an optimizer-confinement estimate or an equivalent uniform tail bound. [Dauvergne–Ortmann–Virág, Proposition 9.2 and Definition 1.4](https://arxiv.org/pdf/1812.00309#page=47)

For the designed three-block observable, putting all rows on one physical clock gives convergence over every feasible interface in a single height limit. The exact finite concatenation and Brownian scaling are proved in the [single-limit common-clock note](RH/ThreeBlockPrimePassage.md).

## The categorical interpretation

Use measurable maps and pushforward laws for the observations. A joint law or coupling is additional data. For directed passage on finite interface grids, use a separate category whose objects are spatial state sets at each time and whose morphisms are reward matrices valued in $\mathbb R\cup\{-\infty\}$. Composition is $(A\star B)(x,y)=\max_z[A(x,z)+B(z,y)]$. The identity is zero on the diagonal and $-\infty$ off it. Associativity follows by maximizing over both intermediate indices. Consistent spatial relabeling and a common positive reward scale preserve the rule. An endpoint correction $A_{st}\mapsto aA_{st}+\phi_t(y)-\phi_s(x)$ is compatible because its intermediate potentials cancel. In the stationary Airy convention, restore the parabolic penalty $-(x-y)^2/\Delta$ in each slab before composing.

With costs $C_i=-A_i$, minimize $C_1(x,u)+C_2(u,v)+C_3(v,y)$ over the **two interface locations**. If the three fields are independent observations of the same interval, their pointwise minimum instead has origin CDF $1-(1-F_2)^3$. A same-interval envelope is valid for the common-prime construction by joint diagonal convergence. A serial composition is valid for the disjoint-prime construction by its joint product limit and the interface argument.

## What would identify a native zeta sheet?

| Track | What the constructed observable establishes | Additional requirement for a native claim |
|---|---|---|
| GUE/Pareto | Prime coordinates give a calibrated two-endpoint field. The separate prime-block Hermitian matrix has an $F_2$ edge law. | Specify an endpoint-indexed observable of the ordered zero spectrum or matrix process. Prove joint passage or forward and reversed multilayer line-ensemble convergence on compacts, including the multiplicity convention, centering, and spatial scaling. |
| Compact Orbit | The analytic prime-row construction converges on every compact endpoint set. The repository's Lean comparison theorem has explicit analytic inputs. | For a sheet made from chronological gaps, control the law of several labels on the growing path array. For full Lean verification of the prime-row limit, supply the composite Fejér, Haar–Brownian coupling, Brownian product comparison, and compact-uniform Airy-limit inputs. |
| Ingham–Selberg | In the occurrence law the marked prime steps can be compared to the unmarked field at the declared edge scale. | For a field built from the actual dyadic detector, threshold counts, or conditioned strip windows, define its rows and prove a joint functional approximation at the edge scale. The strong moving-endpoint estimate $N_+(1/2+1/(2L),T)=o(T/e)$ for positive ordinates remains open. |

For example, on an interval containing the endpoint domain, a coupling to independent standard Brownian rows with $n^{1/6}\sum_{j\le n}\|W_{j,T}-B_j\|_\infty=o_P(1)$ suffices for the Brownian transfer after the declared calibration. This is a sufficient criterion. A multilayer line-ensemble method has different hypotheses. RH, global simplicity, and a microscopic Airy law for the actual zero gaps remain open. [General last-passage convergence criteria, Dauvergne–Virág](https://arxiv.org/abs/2104.08210) · [Ingham–Selberg dyadic endpoint](https://ingham-selberg-endpoints.dreamymeter1.chatgpt.site/#dyadic-endpoint)
