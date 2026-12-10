# Mellin sine kernels, prime words and the zeros

The declarations below follow the 27 November 2026 Mellin / prime-orbit handoff. The physical counting convention includes every analytic occurrence. The pair test has a strict lower gap endpoint and retains the full height normalization $D_T=T\log T/(2\pi)$.

## Sparse Pareto Mellin selection and window counts

The conductor-two mode is retained. Each later index is the least sufficiently separated conductor index with the prescribed local mass bound. The selected orthonormal modes give an orthogonal projection. Its bounded-window compression is a norm-convergent sum of positive rank-one operators. The pointwise kernel uses the actual mode representatives on a conull set. [Sparse operator](RH/SparseParetoMellin.lean)

The jointly measurable sparse kernel represents the compression on the restricted $L^2$ space. Each section times an $L^2$ input is integrable. For every bounded window and every truncation rank $N$, the nuclear norm of the discarded operator equals the sum of its omitted column masses, equivalently the integral of the omitted squared modes. At rank zero it equals the integral of the kernel diagonal. The previous $2^{1-N}$ bound applies when the window lies in $[-N,N]$. The reverse norm inequality follows by testing arbitrary nuclear decompositions against finite-dimensional traces. [Window compression and exact tail](RH/SparseParetoWindowCompression.lean) · [Positive rank-one series](Analysis/HilbertNuclearPositiveSeries.lean)

The finite selected laws have the counting determinant of the local Gram matrix. Their window count generating functions converge to an absolutely convergent scalar series of finite principal Gram minors, with a quantitative bound on the omitted tail. [Sparse Fredholm series](RH/SparseParetoMellinFredholm.lean)

**Open formalization.** Identify the scalar series with the operator Fredholm determinant and construct the infinite configuration probability law from compatible restrictions. **Open arithmetic comparison.** Transfer a specified observable to the actual zeta zero occurrences.

## Envelope-free arithmetic cores

With reference measure $d\nu=|\zeta(1/2+it)/(1/2+it)|^2\,dt/(2\pi)$, multiplication by the envelope is unitary. The weighted core kernel acts by integration on the restricted $L^2$ space. For every bounded measurable window and every $N$, `core_tail_traceNorm_integral` identifies the nuclear norm of the omitted projection terms with their integrated squared cores. `coreMinor_eq` and `coreFredholm_eq` preserve every Gram minor and the entire scalar determinant series, including the finite-count PGF limit and its error bound. [Weighted core operator](RH/SparseParetoArithmeticCore.lean)

`correlationMeasures` proves equality of the two determinant-density measures on every finite tuple space. `recover_prime_column` recovers the prime phase from a labeled raw symbol at every real height. The squared error in projecting that symbol is the finite sum of its omitted squared coordinates (`rawCoreVector_defect`). The initial conductor gap gives a strictly positive defect for conductor three (`conductorThreeDefect`). [Correlation measures](RH/SparseParetoCoreCorrelations.lean) · [Coordinate defects](RH/SparseParetoCoreCoordinates.lean)

The published least-eligible selector satisfies `selected_conductor_bound`: its conductor is at most $4096\,4^k$. Cauchy estimates and a fixed-degree polynomial sampling estimate on the real interval $[1,2]$ give `local_square_majorant` and `compactSquare`. Thus `canonical_ordinate`, `coreKernel_continuous_uniform`, and `global_kernel_factor` hold at every pair of real heights, including actual zero ordinates. The core diagonal is strictly positive (`core_diagonal_strict`). [Conductor and Taylor bounds](RH/SparseParetoCoreEvaluation.lean) · [Polynomial sampling](RH/SparseParetoCoreSampling.lean) · [All-ordinate kernel](RH/SparseParetoCoreLimits.lean)

The labeled raw symbols recover `PrimeOrdinatePhaseGram.gram` by `primeGram_from_raw`. `prime_two_from_selected` gives the surviving conductor-two decoder. For prime three the squared projection defect equals the Schur complement, and decoding the projected symbol has error at least $1-\sqrt{2/3}$ at every real height (`conductorThree_schur`, `three_phase_gap`). `countable_coordinate_null` gives zero factorial mass to any prescribed countable set in one coordinate. Pointwise evaluation imposes no particle at a prescribed ordinate. The abstract trace-class determinant identification, infinite DPP existence/uniqueness, and the sharper Markov-inequality polynomial rate have paper proofs.

## Positive occupations and exact native passage

The actual window trace and squared leakage split in `compression_defect_trace`. The finite weighted Mellin law has an unconditional sampling construction, PGF and trace variance. Under a continuum factorial-moment provider, a uniform occupation cap excludes the sine count law at length $4/(1-c)^2$. For the harmonic schedule the variance is at least the mean minus $\pi^2/6$. Nested count covariance convergence forces the intensity carried by occupations below every fixed threshold $t<1$ to vanish on each fixed unfolded window. The general infinite-volume probability provider is open in Lean. [Proof and formal scope](MELLIN_OCCUPATION_COUNT_VARIANCE.md)


**Verification of this update.** The initial 26-module positive-occupation/core package passed the full project and integrated build and was committed and pushed at [7b0b359a1accd8ee09a9d62176001b32aba67cdd](https://github.com/Cnoack3/RiemannResearch/commit/7b0b359a1accd8ee09a9d62176001b32aba67cdd). [Integrated BuildBuddy receipt](https://app.buildbuddy.io/invocation/e6f1ffac-12f7-48da-8353-1247c6523cbc).

**Follow-through verification:** The three follow-through modules `PositiveOccupationResolvent`, `MellinOccupationResolvent`, and `ParetoCoreBrownianGridTransfer` passed their [targeted check](https://app.buildbuddy.io/invocation/c3f2b626-0e8d-4aa5-8034-84443f02d11d) with exit code zero and no warnings. This is a module-check receipt, not a full-project or published-checkpoint receipt; the initial 26-module checkpoint above is separate evidence.

**Capacity and defect verification:** The `MellinCapacityResolvent` and `PositiveCompressionDefect` package passed its [targeted check](https://app.buildbuddy.io/invocation/6278e6b6-3b55-4b08-908f-be506d848dfe) with exit code zero and no warnings. This is module verification, not a full-project or published-checkpoint receipt.

**Fixed-occupation limit verification:** The fixed-occupation limit module passed its [targeted check](https://app.buildbuddy.io/invocation/4b58b482-e276-4c3e-8b88-1002ba62d8b4) with exit code zero and no warnings. This is a module receipt; the final publication checkpoint records whole-project validation separately.

Strictly positive occupations retain every conductor-ordered legal mode. The weighted constant deficit is exactly the original residual energy plus the occupation loss. Unit prefixes recover the original constant capacity as their cutoff grows; saturation at one remains the RH input. The actual angular-frequency operator is a bounded positive contraction. Its explicit kernel represents each locally nuclear compression almost everywhere, and the discarded nuclear norm equals the omitted weighted mode mass. [Occupation operators](Analysis/PositiveOccupationOperator.lean) · [Actual kernel and compression](RH/MellinOccupationKernel.lean) · [Constant-capacity identity](RH/MellinPositiveOccupations.lean)

Harmonic occupations have infinite global extended nuclear norm and finite local trace, with exact tail bound $\mu(B)[4\log(N+2)+260]/(N+1)$. A complete unit head followed by the positive budget tail has diagonal at most $4\log(N+1)+258$. Both the fixed harmonic operator and the native growing-prefix budget operator have compression nuclear norm tending to zero on every fixed GUE-scale affine interval, uniformly in the choice of moving center. The native prefix still covers every prime cell. [Harmonic tail](RH/MellinHarmonicTail.lean) · [Global trace](RH/MellinHarmonicGlobalTrace.lean) · [Native cutoff](Analysis/ParetoCoreNativeBudget.lean) · [Actual affine windows](RH/MellinOccupationUnfolding.lean)

Finite labeled cores recover each native prime phase and cosine reward at every real ordinate. The same rows, passage fields, occurrence laws, and three horizontal-mark tracks are therefore recovered exactly. The unit-prefix squared reward-reconstruction error is at most $2\log p$ times the squared core-coordinate error. Brownian and Airy transfer retain the explicit strong-row coupling, comparison-law limit, and joint-comparison hypotheses. The common cofinal reflected-origin upper bound is equivalent to RH and remains open. Equality of occupation operators is equivalent to equality of their weights, although all positive weights recover the same native fields. [Exact recovery](RH/ParetoCorePrimeRecovery.lean) · [Recovery cost](RH/ParetoCoreRecoveryCost.lean) · [Conditional field transfer](Analysis/ParetoCoreAiryTransfer.lean) · [Reflected-origin RH criterion](Analysis/ParetoCoreReflectedOrigin.lean)

The separate-grid marginal interface takes eventual scalar KMT certificates with common constants, actual independent `BrownianRowsLaw` certificates, and the Brownian weak limit; a second endpoint uses one `KMTTheoremOneAt` provider. KMT and Brownian realizations may use different probability spaces. Strictly positive, height-dependent occupations recover the same field on the native cubic decreasing-order schedule. These inputs identify genuine Brownian rows, but the provider and limit remain hypotheses; the result supplies no general joint independence or marked-moment control. [Genuine Brownian-grid marginal](Analysis/ParetoCoreBrownianGridTransfer.lean)

The checked `MellinOccupations.operator_cannot_cover_zeta_zeros` applies the bounded-operator obstruction to the actual occupation operator with $0\le\theta\le1$: it cannot supply a nonzero eigenvector at $-i(\rho-1/2)$ for every actual nontrivial zero. Bounded resolvent transforms of an independently constructed unbounded Hamiltonian remain possible; the domain and arithmetic spectral identity are not supplied here. [Actual occupation operator and Hilbert–Pólya obstruction](RH/MellinOccupationSpectralObstruction.lean)

For $0\le\theta\le1$ and $\varepsilon>0$, the actual occupation operator has the explicit two-sided shifted inverse $R=\varepsilon^{-1}(I-A_{\theta/(\theta+\varepsilon)})$. The identities $(A_\theta+\varepsilon I)R=R(A_\theta+\varepsilon I)=I$ and $A_\theta R=A_{\theta/(\theta+\varepsilon)}$ hold on the full ambient space, and the quadratic filter is the convergent coefficient series. On the mode-orthogonal complement, $R=\varepsilon^{-1}I$. No trace-summability or complete ambient basis is assumed. The distinguished-vector coefficient identification is supplied by the actual capacity consumer below; the fixed-positive-occupation limit is supplied separately below, while arithmetic saturation remains open. [Bounded occupation resolvent](Analysis/PositiveOccupationResolvent.lean) · [Actual Mellin resolvent](RH/MellinOccupationResolvent.lean)

The actual `capacityTarget` has Mellin feature $1/(1/2+it)$, norm squared one, and exact coefficients `modeAlpha` against the angular-frequency modes. Its resolvent defect is `limitEnergy` plus $\sum_j[\varepsilon/(\theta_j+\varepsilon)]\,\mathrm{modeAlpha}(j)^2$, with the whole series summable. For one fixed occupation sequence in $[0,1]$, `riemannHypothesis_of_capacityTarget_resolvent_tendsto` assumes capacity convergence to one along a positive epsilon sequence and concludes RH. It does not supply saturation and does not require the sequence itself to converge to zero; the fixed-positive-occupation limit has the additional epsilon-to-zero hypothesis below. [Actual Mellin constant target and RH capacity](RH/MellinCapacityResolvent.lean)

For a fixed strictly positive occupation sequence and positive $\varepsilon_n\to0$, `capacityTarget_regularization_tendsto_zero` proves that the whole regularization series tends to zero. When the occupations are at most one, `capacityTarget_resolvent_tendsto_capturedEnergy` gives actual capacity convergence to $1-\mathrm{limitEnergy}$. No uniform lower bound or summability of occupations is assumed. This supplies no rate, no moving-occupation or simultaneous prefix limit, and no strong-operator limit; the arithmetic residual remains. [Fixed-occupation capacity limit](RH/MellinCapacityResolventLimit.lean)

For a self-adjoint operator $A$ and self-adjoint idempotent window $M$, $C=MAM$ and $L=(I-M)AM$ satisfy $C-C^2=M(A-A^2)M+L^*L$. A commuting window removes leakage, but the intrinsic occupation defect remains. This is a star-ring identity; positivity, trace, and DPP variance interpretations need their separate hypotheses. [General compression defect](Analysis/PositiveCompressionDefect.lean)

**Weighted Fourier probes — full 26-module checkpoint passed.** In the fixed chart $t=T+2\pi x/\log T$ and unchanged operator gauge, `occupation_positiveBandProbe_quadratic_le` and `occupation_positiveBandProbe_energy_le` bound the positive-band probe's quadratic form and squared image norm by $8/\log T$. `occupationOperator_sineProbe` annihilates the centered sine probe. These statements apply to all occupations in $[0,1]$, without global summability. They assert neither arbitrary-center probe bounds nor a gauge-invariant DPP-law no-go theorem. [Weighted Montgomery probes](RH/MellinOccupationFourierBand.lean)

See the [full module map](POSITIVE_OCCUPATION_THEOREMS.md) and [mathematical note](POSITIVE_OCCUPATIONS.md) for the operator and arithmetic results.

For globally summable occupations, `continuum` is the actual continuum probability law. `totalVariation_le` bounds global truncation error by the occupation tail. `pgf_principal_minors`, `factorial_window_kernel` and `pgf_kernel_series` identify its principal-minor series, factorial window moments and count PGF. The companion paper proves the operator Fredholm identity and constructs the harmonic process from local limits. [Law and schedules](RH/ParetoOccupationLaw.lean) · [Principal minors](RH/ParetoOccupationFredholm.lean) · [Window moments and kernel PGF](RH/ParetoOccupationCorrelations.lean) · [Formal scope and paper](DPP_LAW_PROVIDER_OBLIGATIONS.md)

## Reconstructing a Pareto Mellin packet and bounding zeta ties

The Mellin transform of a bounded periodic Pareto packet is the weighted sum of its normalized class features plus the explicit multiples-class term. A normalized triangular gap test has a nonnegative frequency weight of integral one. For every cutoff with positive count and every packet width, the closed-interval factorial mass at half that width is bounded by twice the finite model integral plus twice the signed reconstructed discrepancy and a reconstruction error of at most $6e^{-b}$. Distinct occurrence labels with the same ordinate are included.

**Conditional research reduction.** Arbitrarily narrow fixed tents with arbitrarily small eventual upper discrepancy imply horizontal multiplicity and vanishing factorial mass on every shrinking closed gap interval. **Open.** Bound this signed difference for actual reflected Landau sums and their horizontal moments. The Mellin pair comparator converges at every fixed width by the square-period sine limit. [Physical packet transform](RH/ParetoResidueFrequencyKernel.lean) · [Reconstructed packet transfer](Analysis/MontgomeryMellinPacketTransfer.lean)

## Strict positive-gap stop loss from the signed prime ranks

The right-continuous signed prime prefix supplies the occurrence anchors and both clipped endpoint ranks. Write $D=T\log T/(2\pi)$, $P_T(u)$ for the decoded strict pair count divided by $D$, and $S_T(q)=\int_0^qP_T(u)\,du$. The GLSS physical triangle equals $q(N(T)+E(T))/D+2S_T(q)$, where $E(T)=\sum_\tau m_\tau(m_\tau-1)$ counts ordered distinct labels tied at an ordinate. The width-five bound from the published PRZZ simple-critical proportion gives $\liminf S_T(5)\ge1.07511457$ and $\liminf P_T(5)\ge0.215022914$.

For any prescribed $q=q(T)\to\infty$ with $q=o(\log T)$, the published GLSS short-window moment gives $2S_T(q)/q^2\to1$ and $(q^2-q-2S_T(q))/q=E(T)/D+o(1)$. At $q=\log\log T$, the mean difference $A_T$ of the decoded cumulative count and the finite auxiliary Mellin pair integral at period $(\lfloor T\rfloor+1)^2$ satisfies $2A_T+E(T)/D\to0$. The deficit of simple critical zeros divided by $D$ is eventually at most $-2A_T+\varepsilon$ for every $\varepsilon>0$.

**Conditional research reduction.** The GLSS count asymptotics are equivalent, under their published short-window estimate, to $2S_T(q)\ge q^2-(1+\varepsilon)q$ eventually for every $\varepsilon>0$ at any one such moving strike. **Open.** Establish this linear coefficient for the actual signed prime counts. The PRZZ proportion and GLSS moment are explicit paper inputs in Lean. [Prime-prefix and Pareto Mellin stop-loss theorems](Analysis/PrimePrefixMellinStopLoss.lean)

## The centered sine projection on Montgomery windows

The unfolded Mellin modes have inverse Fourier profiles supported on nonnegative log time. The centered sine projection fixes the Fourier transform of the indicator of $[-1/2,-1/4]$. Every unfolded Mellin prefix annihilates this vector. Truncating the vector on a sufficiently large finite interval $[-m,m]$ gives a common window with operator-norm and trace-norm separation at least $1/2$, for every height $T>1$ and every rank. Consequently no rank schedule yields local trace-norm convergence to the centered operator. A change of phase changes the operator comparison and preserves the determinantal correlations. [Montgomery Fourier profiles and window gap](RH/MellinMontgomeryFourierBand.lean) · [Hilbert nuclear norm](Analysis/HilbertNuclearNorm.lean)

## What the auxiliary projection determines

At a fixed frequency center the unfolded auxiliary residue kernel has limiting kernel $e^{-\pi i(x-y)}k(x-y)$, where $k(x)=\operatorname{sinc}(\pi x)$. Removing evaluation at the anchor gives a Schur complement. Its limiting kernel, up to the same diagonal conjugation, is $k(x-y)-k(x)k(y)$. The convergence holds entrywise and for every fixed finite determinant. On the diagonal its intensity plus the continuum von Mangoldt probe energy is exactly one. A local process convergence deduction uses additional trace and local convergence arguments. The finite-determinant theorems apply at fixed centers. [Bulk determinant](RH/ParetoResidueSineLimit.lean) · [Reduced Palm kernel](RH/ParetoResiduePalmSineLimit.lean)

At a prime period the full-divisor legal space is spanned by a single transported residue atom. Every one-feature kernel has zero two-point determinant, whereas the reduced sine kernel has determinant one at offsets $1$ and $2$. An all-period determinant transfer to the legal projection therefore fails. On $[0,3]$ a normalized one-feature projection has local trace at most one, while the limiting reduced sine trace is at least $5/2$. The formal trace bound states its diagonal regularity and feature-normalization assumptions explicitly. The growing lcm periods used in the legal approximation have a different divisor dictionary. [Prime-period obstruction](RH/ParetoPrimePeriodPalmObstruction.lean)

Chronologically neighboring ordinate phases converge to diagonal Haar at fixed observation orders. Rounding growing orders recovers the Fourier transform of two adjacent gaps with error $O(T/N_T)$. Orthogonality of translated characters bounds the reconstruction error. The values of the resulting consecutive-gap distributions require arithmetic information. [Chronological Haar](Analysis/ActualPrimeChronologicalHaar.lean) · [Two-gap reconstruction](Analysis/ActualThreePrimeAdjacentGaps.lean) · [Parseval](Analysis/ThreePrimeGapParseval.lean)

## The demodulated arithmetic right edge

For a height cell of length $L$ and midpoint $c$, write $K(a,b,w)=\int_a^b e^{iwt}\,dt$. The signed difference $e^{-iuc}K(a,b,u-v)-K(a,b,-v)$ equals $e^{-ivc}$ times the real integral of $\cos((u-v)t)-\cos(vt)$ from $-L/2$ to $L/2$. Its norm is at most $|u(u-2v)|L^3/24$, including the resonance $u=v$. On an increasing partition of $[A,T]$ with maximum cell width $2h$, the retained endpoint kernel is $K(A,T,-v)$ and the error is at most $|u(u-2v)|h^2(T-A)/6$. The prime series uses $v=\log n$ and the usual von Mangoldt coefficients. [Midpoint kernel identities](Analysis/MidpointMellinKernel.lean)

The actual upward zeta integral on each cell has the arithmetic coefficient $-C_u$, where $C_u=e^{3u/2}/(2\pi)$. After rotation and summation, its difference from $e^{3u/2}$ times the unmodulated right line is the signed prime-power sum of the midpoint corrections. Its norm is bounded by $C_u h^2(T-A)M_u/6$, with $M_u=\sum_n \Lambda(n)n^{-2}|u(u-2\log n)|<\infty$. At $u=\log p$, the original $n=p$ term is exactly $-\log p/(2\pi\sqrt p)$ times the signed midpoint sum $\sum_j e^{-iu c_j}(e_{j+1}-e_j)$. The four-sided rectangle identity retains the signed left line and both horizontal integrals. [Right-line series and mesh bound](Analysis/DemodulatedPrimeRightEdge.lean)

## One prime and arbitrary consecutive blocks

Lean proves the exact identity `primeGapBlock_eq`, the finite uniform estimate
`roundedPrimeGapBlock_error`, and the limit equivalence
`tendsto_roundedPrimeGapBlock_iff` for the actual zero occurrences.
At block length $d$, using the prime $2$ costs at most
$d(\log 2)T/(2N(T))$ in the normalized Fourier average.
The target values for every rational frequency vector and every block length
are **open**. They are the joint forward-gap transforms under the Palm law
of the unit sine process. The equivalence with full GUE uses Arias de Reyna
and Rodgers, Theorem 2, and the unfolding estimate in Section 7 of the proof.
[Lean declarations](Analysis/ActualPrimeGapBlocks.lean) · [Proof](Infinite_DPP_and_Sine_Limits_20261109.md#7-first-intensity-and-joint-spacings-of-the-actual-ordinates)

### Exact rank tests from the signed Landau contour

The right-continuous prime prefix recovers the height of every genuine occurrence. For zero-based anchor $j$, the $k$th successor lies within $h$ precisely when the clipped inclusive count at $\gamma_j+h$ exceeds $j+k$. The count also includes later copies tied at the anchor. At frequency zero the error from truncating the right vertical prime series through $X\ge2$ is at most $3/(\pi X)<1/2$, uniformly in both heights. Half-integer comparisons just to the right of each query therefore recover every block event while retaining the other three contour terms. [Exact gap-block rank tests](Analysis/ActualPrimeGapBlockCounts.lean)

**Open.** For each fixed block length and each continuity point of the sine-Palm cumulative spacing law, evaluate the occurrence-normalized frequency of the simultaneous contour inequalities at widths $2\pi x_k/\log T$. The exact rank tests remove the prime-series truncation error from this question.

### Distinct-height signed pairs inside the Ingham density band

The signed lower rank excludes every copy at the anchor. The signed upper rank includes every copy at the endpoint. Intersecting the decoded heights with the supplied band mask and deduplicating gives one positive orientation per unordered pair. A missing distinct pair lifts to an occurrence pair incident to the exterior. [Finite identities and loss estimate](Analysis/SignedPrimeDistinctHeightPairs.lean)

**Conditional research reduction.** With the short-window second-moment upper estimate and one microscopic Cauchy row moment of order greater than one, positive-gap PCC is equivalent to the signed distinct pair limit at every positive rational width inside the closed Ingham count-density band. **Open.** Evaluate the arithmetic limit at its integrated sine two-point value. The checked reduction gives a comparison at order two.

At the wider half-width $[(9/4)\log\log T+(3/4)m]/\log T$, a single constant bounds the lost distinct two-point mass by $Ke^{-m}$, simultaneously for every margin $m\ge0$ and every unfolded width $q\le\log T/(2\pi)$ at sufficiently large $T$. Each exterior occurrence has $O(\log T)$ neighbors within physical distance one, and the two-sided exterior contains $O(Te^{-m})$ occurrences. These unconditional estimates use the full physical normalizer $T\log T/(2\pi)$. [Wide-band estimate](Analysis/SignedPrimeWideBandPairs.lean)

**Conditional research reduction.** For any diverging margin, positive-gap PCC is equivalent to the retained distinct signed-rank sine limit at every positive rational width under the short-window second-moment upper estimate alone. **Open.** Establish the arithmetic signed-rank limit. At margin $m=\log\log T$ the finite localization error is $O(1/\log T)$.

### Factorial box coefficients in a common shrinking band

For disjoint translated boxes in a fixed hull, deleting $d$ marks from $n$ marks in $[0,1]$ loses at most $d n^{k-1}/(k-1)!$ at order $k\\ge 1$. The marked-list bound also permits integrable coefficients from center-dependent marks when only exterior labels lose a mark. The full center average uses $V=T\\log T/(2\\pi)$ and clips both ends. The Cauchy row estimate bounds the local occurrence count by $H\\log T$ uniformly in the center. Writing $L=\\log T$, the wide-band loss is $O_{k,B}(e^{-g}L^{k-2})$ both for occurrence labels and for distinct ordinates. A height survives if any of its copies survives. Order three has loss $O(1/L)$ at $g=2\\log L$. The single choice $g=(\\log L)^2$ gives vanishing loss at every fixed order, and its half-width tends to zero. [Finite deletion](Analysis/WeightedFactorialDeletion.lean) · [Translated boxes](Analysis/TranslatedBoxFactorialDeletion.lean) · [Moving-band estimates](Analysis/WideInghamBoxFactorialLocalization.lean)

The signed prime prefix reconstructs the full occurrence ranks. Subtracting the exact exterior occurrence count gives the retained counts in every closed box. For distinct coefficients, the decoded ordinates are intersected with the height image of the supplied horizontal mask. At order three the integrand is $(S_1^3-3S_1S_2+2S_3)/6$, where $S_j$ sums the $j$th powers of the retained marks. [Signed-contour identities](Analysis/SignedContourBoxCoefficients.lean)

**Conditional research reduction.** The retained distinct unit mean and the fixed-order sine determinant comparisons imply density one of simple critical-line zeros and the critical-line Laplace limit for the given box test. HMH supplies the unit mean for any eventually nonnegative central-strip width, including zero. Each retained distinct height eventually contributes exactly one unit of window-start length. Counting each height once loses at most half the ordered collision excess. **Open.** Prove unit intensity unconditionally and evaluate the retained signed factorial coefficients at the sine-model values. The common band gives a separate limit for each fixed order. [Horizontal multiplicity and the unit mean](Analysis/HorizontalMultiplicityBoxMean.lean)

### Horizontal multiplicity from the GLSS Part II zero bin

The zero bin counts ordered occurrence pairs above $T/(\log T)^2$ whose unfolded difference lies in $(-1/4,1/4]$. Adding the omitted low-height equal pairs to this count gives the full horizontal collision count plus the retained unequal pairs in the bin. The unconditional Cauchy row bound makes the normalized low-height term $O(1/\log T)$. Thus $P_0(T)\to1$ implies HMH and density one of simple critical-line zeros. [Exact counts and cutoff bound](Analysis/GLSSAlternativeZeroBin.lean)

**Conditional research reduction.** Equation (1.18) in GLSS Part II and the fixed-height-limit consequences of AH1 and AH2 imply $P_0(T)\to1$. The Lean proof takes $T\to\infty$ at each fixed even $M$ before letting $M$ grow. GLSS derive (1.18) from AH-Pairs. AH-Pairs and AH-Weak Density are conjectural. Unconditional HMH and the arithmetic sine comparisons remain open. [Weak-density proof](Analysis/GLSSAlternativeWeakDensity.lean) · [GLSS Part II](https://arxiv.org/abs/2507.06823)

### Consecutive blocks from the reduced Palm DPP

For a block of $d\ge1$ successors, choose ordered occurrence labels that pass the cumulative width tests. If this choice skips $m$ labels between the anchor and the last successor, it contributes $\binom mr$ to $B_{r,T}$, after normalization by $N(T)$. Tied ordinates retain their separate labels. Lean proves the exact finite alternating sum for the block probability and the error bound $|P_T-\sum_{r<R}(-1)^r B_{r,T}|\le B_{R,T}$. Each candidate inequality can be tested by the signed prime prefix.

Under the reduced Palm sine law, put $S^0(u,v)=S(u-v)-S(u)S(v)$, where $S(u)=\sin(\pi u)/(\pi u)$ with $S(0)=1$. For $0\le x_i\le Q$, the corresponding coefficient $b_r$ is the integral of $\det S^0$ over $d$ ordered marked coordinates $0<y_1<\cdots<y_d\le Q$, $y_i\le x_i$, and $r$ additional coordinates in $(0,y_d)$, divided by $r!$. This formula follows from the defining factorial moment identity of the reduced Palm DPP. Ordering the marks counts each tuple once, and the $r!$ accounts for the order of the extra points. The same finite inclusion–exclusion applies to every locally finite realization. `expected_consecutive_mass_eq_palmSeries` takes expectations under these factorial moment identities. Using $0\le b_r\le Q^{d+r}/r!$ identifies its block probability with the absolutely convergent alternating series. For one gap this gives one minus the reduced Palm void probability on $(0,x]$.

**Conditional research reduction.** Lean proves that $B_{r,T}\to b_r$ at each fixed order implies convergence of the actual block probability to this series. **Open.** Establish those fixed-order comparisons for the actual signed contour at microscopic widths $2\pi x_i/\log T$. For one gap, order zero counts all forward pairs inside the window, and order one counts an anchor and two later labels. [Lean declarations](Analysis/SinePalmGapBlockSieve.lean)

For one marked successor, the first coefficient is the count of all later labels in the inclusive window divided by $N(T)$. It splits into the strictly positive pair count and half the ordered tie excess. The inverse signed contour also recovers the unmarked character sum at every frequency, whose squared modulus gives the reduced factorial test after self-pairs are removed. The fixed-width transfer is equivalent to a signed count-error increment limit. The right vertical prime edge contributes $O(q/\log T)$ in mean absolute value. Over all fixed positive widths, transfer is equivalent to positive-gap PCC together with vanishing normalized tie mass. Under RH and analytic simplicity the tie mass is zero at every cutoff and positive-gap PCC is the remaining condition. [Lean declarations](Analysis/SinePalmFirstContourCoefficient.lean)

Averaging the squared signed count over translated windows gives another exact criterion for first-coefficient transfer, including tied ordinates. Under RH the regular-top signed rectangle is the unmarked zero sum at every real frequency. Montgomery’s physical Cauchy weight can be removed using the same weighted test and its squared-displacement multiple. Montgomery’s theorem supplies these two limits on paper for smooth tests whose Fourier transforms have compact support in $(-1,1)$. [Window moment](Analysis/SinePalmWindowMoment.lean) · [Cauchy-weight removal](Analysis/MontgomeryFactorialDeweighting.lean)

For a uniformly chosen start, the length of the windows on which the signed prefix stays flat is the sum of the positive parts of the actual gaps minus the window width. The implementation includes the initial and terminal segments. Differentiating from the right counts the gaps strictly longer than the window. Convergence of the translated void probability to the sine Fredholm determinant remains open. [Signed contour void slope](Analysis/ActualPrimeContourVoidSlope.lean)

The auxiliary residue kernel has effective logarithmic bandwidth
$\log^+(L/T)+O(1)$ at heights comparable to $T$. At $L=\lceil T^2\rceil$
its correlation determinants have the sine limit on the physical zero scale.
Lean proves the signed finite decomposition `classCrossSum_band_decomposition`, the
uniform harmonic-band estimate `classFrequencyKernel_cutoff_band_le`, and the
square-period sine estimate `classFrequencyKernel_squarePeriod_sine_le`.
At integer heights $H=M+1$ and period $H^2$, every fixed-order determinant converges to the sine determinant for any choice of center in $[H,2H]$. The full two-point determinant converges on integration over each bounded positive window and against every compactly supported integrable test. [Moving determinants](RH/ParetoResidueMovingSineLimit.lean)

Ordinary positive-gap PCC is equivalent to agreement with the finite model on every positive rational window. For the full reduced factorial gap measure, the testwise comparison includes distinct copies at the same ordinate. The vanishing of the physical comparison error remains open. The first-intensity expansion for actual ordinates in equation (3) is a paper result. [Physical comparison](Analysis/MontgomeryMellinMovingPair.lean) · [Moving-height proof](Infinite_DPP_and_Sine_Limits_20261109.md#6-auxiliary-sine-law-at-the-physical-height)

## Every positive pair and the forward atom

Let $Z_T(u)=\sum_j e^{iu\gamma_j}$, $a_T=\log T/(2\pi)$, and $C_T=\sum_y m_T(y)^2$, with $m_T(y)$ the number of occurrences at height $y$. For an even test $f$ with integrable real cosine-inversion weight $w$, the exact formula is

$$
  \frac1{D_T}\sum_{\gamma_j>\gamma_i} f(a_T(\gamma_j-\gamma_i))
   =\frac1{2D_T}\int_{\mathbb R} w(v)
        \left(|Z_T(v\log T)|^2-C_T\right)\,dv .
$$

Replacing $v\log T$ by its nearest multiple of $h>0$ changes the right side by at most $\|w\|_1 hTN_T(N_T-1)/(4D_T)$. Any fixed three ordered primes, including $2,3,5$, supply ratio words with arbitrarily small positive frequency. Their integer powers are exact prime characters. For $0<h_T\le T^{-3}$ eventually the error is $O_w(\log T/T)$. The Fourier inversion provider applies in particular to real even Schwartz functions, hence to smooth even compactly supported tests. [Frequency mesh](Analysis/ThreePrimeFrequencyMesh.lean) · [Collision subtraction and rounding](Analysis/MontgomeryAllPairWordRounding.lean) · [Moving-height limit](Analysis/MontgomeryAllPairWordLimit.lean) · [Even Fourier tests](Analysis/MontgomeryEvenFourierTests.lean) · [One mesh for every test](Analysis/MontgomeryThreePrimeSchwartz.lean)

**Open for unconditional ordinary PCC.** For every positive rational $q$, write $A_T(q)$ for the signed argument increment on an interval starting at an actual zero occurrence. The uncovered arithmetic assertion is

$$
 A_T(q)\longrightarrow -\int_0^q k(x)^2\,dx .
$$

Equivalently, its limit is the integrated reduced Palm diagonal minus $q$. The prime probe supplies the positive integrated squared sine term. The zero-sampled increment requires the opposite signed term. Evaluation of the squared-word integrals at the sine-law value for all even smooth compactly supported tests is equivalent to ordinary PCC. [Three-prime PCC criterion](Analysis/MontgomeryThreePrimePCC.lean) · [Compact tests](Analysis/MontgomeryCompactGapTests.lean) The available fixed-weight FMZ mean-square limit has height normalization $T$ for one amplitude, while this pair formula integrates a squared moving amplitude with normalization $D_T$. [Prime trace criterion](Analysis/MontgomeryPrimeProbeEnergy.lean) · [Finite-rank alternative](Analysis/MontgomeryFiniteIndexGap.lean) · [FMZ on diagonal Haar](Analysis/InfiniteDiagonalFMZ.lean)

## What would establish RH with every zero simple

For every fixed physical height bound $H$ and unfolded width bound $Q$, deleting any set of occurrences below or at $H$ eventually leaves the exact positive-gap counts unchanged simultaneously for every $q\le Q$. Distinct ordinates through $H+1$ give finitely many positive gaps, each eventually wider than $Q/a_T$. Incident zero gaps are excluded by definition. [Bounded-height deletion](Analysis/MontgomeryBoundedHeightGaps.lean)

The absolute forward atom does detect finite exceptions. The checked target for RH and analytic simplicity of every strip zero is $C_T<N_T+2$ at arbitrarily large heights. An exceptional positive-height zero contributes a reflected or repeated occurrence at the same ordinate. The two ordered orientations account for the integer threshold two. Conjugation carries the conclusion to negative heights. The equivalent Fejér condition permits a height-dependent bandwidth. Proving the absolute bound remains open. [Global collision and Fejér criteria](Analysis/MontgomeryPhysicalGapTransfer.lean)

The density consequence of positive-gap PCC is that a proportion tending to one of *all* occurrences are both simple and critical. The Lean theorem takes a short-window moment upper estimate explicitly. Goldston, Lee, Schettler and Suriajaya provide the analytic input. [Lean density implication](Analysis/MontgomeryPositiveGapDensity.lean) · [Published theorem](https://arxiv.org/abs/2503.15449)

For an operator symmetric on its specified domain, a point eigenvalue is real. Point-spectrum coverage of every nontrivial zero at parameter $-i(\rho-1/2)$ therefore implies RH. If eigenspace dimensions equal zeta analytic orders and those dimensions are at most one, each derivative $\zeta'(\rho)$ is nonzero. Such an operator and complete correspondence remain open. A projection has only zero and one as possible point eigenvalues. More generally, the eigenvalue moduli of any bounded operator are bounded by its operator norm, whereas the actual zeta ordinates are unbounded. Thus a Hamiltonian realizing the usual unrescaled spectral parameters must be unbounded. The moment-pencil factorization recovers two real ordinates when the measure consists of exactly two distinct positive-weight atoms and its four moments are known. [Spectral transfer](RH/HilbertPolyaZeroTransfer.lean) · [Projection and bounded-operator obstruction](RH/HilbertPolyaProjectionObstruction.lean) · [Two-atom pencil](Analysis/TwoAtomMomentPencil.lean)

## The independent Pareto criterion

For a fixed finite family of distinct positive critical-line zeros, let $E_M$ be the legal projection error squared, $R_M$ the squared remainder after screening, and $E_\infty$ the squared distance of the constant to the closed legal span. If RH fails then

$$
 E_\infty>0,\qquad R_M/E_M\longrightarrow1,\qquad
 M(E_M-R_M)/E_M\longrightarrow
   \frac{2\sum_i |\rho_i|^{-2}}{E_\infty}.
$$

For each fixed $\theta<1$, RH is equivalent to the existence of a nonnegative $B_M\to0$ for which $R_M\le\theta E_M+B_M$ at arbitrarily large cutoffs. Proving this independently is the remaining Pareto obligation. This criterion yields the critical line location. Simplicity requires multiplicity information, as in the collision or spectral statements above. [Pareto dichotomy](RH/ParetoZeroAbsorptionDichotomy.lean) · [Cofinal absorption](Analysis/CofinalRemainderAbsorption.lean)

## Two real Mellin probes at one prime

At each zero occurrence, use the squared difference of the reflected-amplitude and unit-amplitude cosine projections at frequencies $u=\log p$ and $2u=\log(p^2)$. Their sum is at least $127(\cosh(u(\beta-1/2))-1)^2/256$, uniformly in the ordinate. Summing through height $T$ with analytic multiplicity, an off-line zero and its reflected partner contribute at least $127\,\mathrm{ord}(\rho)\,[u(\beta-1/2)]^4/512$. For each fixed prime $p$, arbitrarily small unnormalised energy at arbitrarily large heights is equivalent to RH. Establishing that smallness from independent arithmetic estimates remains open. [Prime-power reflected mark detector](Analysis/PrimePowerReflectedMarkDetector.lean)

At any prescribed finite list of positive log-frequencies, an explicit model multiset with reflected marks $\pm d$ has exactly zero aggregate Fourier discrepancies at every phase origin. It has $2^m$ positive heights counting multiplicities for $m$ tests, and positive occurrencewise squared energy at any specified positive reference frequency. The construction refutes a universal reconstruction of that energy from finitely many aggregate traces on arbitrary configurations. [Finite trace cancellation](Analysis/FiniteHarmonicTraceBlindness.lean)
