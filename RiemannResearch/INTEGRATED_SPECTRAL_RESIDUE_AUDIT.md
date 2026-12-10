# Integrated spectral and residue audit

Source reviewed: `Cnoack3/RiemannResearch` commit
`743947bef80912be3dbae412a88c2639c55df7e2`, parent
`c780cc3e833cca495ac207e46fb9b7bbb35a4c61`.
The session's verified and published phase-one checkpoint is
`7b0b359a1accd8ee09a9d62176001b32aba67cdd`, which integrated this newer main.
This note does not claim a separate build receipt for exact commit `743947b`.

## Direct arithmetic connection

[`RH/WeightedResidueProjection.lean`](https://github.com/Cnoack3/RiemannResearch/blob/743947bef80912be3dbae412a88c2639c55df7e2/RiemannResearch/RH/WeightedResidueProjection.lean)
uses the actual real Pareto residue modes. For summable, strictly positive
weights, `residueWeightedOperator_ker` and
`residueWeightedOperator_range_closure` identify the kernel with
`closedSpaceᗮ` and the closure of the range with `closedSpace`.
The sharper distinguished-vector identity is
`residueZeroProjection_one_eq_limitResidual`: the projection of
`hilbertOne` onto that kernel is exactly the existing arithmetic
`limitResidual`. Positive occupation weights preserve the obstruction.

`riemannHypothesis_of_residueZeroProjection` requires the additional
hypothesis that this projection vanishes. It does not prove that premise,
and it is not stated as an RH equivalence.

The finite-certificate consumer
`riemannHypothesis_of_residueFiniteCertificate_upperBounds` requires only
nonnegative weights, positive regularizers, valid upper bounds on the
actual finite certificates, and convergence of those upper bounds to zero.
It does not require global summability or strict positivity of the weights.
The vanishing arithmetic estimate remains an explicit hypothesis.

## Exact relation to the full Mellin resolvent

[`Analysis/FiniteWeightedResolvent.lean`](https://github.com/Cnoack3/RiemannResearch/blob/743947bef80912be3dbae412a88c2639c55df7e2/RiemannResearch/Analysis/FiniteWeightedResolvent.lean)
constructs actual bounded finite diagonal operators on the original real
Hilbert space. Its certificate is the quadratic form of

\[
C_{s,\varepsilon}
=I-\sum_{j\in s}\frac{w_j}{w_j+\varepsilon}|e_j\rangle\langle e_j|
=\varepsilon(A_s+\varepsilon I)^{-1}.
\]

Both inverse products are proved. The omitted-mode complement is retained:
the displayed certificate acts as the identity there, and the inverse as
\(1/\varepsilon\). The file does not prove an infinite strong-resolvent
limit.

The session's `PositiveOccupationResolvent` and
`MellinOccupationResolvent` provide the complementary full bounded-occupation
construction, including nonsummable occupation schedules such as the
harmonic schedule. Both passed the targeted follow-through check
`job_lZIImz_BaE3ujEbL3QItz2ibENDfGwsv`, exit 0, no warnings:
[BuildBuddy receipt](https://app.buildbuddy.io/invocation/c3f2b626-0e8d-4aa5-8034-84443f02d11d).

The additional `MellinCapacityResolvent` module and the generic
`PositiveCompressionDefect` module passed targeted check
`job_MdczqFGEy9mvTjX-5I7CXX4yACWXrI9l`, exit 0, no warnings:
[BuildBuddy receipt](https://app.buildbuddy.io/invocation/6278e6b6-3b55-4b08-908f-be506d848dfe).
This is module verification; the follow-through project checkpoint and
publication are separate. `MellinCapacityResolvent` identifies the actual
angular-frequency target

\[
f(t)=\frac1{1/2+it}\in L^2(\mathbb R,dt/(2\pi)),\qquad
\|f\|^2=1,\qquad \langle v_j,f\rangle=\alpha_j.
\]

Here \(v_j\) are the actual Mellin occupation modes and
\(\alpha_j=\langle\mathrm{residueMode}_j,\mathrm{hilbertOne}\rangle\).
The coefficient equality uses cross-Plancherel and the exact angular measure
change; it does not assume that the angular and ordinary Fourier spaces are
definitionally equal. The checked module proves

\[
\langle f,A_\theta(A_\theta+\varepsilon I)^{-1}f\rangle
=\sum_j\frac{\theta_j}{\theta_j+\varepsilon}\alpha_j^2,
\]

\[
1-\langle f,A_\theta(A_\theta+\varepsilon I)^{-1}f\rangle
=\mathrm{limitEnergy}
 +\sum_j\frac{\varepsilon}{\theta_j+\varepsilon}\alpha_j^2.
\]

The exact identity keeps both the arithmetic residual and all regularization
costs. A conditional endpoint assumes that these actual capacities tend to
one for a fixed occupation schedule and a positive regularizer sequence,
then derives RH through the existing residue Parseval criterion. No
capacity-saturation estimate is supplied by this implication.

The subsequent checked module `MellinCapacityResolventLimit` proves the
analytic epsilon limit: for each fixed strictly positive
occupation sequence and positive \(\varepsilon_n\to0\),

\[
\sum_j\frac{\varepsilon_n}{\theta_j+\varepsilon_n}\alpha_j^2\longrightarrow0,
\qquad
\langle f,A_\theta(A_\theta+\varepsilon_n I)^{-1}f\rangle
\longrightarrow1-\mathrm{limitEnergy}.
\]

The first statement does not require the upper occupation bound; the actual
operator statement uses \(\theta_j\le1\). The proof uses Tannery's theorem
with the summable dominating sequence \(\alpha_j^2\), so there is no uniform
positive lower bound on \(\theta_j\). This establishes the analytic
regularization limit while retaining the same arithmetic residual.

## Spectral and compression boundaries

[`RH/FullZeroResidualCriterion.lean`](https://github.com/Cnoack3/RiemannResearch/blob/743947bef80912be3dbae412a88c2639c55df7e2/RiemannResearch/RH/FullZeroResidualCriterion.lean)
retains the full parameter
\(\gamma(\rho)=(\rho-1/2)/i=\operatorname{Im}\rho-i(\operatorname{Re}\rho-1/2)\).
Its symmetric-operator criteria require actual nonzero vectors, in the
physical operator domain where applicable, whose normalized residuals tend
to zero for every nontrivial zero. The imaginary residual bound then forces
\(\operatorname{Re}\rho=1/2\). The Gram version retains the full coefficient
and Gram-energy normalization. Symmetry alone constructs neither the
vectors nor the residual estimates.

The session's occupation operator has norm at most one. Consequently it
cannot itself cover unscaled zeta ordinates as eigenvalues or arbitrarily
good approximate eigenvalues: for any nonzero vector,
\(\|A_\theta v-zv\|/\|v\|\ge |z|-1\). Bounded transforms of an unbounded
operator are not excluded, but require a proved identification and domain
construction; assigned occupations do not provide it.

[`Analysis/SpectralProjectionCompressionAlgebra.lean`](https://github.com/Cnoack3/RiemannResearch/blob/743947bef80912be3dbae412a88c2639c55df7e2/RiemannResearch/Analysis/SpectralProjectionCompressionAlgebra.lean)
proves its leakage identity under the explicit projection assumption
\(P^2=P\). For fractional occupations the applicable identity instead is

\[
C-C^2=M(A_\theta-A_\theta^2)M+L^*L,
\quad C=MA_\theta M,\quad L=(I-M)A_\theta M.
\]

The first term is intrinsic occupation variance and cannot be dropped. Before window compression, \(A_\theta-A_\theta^2\) has diagonal coefficients \(\theta_j(1-\theta_j)\). Interpreting these
operator quantities as DPP count variances additionally needs a point-process
law theorem.

The finite spectral-selection results also retain multiplicity: selecting
individual coordinates is a spectral-set projection only when the selection
contains entire equal-eigenvalue blocks. A partially selected unit-occupation
head need not satisfy that condition.

## Local mode-budget compatibility

The integrated `EffectiveMellinModeSelection` prefix local-mass estimate is
\(\mu(I)[4\log(n+1)+256]\). Its effective finite selection result is
compatible with the session's full-prefix-plus-tail bound
\(\mu(I)[4\log(N+1)+258]\). The extra two is the controlled tail budget.
Finite existence and an index bound do not by themselves supply certified
numerical enclosures of individual mode masses.

The practical next arithmetic obligation is a vanishing bound on the exact
finite certificates, or a proved saturation estimate for the
distinguished-vector capacity. The exact prime-reward and Brownian-grid
transport theorems address different objects and do not supply that bound.


## Final scalar-limit verification

`RH/MellinCapacityResolventLimit.lean` passed targeted check `job_pglhb32W-bke57Ifw8r0hTh3Y2BoGW9K`, exit zero, without warnings: [BuildBuddy receipt](https://app.buildbuddy.io/invocation/4b58b482-e276-4c3e-8b88-1002ba62d8b4). Both the complete regularization cost limit and the actual capacity limit to `1 - limitEnergy` are checked for fixed strictly positive occupations and positive regularizers tending to zero. No rate, strong-operator limit, moving-occupation interchange, or arithmetic saturation is claimed. The final project checkpoint has its own evidence record.
