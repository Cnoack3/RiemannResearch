# Spectral projections and the RH formalization agenda

This entry records the implementation of the spectral-projection agenda.
General analytic theorems and conditional arithmetic reductions are listed
separately. There is no assertion of an unconditional proof of RH.

## Exact analytic infrastructure

| Module | Main statements |
| --- | --- |
| [SymmetricResidualBound](Analysis/SymmetricResidualBound.lean) | Exact imaginary residual identity; sharp norm inequality; normalized residual limits in varying complex Hilbert spaces |
| [PartialSymmetricResidual](Analysis/PartialSymmetricResidual.lean) | Genuine partial operators and subtype domain vectors; exact residual identity and norm/limit bounds |
| [FiniteWeightedResolvent](Analysis/FiniteWeightedResolvent.lean) | Actual finite regularizer; its quadratic form is the finite certificate; explicit two-sided bounded inverse |
| [OrderedSpectralPGFBounds](Analysis/OrderedSpectralPGFBounds.lean) | Sharp real PGF and complex closed-unit-disk bounds, with explicit limit-transfer hypotheses |
| [GramResidualBound](Analysis/GramResidualBound.lean) | Exact Gram residual identity and inverse-free bounds retaining physical Gram energy and coefficient cost |
| [FiniteSpectralResolution](Analysis/FiniteSpectralResolution.lean) | Finite diagonal spectral projections: self-adjointness, intersection product, complement, zero eigenspace, trace multiplicity, complete-block selection criterion |
| [SpectralProjectionCompressionAlgebra](Analysis/SpectralProjectionCompressionAlgebra.lean) | Exact compression defect equals leakage adjoint times leakage; idempotence iff commutation in a C-star ring |
| [OrderedSpectralHoleBounds](Analysis/OrderedSpectralHoleBounds.lean) | Exact finite product increment, sharp ordered hole bound, variance error, and actual summable infinite products |
| [WeightedProjectionSupport](Analysis/WeightedProjectionSupport.lean) | Actual norm-convergent weighted rank-one operator; self-adjointness, positivity, exact kernel and closed-range support; ambient kernel projection |
| [WeightedProjectionCertificates](Analysis/WeightedProjectionCertificates.lean) | Finite certificate decomposition and lower bound by the full complementary residual; vanishing upper bounds force span membership |
| [DyadicWeightedProjection](Analysis/DyadicWeightedProjection.lean) | Explicit positive weights summing to one and the resulting self-adjoint positive contraction preserving the whole closed span |
| [EffectiveLogarithmicSelection](Analysis/EffectiveLogarithmicSelection.lean) | Explicit finite search cap from a logarithmic prefix mass bound |
| [EffectiveMellinModeSelection](RH/EffectiveMellinModeSelection.lean) | Actual Mellin prefix identity and finite mode-selection cap with exact window mass |

The finite regularization certificate is identified with an actual operator
quadratic form, and the displayed regularizer divided by eta is proved to be
a two-sided bounded inverse of the shifted finite weighted operator.

The weighted support construction uses real Hilbert spaces because the actual
residue family is real. The residual construction uses complex Hilbert spaces
because the full zero parameter is complex. A complexification bridge between
a proposed real generator and a complex zero-detection model is a separate
obligation.

The finite spectral model is expressed in a fixed orthonormal eigenbasis.
A coordinate selector is spectral precisely when it contains entire blocks
of equal eigenvalues. A separate arithmetic diagonalization/isometry is needed
to identify those coordinates with any proposed inverse-Gram generator.

## Conditional research reductions

### Full zero residuals

[FullZeroResidualCriterion](RH/FullZeroResidualCriterion.lean) reuses the
existing parameter Zeta23.gammaOf = (rho - 1/2)/I and the project's actual
nontrivial-zero predicate and RH strip bridge.

- full_zero_residual_implies_rh: symmetric models and nonzero physical vectors
  for every nontrivial zero, with normalized residual tending to zero, imply RH.
- full_zero_partial_residual_implies_rh: the same implication with actual
  subtype domain vectors for symmetric partial operators.
- full_zero_gram_residual_implies_rh: positive detecting-vector Gram energy and
  vanishing complete Gram residual ratio imply RH.

**Open:** arithmetic construction of the models/vectors and the stated
vanishing estimates. Symmetry, mode selection, and local DPP approximation
do not provide these estimates.

### Actual weighted residue projection

[WeightedResidueProjection](RH/WeightedResidueProjection.lean) instantiates
the actual existing residueMode family. Positive weights preserve closedSpace.
The kernel projection applied to hilbertOne is exactly limitResidual.

- Vanishing of this projection is equivalent to hilbertOne belonging to
  closedSpace.
- The existing residue-span saturation theorem then implies RH.
- A sequence of valid finite regularization-certificate upper bounds tending
  to zero suffices.

**Open:** a vanishing arithmetic upper bound for these actual finite
certificates. The converse RH implies residue-span saturation is not asserted
by the existing residue-coordinate source and is not added here.

## Existing determinant endpoint reused

[HilbertPolyaMovingSpectralLimit](RH/HilbertPolyaMovingSpectralLimit.lean)
already proves the RH implication for moving nonnegative spectra and for
positive semidefinite matrices, including a locally uniform convergence
version. Its argument even uses pointwise convergence at a zero parameter
and one fixed imaginary test point. No duplicate determinant criterion is
introduced by this implementation.

**Open:** arithmetic proof of the zeta-identification/convergence hypothesis.

## Dual Gram and arithmetic specializations

- [Inverse Gram residual](Analysis/InverseGramResidualBound.lean).
  The signed imaginary identity gives an exact remainder and the squared
  inverse-Gram estimate. A semidefinite Gram form also gives an action bound
  whenever the Hermitian pencil is the Gram product with the action.
  [The finite Hermitian matrix criterion](RH/FullZeroResidualCriterion.lean)
  consumes normalized residuals at the actual full complex zeros.
- [Weighted squarefree Q modes](RH/WeightedLegalZeroProjection.lean).
  The Hilbert-basis operator is a positive contraction with closed range
  closure equal to the full squarefree legal space for all weights in (0,1].
  RH is equivalent to vanishing of the zero eigenspace projection of the
  ambient Q unit. This vanishing remains open.
- [Ordered sparse Mellin count test](RH/SparseParetoMellinFredholm.lean).
  On every bounded measurable window, the finite count PGF differs from
  its limiting scalar Fredholm series by at most the thinning parameter
  times the exact omitted mass. The lower bound retains the limiting
  determinant. The hole difference lies between zero and the nuclear
  norm of the discarded compression.
- [Angular box selection](RH/EffectiveMellinModeSelection.lean).
  The exact mass of [-k,k] is k/π. Natural ceilings yield an explicit finite
  interval with a strict mass margin below the requested tolerance.

## Scope and remaining infrastructure

- The zero projection is constructed directly as the orthogonal projection
  onto the actual operator kernel. No general Borel functional calculus is
  assumed or claimed.
- The general ordered bounds concern scalar spectra and products.
  The sparse count application uses the existing finite projection laws
  and its scalar Fredholm limit.
- Configuration-law total variation requires the actual DPP existence,
  stochastic domination, and an inclusion coupling. Those are not silently
  included in a scalar determinant theorem.
- Infinite strong resolvent convergence and identification of the real
  weighted operator's nuclear norm with the singular-value trace norm
  remain separate formalization targets.
- Effective Mellin selection gives a finite index interval. A terminating
  computational search also requires certified enclosures of the actual
  local masses.

## Published provenance

The elementary residual and finite-selector proofs implement the
user-requested mathematical agenda. For probabilistic interpretations, use
Hough--Krishnapur--Peres--Virag, Probability Surveys 3 (2006), 206--229,
https://doi.org/10.1214/154957806000000078.

The ordered determinant bound keeps the hypothesis 0 <= A <= B <= I;
it does not use the incorrect arbitrary-perturbation formulation corrected
by Bornemann's erratum:
https://www-m3.ma.tum.de/bornemann/errata/FredDetErratum.pdf.

For the later configuration coupling target, Lyons, Determinantal
probability: basic properties and conjectures, ICM 2014 IV, Theorem 3.8,
is the published starting point:
https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf.
