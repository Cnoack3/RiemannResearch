# Hilbert–Pólya operator and analytic reductions — December 8, 2026

This catalog records the new reusable declarations and their precise scope.
The complete mathematical synthesis is [Hilbert–Pólya research](RH/HilbertPolyaResearch20261208.md).
Publication acceptance is the managed Bazel checkpoint attached to this change.

## Established algebra and analysis

### Pareto Jacobi coordinates

Source: [ParetoJacobiCoordinates](Analysis/ParetoJacobiCoordinates.lean).
Namespace: RiemannResearch.Analysis.ParetoJacobi.
Physical site n+1 is represented by Lean index n.

- B is the concrete complex linear difference expression, with the left endpoint specified.
- g2_eq_physical_residue identifies the seed with the actual modulo-two residue.
- B_one and B_g2 compute its action on the constant vector and the residue.
- g2_add_four_smul_B_sq proves (I+4B²)g₂ equals the raw first-site indicator.
- EventuallyTwoPeriodic.apply_B proves invariance of a two-periodic tail.

These are sequence identities. No assertion of an unbounded self-adjoint realization is hidden in B's type.

### Maximal-expression energy domain

Source: [ParetoJacobiDomain](Analysis/ParetoJacobiDomain.lean).

- finiteEnergy_B_iff and maximalDomain_iff identify finite Pareto energy of the image with unweighted square summability of the two-step differences.
- hasFiniteEnergy_of_bounded and EventuallyTwoPeriodic.hasFiniteEnergy provide energy bounds.
- EventuallyTwoPeriodic.iterateDomain and iterateDomain_of_twoPeriodic handle all iterates.
- g2_iterateDomain and one_iterateDomain have no extra domain hypotheses.

**Open formalization:** identify this maximal-expression domain with the adjoint and self-adjoint closure of the finitely supported Jacobi operator on the weighted Hilbert space. A paper proof is in the synthesis.

### Periodic tails and all iterate domains

Source: [ParetoJacobiPeriodicDomain](Analysis/ParetoJacobiPeriodicDomain.lean).
Namespace: RiemannResearch.Analysis.ParetoJacobi.
Added December 10, 2026.

- eq_zero_on_tail_of_summable_periodic: any summable real sequence with a positive periodic tail vanishes on that entire tail; no sign hypothesis is required.
- bounded_of_periodic_tail and hasFiniteEnergy_of_periodic_tail include the arbitrary finite initial segment.
- finiteEnergy_B_iff_twoPeriodic_of_periodic_tail: for p > 0 and f(n+p)=f(n) for n >= N, finite energy of Bf is equivalent to f(n+2)=f(n) for n >= N, with the same N.
- maximalDomain_iff_twoPeriodic_of_periodic_tail gives the complete maximal-expression criterion in this class.
- allIterates_finiteEnergy_iff_twoPeriodic_of_periodic_tail and allIterateDomains_iff_finiteEnergy_B_of_periodic_tail give both all-iterate equivalents.
- finiteEnergy_B_iff_twoPeriodic_of_periodic recovers the manuscript's globally periodic case.

This strengthens the project paper's periodic-domain declaration. It does not yet identify the maximal-expression domain with the concrete adjoint or closure.

### Jacobi Wronskian and Carleman exclusion

Source: [JacobiCarleman](Analysis/JacobiCarleman.lean).
Namespace: RiemannResearch.Analysis.JacobiCarleman.

- finite_wronskian derives the finite imaginary-part identity from the left boundary equation and the full three-term recurrence.
- summable_reciprocal_of_nonzero_solution shows that any nonzero square-summable nonreal solution forces reciprocal coefficient summability.
- eq_zero_of_not_summable_reciprocal excludes such solutions under Carleman divergence.
- paretoOffDiagonal_pos, paretoOffDiagonal_reciprocal_lower, and paretoOffDiagonal_not_summable_reciprocal verify the concrete coefficients sqrt((n+1)(n+3))/2.
- pareto_solution_eq_zero specializes exclusion to those coefficients.

**Open formalization:** connect recurrence solutions to the deficiency spaces of the concrete operator. The scalar theorem does not assume a flux estimate; it proves one.

### Quantitative Pareto Carleman bounds

Source: [JacobiCarlemanQuantitative](Analysis/JacobiCarlemanQuantitative.lean).
Namespace: RiemannResearch.Analysis.JacobiCarleman.
Added December 10, 2026.

- prefixMass, prefixMass_succ, and prefixMass_nonneg retain the exact finite mass and its one-site increment.
- finite_flux_mass_bound derives the sharp two-coordinate mass bound from the existing exact Wronskian identity.
- paretoOffDiagonal_upper bounds a_n by (n+2)/2.
- pareto_two_step_mass_growth proves (N+2+4|Im z|) S_N <= (N+2) S_(N+2).
- pareto_even_mass_quadratic_lower proves S_(2m+2) >= ((m+2)(m+3)/6) S_2 whenever |Im z| >= 1.
- pareto_first_two_mass proves the exact identity S_2 = (1+(4/3)|z|^2)|x_0|^2 from the left boundary equation.
- pareto_deficiency_mass_lower proves S_(2m+2) >= (7/18)(m+2)(m+3)|x_0|^2 whenever |Im z| >= 1.

The finite estimates use only the concrete recurrence and boundary equation. They quantify the qualitative Carleman exclusion, including z=±i, without any RH or GUE hypothesis. They do not themselves construct the concrete unbounded operator or its spectral transform.

### Positive spectral moments and limits

Source: [PositiveSpectralMoments](Analysis/PositiveSpectralMoments.lean).
Namespace: RiemannResearch.Analysis.PositiveSpectralMoments.

- hankel_quadraticForm_eq and hankel_quadraticForm_nonneg prove every finite shifted Hankel identity and positivity for positive atoms.
- twice_hankel_det_two and hankel_det_two_nonneg give the exact two-by-two variance formula.
- resolvent_nonneg, resolvent_sub, resolvent_antitoneOn, and hasDerivAt_resolvent give finite resolvent properties.
- hankel_nonneg_of_tendsto and hankel_nonneg_of_atomic_approximation preserve all individual finite Hankel inequalities under pointwise moment convergence.

No conclusion identifies these atomic moments with the central coefficients of xi.

### Cyclic support preservation

Source: [CyclicSupportPreservation](Analysis/CyclicSupportPreservation.lean).
Namespace: RiemannResearch.Analysis.CyclicSupport.

- preserves_iff_seed_mem: a bounded operator commuting with a preserving family preserves its closed cyclic subspace exactly when it sends the cyclic seed into that subspace.
- preserves_iff_seed_residual_sq_eq_zero: orthogonal-projection residual formulation.
- residual_le_of_image_mem: approximation bound for the residual.

The closed-span and commutation conditions are explicit general hypotheses.

### Entire logarithmic-derivative rigidity

Source: [AnalyticLogDerivativeRigidity](Analysis/AnalyticLogDerivativeRigidity.lean).
Namespace: RiemannResearch.Analysis.LogDerivativeRigidity.

- quotient_hasDerivAt_zero and quotient_eq_on_open.
- entire_proportional_of_cross_on_open.
- entire_eq_of_cross_frequently.
- entire_eq_of_logDeriv_frequently.

These prove equality of normalized entire functions from logarithmic-derivative agreement on a set accumulating at a point. The frequent agreement, nonzero values where ratios are used, and analyticity are explicit.

## Conditional research reductions

### An exact zeta spectral determinant

Existing formal endpoints:
[positive product](RH/HilbertPolyaPositiveProduct.lean),
[coverage](RH/HilbertPolyaZeroTransfer.lean), and
[moving spectral limit](RH/HilbertPolyaMovingSpectralLimit.lean).

**Open:** construct an independently arithmetic positive self-adjoint operator with compact inverse and summable inverse-square eigenvalues.

**Open:** prove that its resolvent trace equals xi'/xi(1/2+y)/(2y) on a nonempty open interval y>1/2, or provide the existing completed-xi product identity.

**Open formalization:** connect the analytic-rigidity result to the trace-class determinant and its differentiability for this operator.

### Central Stieltjes moments

**Open:** prove both infinite Hankel positivity hierarchies for the actual Taylor coefficients of G'/G, where G(w)=Xi(i sqrt(w))/Xi(0), defined by its entire power series.

**Open formalization:** apply a proved Stieltjes representation theorem and the complex-analytic continuation argument to this concrete G. Finite atomic positivity alone does not supply the arithmetic coefficients.

### Exact Mellin support

**Open:** prove exact zero support leakage for the seed 1_[1,infinity)/x at positive shifts tending to zero.

**Open formalization:** construct Suzuki's Mellin multiplier, establish the seed's dilation cyclicity and the published innerness/support equivalence in Lean, then apply the abstract cyclic lemma.

The limit of leakage as the shift tends to zero is zero unconditionally; that limit is not the missing exact-support theorem.

### Spectral interpretation of the cutoff model

The paper calculation identifies the Jacobi spectral measure with Meixner–Pollaczek weight. This gives continuous spectrum on the real line and no point eigenvalues.

**Open formalization:** construct that polynomial unitary and prove the spectral identification in Lean.

**Not an RH provider:** the inverse-Gram projection and this Jacobi closure do not have the required zeta-zero point spectrum.
