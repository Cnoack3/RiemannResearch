# Shared-sample width in finite zeta simplicity tests

[SharedKernelSamples](Analysis/SharedKernelSamples.lean) uses the namespace
`RiemannResearch.Analysis.SharedKernelSamples`.

- `width_balance` gives the exact weighted energy less the shared-node width
  with both signed boundary terms, cell slack and overlap credit. All three
  sequences are real and the number of cells can be zero.
- `width_budget` bounds the width by ε times the weighted energy when
  u₀ = zₙ = 0, uᵢ₊₁ ≥ 0 and uᵢ + uᵢ₊₁ ≤ ε dᵢ at every cell i < n.
  The finite calculation requires no zeta hypothesis.
- `signed_endpoint_tail` gives finite summation by parts for arbitrary
  real sequences t and T and terminal coefficient B. It retains the initial
  term −t₀T₀, all signed differences and the final (tₙ+B)Tₙ₊₁.
- `product_difference` splits b d − a c into −(a − b)d + a(d − c).
- `product_variation` bounds the absolute change by (a − b)d + a(d − c)
  when 0 ≤ b ≤ a and 0 ≤ c ≤ d. This retains both changes in the
  endpoint factors and requires no analytic assumptions.

## Finite CY estimates

[SharedKernelMesh](Analysis/SharedKernelMesh.lean) continues the same
namespace. The [derivation and sampling notes](Analysis/SharedKernelMesh.md)
give the analytic specialization and the tail obstruction.

- `product_difference_inner`, `product_variation_inner`, `product_saving`
  and `product_drop` give the inner cell identity, cost, exact saving
  2(a−b)(d−c) and one-sided drop bound.
- `product_bv_inner`, `product_bv_balance`, `product_bv` and
  `signed_product_bv` give the finite variation certificates.
  The improvement over the endpoint majorant is 2Σ(cₙ−cᵢ)(aᵢ−aᵢ₊₁).
- `signedScore_eq`, `signedScore_error` and `signedScore_budget` preserve
  the terminal ray and give nonuniform and uniform node budgets.
  `signedScore_slabs`, `signedScore_gap`, `signedScore_strict` and
  `signedScore_truncation` separate horizontal, kernel and final errors.
- `signedScore_relative`, `downMass_le` and `relative_deficit` give
  (1+ε)(L−R) < Û+2εL under the stated finite comparisons, ε in [0,1).
- `trial_gap`, `trial_change`, `trial_box`, `trial_width` and
  `trial_budget` keep both signed boundaries, the log correction for
  variable shifts, the shared-width credit and the final moment remainder.

## Actual positive zeta zeros

[SharedKernelSimplicity](Analysis/SharedKernelSimplicity.lean) defines
`cutoffExcess` using the actual positive cutoff and every extra copy.
`cutoffExcess_balance`, `repeat_cost` and `simple_iff_cutoffExcess`
are unconditional. The last criterion uses arbitrarily large positive H.

**Conditional research reductions.** `cutoff_signed` and `cutoff_trial`
bound the actual finite excess under explicit CY transfer, cell and
observation hypotheses. They do not assume successful mesh scores.

Open. Supply the CY analytic transfer and certified inputs on growing
meshes. Obtain independently at unbounded H a signed relative score
Û+2εL⁺ ≤ (1+ε)/H² or a corrected trial deficit ≤ 1/H².
The sampling and truncation discussion is on paper beyond the finite
inequalities named above.

## Sparse signed tests

[SharedKernelSparse](Analysis/SharedKernelSparse.lean) and the
[profile and sampling proof](Analysis/SharedKernelSparse.md) continue
the namespace above.

- `extra_summable`, `cutoff_tendsto_full` and `cutoff_le_full`
  establish the finite-to-infinite excess transfer for actual zeta zeros
  without any CY or RH assumption. Under RH, `full_zero_iff` identifies
  vanishing of the full excess with global simplicity.
- `SignedMesh.price_balance`, `price_floor`, `horizontal_floor` and
  `price_upper` retain the signed observation slack. The full horizontal
  loss J is charged even when the relative error approaches one.
- `repeat_blocks` and `simple_of_sparse` use only the one-sided CY
  transfer at the tested heights. `SignedMesh.cell_count` gives a finite
  lower bound on the mesh size from the lower masses of a subdivision.

**Conditional research reductions.** For an admissible family with
the full CY moment identity and arbitrarily small approximation errors,
`CYFamily.price_glb` gives the sharp infimum. `within` reaches full excess
plus any prescribed inverse-square tolerance. `sparse_iff_every` compares
the two height quantifiers within a common family and `sparse_iff_simple`
identifies success with simplicity under RH. `superquadratic` requires
the stated subdivision hypothesis. Its measurable-profile justification
is given on paper. `all_heights_of_lowerMoment` gives a sufficient
positive-coefficient test with no prescribed rate.

Open. Supply the zeta CY transfer and establish that the observed positive
lower moment can approach L from below with certified upper enclosures.
The sparse inequality and global simplicity have not been proved.
