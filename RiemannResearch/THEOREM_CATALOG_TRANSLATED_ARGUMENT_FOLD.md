# Translated zeros and the Selberg residual

The declarations below are in `RiemannResearch.Analysis.TranslatedArgumentFold`.

## Established finite estimates

- `lattice_cell_integral` gives the exact Jacobian when a unit interval of translations sweeps the height cell from `k / α` to `(k + 1) / α` for positive `α`.
- `latticeFold_sq_on_cells` proves square integrability and the Cauchy–Schwarz bound over any finite selection of cells. `latticeFold_sq_le` bounds that sum by the integral over the covering rectangle. Empty selections and cells omitted from the selection are included.
- `translated_difference_sq_le` transfers square estimates to differences. `periodic_arc_sq_le` bounds every translated increment of a unit-periodic function by four times its one-period square integral.
- `tendsto_signed_error_of_dense_tests` extends convergence to a full metric test space when the errors have an eventual uniform Lipschitz bound and converge on a dense test class.

## Conditional research reduction

`actual_argument_residual_fold_sq_le` transports an interval square-error bound for the actual multiplicity-weighted count/gamma argument and a continuous polynomial to its lattice fold. `subtract_bounded_fold_sq_le` and `actual_argument_fold_sq_le` transfer the bound to the full argument with an additional uniform bound on the folded polynomial.

| Analytic obligation for a zeta application | Lean provider status |
| --- | --- |
| Selberg's dyadic square approximation by a signed prime sine sum, in the count/gamma convention | Open. Selberg (1946), Theorem 4, is the external analytic input. |
| Prescribed-frequency bound for the prime polynomial on the selected lattice | Open. It is passed explicitly to `actual_argument_fold_sq_le`. |
| Identification of the circular signed error with pairing against a derivative, its uniform dual bound, and polynomial convergence and density in the intended test norm | Open. `tendsto_signed_error_of_dense_tests` proves the implication from the stated hypotheses. |
