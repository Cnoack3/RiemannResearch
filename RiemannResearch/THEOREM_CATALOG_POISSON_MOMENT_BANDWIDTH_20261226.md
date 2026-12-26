# Poisson moment and common bandwidth

Mixed Research ZS-02, paper-2668. The module `RiemannResearch.Analysis.PoissonMomentBandwidth` proves finite inequalities over the reals.

- `poisson_row` bounds the pure power and the first mixed term for a single label.
- `poisson_pairs` sums this inequality over distinct ordered labels and allows a nonnegative remainder in the full kernel sum.
- `poisson_leakage` bounds the off-diagonal contribution from the pair estimate at order at least four.
- `poisson_band` and `poisson_common_band` give the strict threshold for one and both signs when the squared bandwidth-scale product is at least 400 times the count.

The application to zeta zeros is conditional. Open steps include the analytic moment bound at logarithmic order, the integrated pair estimate, the diagonal bounds and their application to actual zeros. No simplicity, GUE or prime-pair conclusion is asserted.
