# Gaussian squared-weight Schur correction

In `Analysis/GaussianSchurCorrection.lean`, `PrimeAiryZS05.schur_correction`
takes finite real matrices with XᵀXC = I, XᵀY = YᵀX = A and Y − XCA = rhᵀ.
It gives YᵀY − ACA = h(rᵀr)hᵀ and the corresponding trace difference
tr(CYᵀY) − tr((CA)²) = tr((rᵀr)(hᵀCh)). Repeated rows are allowed.

The factorization interface now accepts any finite number of columns.
In `Analysis/GaussianRationalSchur.lean`, all names below are in `PrimeAiryZS05`.

* `quotient_upper` and `rational_division` construct a triangular polynomial quotient.
  `schur_of_division` and `rational_schur` turn division into the residual, Gram
  and trace identities in `SchurIdentities`. Its `scalar` theorem expands rank one.
* `squared_ordinate_schur` covers 3/(1+y). `gaussian_schur` treats t=q/(q+x²)
  and κ/(1+x²), with evaluation at q/(q−1). These use arbitrary row amplitudes
  and a finite right Gram inverse, with no distinctness hypothesis.
* `quadratic_division` and `ordinary_ordinate_schur` keep two columns for powers of x.
* `trial_identity` and `trial_bound` give exact least squares and its trial bound.
  `compression_traces` moves both traces to row space. `copy_defect_split`
  splits the deficit for nested orthogonal projections and a symmetric weight
  commuting with the larger projection.

[Analysis and arithmetic target](GAUSSIAN_RATIONAL_SCHUR.md) (paper).
**Open** — An independent cofinal arithmetic lower bound
tr(G⁻¹B) ≥ p₂ − o(1) for the actual signed moments. Vanishing of the
Schur correction alone is compatible with multiple zeros.
