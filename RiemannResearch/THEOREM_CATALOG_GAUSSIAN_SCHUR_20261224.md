# Gaussian squared-weight Schur correction

In `Analysis/GaussianSchurCorrection.lean`, `PrimeAiryZS05.schur_correction`
takes finite real matrices with XᵀXC = I, XᵀY = YᵀX = A and Y − XCA = rhᵀ.
It gives YᵀY − ACA = h(rᵀr)hᵀ and the corresponding trace difference
tr(CYᵀY) − tr((CA)²) = tr((rᵀr)(hᵀCh)). Repeated rows are allowed.

The rational-weight rank-one factorization and an independent arithmetic
estimate for the residual remain separate obligations.
