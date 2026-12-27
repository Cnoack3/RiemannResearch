# Signed covariance for two replacement errors

[PrimePhaseKMT](Analysis/PrimePhaseKMT.lean) records the finite identities
for Mixed KA-02 paper-1132. The theorem `eigen_discrepancy_cross_identity`
uses only the difference of the squared eigenvalues. Given
$a^2=1+r$, $b^2=1-r$, and $a+b>0$, `eigen_discrepancy_covariance` gives
the diagonal coefficient $2-(a+b)$ and the cross coefficient
$-(2-(a+b))r/(a+b)$. The theorem `eigen_discrepancy_overlap` keeps
the signed term in the exact quadratic form for arbitrary real inputs.
The probabilistic coupling and uniform passage bounds remain separate.
