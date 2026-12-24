# Signed cofactor finite envelopes

Supporting TP-05 algebra; the analytic prime-pair asymptotic is not proved by these declarations.

- `TPSignedCofactor.normalized_root_abs_le_one`: for real roots in [0,1/2] and evaluation points in [0,1], the normalized factor has absolute value at most one.
- `TPSignedCofactor.normalized_root_product_bound`: finite product version for any finite index set, including repeated root values.
- `TPSignedCofactor.signed_square_envelope`: for -M ≤ v ≤ 0, |g| ≤ B and 0 ≤ M, the resulting signed cofactor v g² lies in [-M B²,0].

- `TPSignedCofactor.alternating_coefficient_l1` (paper-296): absolute coefficient sum equals the signed sum at -1 under the explicit alternating sign premise. Establishing the sign premise and analytic filter estimates remains separate.

The statements are deterministic; no RH, GRH, GUE, simplicity or Hardy–Littlewood assumption. Applying the algebra to the arithmetic filter requires separate coefficient, sieve, endpoint and marginal estimates.
