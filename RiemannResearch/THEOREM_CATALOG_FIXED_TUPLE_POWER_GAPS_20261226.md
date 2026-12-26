# Power gaps and finite interval counts

[FixedTupleNormalization](Analysis/FixedTupleNormalization.lean) proves
`FixedTuple.pow_gap_lower`. For real `0 ≤ x ≤ y` and natural `m`, the
difference of the `(m+1)`-st powers is at least `(m+1) x^m (y-x)`.

`FixedTuple.intervalPower_count_mul_le` applies this inequality to a
nonempty finite set of natural bases whose `(m+1)`-st powers lie in
`(L,U]`. The interval length bounds `(|s|-1)(m+1)(min s)^m`.
Neither result takes a zeta hypothesis. The square-root specialization,
tuple normalization and signed Abel transfer remain separate.
