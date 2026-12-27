# The signed surplus and the twin-prime goal

Mixed TP-06, paper-4268, reservation job-4269. The Lean module is [TwinDivisorSurplus](Analysis/TwinDivisorSurplus.lean), in the namespace `RiemannResearch.Analysis.TwinDivisorProgressions`.

## Established identities and equivalences

Use the cutoff of `TwinDivisorCutoff`. For a natural window endpoint X write

S(X) = measured X − signedError X (cutoff X) − leakage X.

* `correctedSurplus_exact` identifies S(X) with the true prime-only logarithmic pair weight once the cutoff is at most X + 1.
* `correctedSurplus_gap` gives a dichotomy for X ≥ 2 under that cutoff condition. S(X) is zero if there is no twin start in (X,2X]. Otherwise S(X) ≥ (log X)².
* `tp06_iff_corrected_positive` proves that the literal unbounded-prime statement is equivalent to strict positivity of S on arbitrarily large windows.
* `correctedSurplus_zero_of_not_twins` proves that failure of the goal forces eventual exact equality between the measured value and the sum of the two corrections.
* `tp06_iff_no_log_envelope` proves that the goal is equivalent to the absence of any real constant C with S(X) ≤ C log X eventually.

The statements use no analytic hypotheses. The equivalences are reductions of TP-06.

## Open

Prove that the actual S(X) exceeds zero on arbitrarily large windows, or rule out every eventual logarithmic upper bound independently. Under GRH, `measured_limit` estimates the discarded correction at scale X. A quantity of order (log X)² can be absorbed by an error of size o(X), so the estimate alone does not decide this strict inequality.
