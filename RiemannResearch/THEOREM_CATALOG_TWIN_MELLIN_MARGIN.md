# Sparse twin-prime detection by a signed Mellin moment

See [the argument](Analysis/TwinMellinMargin.md) and [the module](Analysis/TwinMellinMargin.lean) in `RiemannResearch.Analysis.TwinMellinMargin`.

## Established

- `corrected`, `moment_split`, `balance` and `from_jumps` express the two rows in the finite test, correct the contribution of proper powers and preserve the signed score.
- `mass_nonneg` and `witness` turn any positive mass into an actual pair. `factorial_bound`, `log_band` and `twin_contribution` bound a single prime pair from below at the integer part of the logarithm of its lower member.
- `infinite_iff` gives a two-way criterion with any eventually positive threshold at most the explicit margin. `exact_test` specializes to the actual centered row and its exact linear correction. These statements do not depend on RH or GRH.

## Conditional research reduction

- `endpoint` replaces the linear correction by an elementary threshold. `locate` localizes a successful index. **Open in Lean** is the one-body estimate that the deficit is eventually positive and at most the stated margin. Section 3 of the note supplies a paper proof via three residues.
- **Open in Lean and on paper** is the actual lower bound at arbitrarily large indices in (2). The equivalences prove no instance of TP-06, TP-02 or TP-05 in their full generality.
