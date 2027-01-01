# Two-prime trace Gram test

[Lean source](Analysis/TwoPrimeTraceGram.lean) in
`RiemannResearch.Analysis.TwoPrimeTraceGram`.

The spectral inputs are the all-sign, occurrence-weighted reciprocal pairs.
The observation times are signed integer combinations of log 2 and log 3.
See the Hilbert–Pólya section of the research site and the two FMZ drafts.
The external arithmetic references are [OpenAI’s December 11 paper](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026),
Lemma 3.3, Theorem 4.2, Lemma 4.3, (5.1), Theorems 5.5–5.6, and the
[upstream formal statements](https://github.com/openai/math/blob/main/lean/docs/384.md).

## Established identities and general implications

* `dense_words` and `word_bound_iff` transfer a continuous norm bound from the two generators to the whole line.
* `zeta_zero` evaluates the actual zeta trace at time zero, counting multiplicities.
* `subtract_endpoints` gives the rational identity behind affine interpolation in the Mellin variable.
* `wave_on_line`, `mass_bound` and `gram` give the positive-frequency measure representation and all finite quadratic forms for summable critical-line data.
* `no_prime_excess` compares a common admissible family on the same data and scale.

## Conditional research reductions

* `zeta_bound` uses RH. `character_gram` uses Dirichlet GRH, strip membership and summability for the chosen zero family.
* `line_of_mellin` obtains the critical line from the two-prime test under continuity, reflection, strip membership, positive multiplicities, the nonzero residue formula and continuation from the bounded trace.
* `field_lines` and `transfer` need a concrete `Comparison` and `PrimeTarget`. The latter is the off-line field zero to prime excess implication.
* `of_dedekind_theorem` accepts the entire pole-cleared Dedekind statement explicitly and yields RH, Dirichlet GRH and the zeta two-word determinant bound.

## Open in the local Lean project

* Instantiate the upstream comparison and prime-excess inputs or import the checked Dedekind theorem through a compatible dependency.
* Construct the full completed character rows, prove the analytic hypotheses of `line_of_mellin` for those rows, and prove the translated distribution argument for strict positivity.
* The site’s cyclic reconstruction and its multiplicity formula are paper results.

The module checks the transitive axioms of its named results. No theorem here asserts unconditional RH or GRH without the external inputs.
