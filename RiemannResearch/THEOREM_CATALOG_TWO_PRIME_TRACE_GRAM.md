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
* `norm_wave_term` gives the exact modulus of each term. For $|t|\le R$ and $0<\Re \rho<1$, `norm_wave_term_le` bounds it by $|c|e^{R/2}$. The bound is independent of the ordinate.
* `summable_wave`, `wave_uniformOn` and `continuous_wave` give absolute convergence at every time, uniform convergence on each $[-R,R]$ and continuity for summable reciprocal coefficients in the open strip.
* `continuous_zetaWave` uses `paired_reciprocal_summable` with both ordinate signs and the actual multiplicities. For **every** real $B$, `zeta_word_bound_iff` gives

  $$
  \big(\forall a,b\in\mathbb Z,\ |\mathrm{zetaWave}(a\log 2+b\log 3)|\le B\big)
  \iff \big(\forall t\in\mathbb R,\ |\mathrm{zetaWave}(t)|\le B\big).
  $$

  Both results are unconditional. The equivalence leaves the bound itself to prove.
* `zeta_zero` evaluates the actual zeta trace at time zero, counting multiplicities.
* `subtract_endpoints` gives the rational identity behind affine interpolation in the Mellin variable.
* `wave_on_line`, `mass_bound` and `gram` give the positive-frequency measure representation and all finite quadratic forms for summable critical-line data.
* `no_prime_excess` compares a common admissible family on the same data and scale.

## Conditional research reductions

* `uniformContinuous_wave_on_line` gives uniform continuity on the whole real line for summable critical-line data. `uniformContinuous_zetaWave` uses RH. `uniformContinuous_character_wave` uses Dirichlet GRH for the chosen summable family of strip zeros.
* `uniformContinuous_of_erh` gives both conclusions from the [GRH section’s field hypothesis](https://rh-grh-simplicity-gue-hardy-littlewood.dreamymeter1.chatgpt.site/grh#fields) `FieldLines` and the character family assumptions. Supply `field_lines c h` from the comparison below or use `AllConductorPrimorial.fieldLines_of_dedekind (AllConductorPrimorial.continued_of_openAI main)` with the statement of [OpenAI’s `dedekindZeta_criticalLine`](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean). That upstream proof is external to this project.
* `zeta_bound` uses RH. `character_gram` uses Dirichlet GRH, strip membership and summability for the chosen zero family.
* `line_of_mellin` obtains the critical line from the two-prime test under continuity, reflection, strip membership, positive multiplicities, the nonzero residue formula and continuation from the bounded trace.
* `rh_iff_zeta_word_bound_of_mellin` specializes the converse to actual zeta zeros at $B=\mathrm{reciprocalConstant}$. It supplies continuity, reflection, strip membership and positive multiplicities internally. The equivalence with RH depends on the two analytic inputs below.
* `field_lines` and `transfer` need a concrete `Comparison` and `PrimeTarget`. The latter is the off-line field zero to prime excess implication.
* `of_dedekind_theorem` accepts the entire pole-cleared Dedekind statement explicitly and yields RH, Dirichlet GRH and the zeta two-word determinant bound.

## Open in the local Lean project

* Instantiate the upstream comparison and prime-excess inputs or import the checked Dedekind theorem through a compatible dependency.
* For the zeta converse, exhibit one transform satisfying both `hres` (the specified residues to the right of the line) and `hcont` (a continuous extension near each such point, agreeing on a punctured neighborhood, given the global bound).
* Construct the full completed character rows, prove their coefficient summability and remaining Mellin hypotheses, and prove the translated distribution argument for strict positivity.
* The site’s cyclic reconstruction and its multiplicity formula are paper results.

The module checks the transitive axioms of its named results. No theorem here asserts unconditional RH or GRH without the external inputs.
