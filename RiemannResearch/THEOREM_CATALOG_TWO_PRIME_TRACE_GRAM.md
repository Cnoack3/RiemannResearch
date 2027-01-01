# Two-prime trace Gram test

[Trace and signed terms](Analysis/TwoPrimeTrace.lean) and
[Gram test](Analysis/TwoPrimeTraceGram.lean) in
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

  Both results are unconditional. For the optimal choice of $B$ see the sharp bound below.
* `zeta_zero` evaluates the actual zeta trace at time zero, counting multiplicities.
* `zetaWave_re_neg` pairs the zero at $β+iγ$ with $1-β+iγ$ and proves evenness of the real trace. With $a+ib=m_ρ/[ρ(1-ρ)]$ and $u=(β-1/2)t$, `zetaWave_deficit` gives the exact identity

  $$
  \Re W(0)-\Re W(t) =
  \sum_ρ a(1-\cos(γt)) -
  \sum_ρ \big[a(\cosh u-1)\cos(γt)-b\sinh u\sin(γt)\big].
  $$

  `traceCoeff_re_nonneg` gives $a≥0$ throughout the strip. The two sums converge absolutely by `summable_cosineLoss` and `horizontalCorrection_hasSum` with `paired_reciprocal_summable`. The second summand vanishes on the critical line by `horizontalCorrection_zero`.
* `zetaWave_upper_with_correction` drops only the nonnegative cosine loss. It gives $\Re W(t)≤\mathrm{reciprocalConstant}+\sum_ρ\mathrm{horizontalCorrection}(t,ρ)$ unconditionally. The right hand side still depends on $t$.
* `subtract_endpoints` gives the rational identity behind affine interpolation in the Mellin variable.
* `wave_on_line`, `mass_bound` and `gram` give the positive-frequency measure representation and all finite quadratic forms for summable critical-line data.
* `no_prime_excess` compares a common admissible family on the same data and scale.

## The zeta Mellin criterion

[TwoPrimeZetaMellin.lean](Analysis/TwoPrimeZetaMellin.lean) uses the same
namespace and supplies both analytic inputs to `rh_iff_zeta_word_bound_of_mellin`.
For each distinct actual zero $\rho$ let $c_\rho=m_\rho/(\rho(1-\rho))$,
including its analytic multiplicity. Define

$$
R(s)=\sum_\rho \frac{c_\rho}{s-\rho},
\qquad F(s)=\int_0^\infty e^{(1/2-s)t}\,\mathrm{zetaWave}(t)\,dt.
$$

* `zetaResolvent_meromorphic` and `zetaResolvent_residue` give meromorphicity of $R$ and the punctured limit $(s-\rho)R(s)\to c_\rho$ at **every** actual zero. Local finiteness isolates its term, and the remaining series converges normally near the center.
* `zetaMellin_initial` proves integrability and $F(s)=R(s)$ for $\Re s>1$. The absolute integral of each summand is $|c_\rho|/(\Re s-\Re\rho)$, so the sum is dominated by $\sum_\rho |c_\rho|/(\Re s-1)$.
* Given any uniform bound on the trace for $t>0$, `zetaMellin_analytic` proves that $F$ is holomorphic for $\Re s>1/2$. The meromorphic identity principle applied to $F-R$ gives `zetaResolvent_continuation`, equality on a punctured neighborhood of each point there. `zetaResolvent_extension` supplies exactly the required continuous extension under the original bound.

These steps require no critical-line assumption. The unconditional equivalences
`rh_iff_zeta_word_bound` and `rh_iff_zeta_bound` give, with $C=\mathrm{reciprocalConstant}$,

$$
\mathrm{RH}
\iff \big(\forall a,b\in\mathbb Z,\ |\mathrm{zetaWave}(a\log 2+b\log 3)|\le C\big)
\iff \big(\forall t\in\mathbb R,\ |\mathrm{zetaWave}(t)|\le C\big).
$$

The Mellin proof of the equivalences is independent of the tensor comparison.

## Sharp bound

[TwoPrimeZetaBound.lean](Analysis/TwoPrimeZetaBound.lean) uses the
[local port](OAI/README.md) of OpenAI’s proof. The four inputs
`Primes.primeTarget`, `hasDigitPrimes`, `arithmeticBound` and
`gainLowerBound` feed `critical_line_of_comparison`. The rational case
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` then supplies
the critical-line fact used in `zeta_bound`.

* `zetaWave_bound` gives the bound at every real time.
* `zeta_word_bound` specializes it to every signed integer pair.
* `zeta_word_max` proves that $C$ is the greatest element of the set of trace norms at the two-prime times. Equality holds at $(0,0)$ by `zeta_zero`.
* `zeta_word_det_nonneg` proves the two-point Gram determinant is nonnegative.
* `correction_vanishes` specializes the proved Dedekind statement to each actual zero over the rationals. The factor $s-1$ is nonzero in the strip.
* `zetaWave_cosine_gap` gives the exact deficit at every real time. With $a_ρ=\Re(m_ρ/[ρ(1-ρ)])$,

  $$
  C-\Re W(t)=\sum_ρ a_ρ(1-\cos(t\Im ρ))\ge 0.
  $$

* `zeta_word_upper` proves the existential upper bound in `rh_iff_zeta_word_upper`. The stronger `zeta_word_upper_sharp` proves that $C$ is the least admissible bound for strictly positive words. The empty word is excluded. Continuity and density give positive words arbitrarily close to the peak at zero.

These statements have no RH, ERH or GRH premise. The module checks the
transitive axioms of the rational specialization and the results above
against `propext`, `Classical.choice` and `Quot.sound`.

A separate Lean 4.34.1 verification used the same
[trace definitions](Analysis/TwoPrimeTrace.lean), [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
and 1,017 unmodified modules from [OpenAI math](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI).
It obtained the least bound in the form $\Re W(0)$ and replayed 61,043 safe,
total declarations over Mathlib. The SHA-256 digest of its
`TraceProof/UpperBound.lean` is
`e1850ed4e7216ac507efcc6501c1ac18711c47568c81b9d21aa03b55fa9204ba`.
Both proofs use the arithmetic comparison.

## One-sided observations at positive times

[TwoPrimeZetaOneSided.lean](Analysis/TwoPrimeZetaOneSided.lean) gives
`rh_iff_zeta_word_upper` and `rh_iff_zeta_word_lower`. Write
$W=\mathrm{zetaWave}$ and $D_+=\{a\log 2+b\log 3:a,b\in\mathbb Z\}\cap(0,\infty)$
for the positive observation times. Then

$$
\mathrm{RH}
\iff \exists B\in\mathbb R\ \forall t\in D_+,\ \Re W(t)\le B
\iff \exists L\in\mathbb R\ \forall t\in D_+,\ L\le\Re W(t).
$$

Each criterion uses a single bound with an unspecified constant.
`zeta_word_excursions` gives both strict excursions at positive words if RH fails.

Conjugation preserves analytic multiplicities, so $W(t)$ is real.
The exact moment identity and its unconditional estimate are

$$
\frac{1}{n!}\int_0^\infty t^n e^{-t} W(t)\,dt
=\sum_\rho \frac{c_\rho}{(3/2-\rho)^{n+1}},
\qquad
\left|\sum_\rho \frac{c_\rho}{(3/2-\rho)^{n+1}}\right|
\le \frac{\sum_\rho |c_\rho|}{4^{n+1}}.
$$

The estimate uses $20<(\Im\rho)^2$. An upper bound on the dense positive
words extends by continuity to every $t>0$. After increasing $B$ to be
nonnegative, $|W|\le 2B-W$. A lower bound gives the other sign.
Summing the resulting absolute moment estimates with coefficients $q^n/n!$
for $0\le q<1$ proves integrability of $e^{-(1-q)t}|W(t)|$.
This suffices for holomorphy on $\Re s>1/2$, where the resolvent residues
then exclude any poles. The sharp absolute bound above gives both one-sided
bounds since $|\Re W(t)|\le |W(t)|$.

## Character Mellin converse without the tensor comparison

[TwoPrimeMellinSpectrum.lean](Analysis/TwoPrimeMellinSpectrum.lean) factors out
the local separation, residue, absolute integration, holomorphy and continuation
proofs used by both the zeta and Dirichlet tests. A `MellinSpectrum` carries a
reflected locally finite configuration of open-strip points with positive
orders and summable reciprocal weights. The theorem `line_of_word_bound`
uses any finite norm bound on its signed words.

[TwoPrimeDirichletMellin.lean](Analysis/TwoPrimeDirichletMellin.lean) constructs
`characterSpectrum χ` for every positive modulus. It gives
`stripLine_iff_word_bounded` and `stripLine_iff_word_det` separately for each
character, principal or imprimitive included. In particular,
`grh_iff_primitive_word_bounded` gives

$$
\mathrm{GRH} \iff
\forall\chi\text{ primitive}\ \exists B_\chi\in\mathbb R\
\forall m,n\in\mathbb Z,\quad
|\Phi_\chi(m\log 2+n\log 3)|\le B_\chi .
$$

No bound uniform in conductor is required. The signed words are dense.
A bound makes the Mellin integral holomorphic to the right of the critical
line. At a strip zero the meromorphic resolvent has residue
$m_\rho/[\rho(1-\rho)]$. This is nonzero even at a multiple zero.
Agreement of the two transforms eliminates all right-hand poles, and
reflection deals with the other half. The equivalence
`grh_iff_character_word_det` gives the all-level determinant test.

For $|\Im\rho|\ge 1$ the elementary comparison
$1+| (\rho-1/2)/i |^2 \le 3|\rho(1-\rho)|$ gives a summable majorant
by the unit-window count. The remaining window is finite. This proves
absolute convergence before imposing any critical-line condition.

## Dirichlet GRH and the full two-prime Gram matrices

[TwoPrimeDirichletGram.lean](Analysis/TwoPrimeDirichletGram.lean) uses the
[ported tensor comparison](OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
with no field-line or character-line hypothesis. Its conclusions concern all
Dirichlet characters over ℂ at every positive modulus.

* `tensor_field_lines` applies the pole-removal and continuation uniqueness
  adapters to the proved Dedekind theorem. `tensor_dirichlet_grh` uses the
  cyclotomic factorization in `AllConductorPrimorial.of_openAI_erh`.
* `CharacterZero χ` indexes distinct open-strip zeros of the actual L-function.
  `characterCoeff χ` includes their analytic orders. Both signs of height
  and any real zero are included. `character_line` and `characterCoeff_eq`
  identify the ordinates on the line and their positive reciprocal weights.
* `characterCoeff_summable` proves absolute summability using the unit-window
  count, the reciprocal-square majorant and the conductor-one zeta sum.
  Passage to any imprimitive presentation preserves the analytic orders.
  `characterWave_summable` and `characterWave_uniformContinuous` apply to
  the full trace. `characterWave_modOne` identifies it with `zetaWave`.
* `characterWave_kernel` and `characterWave_zero` identify the spectral
  representation and its total mass. `characterWave_bound` gives the
  bound for every real time. `character_word_det_nonneg` gives

  $$
  (\Re\Phi_\chi(0))^2 - |\Phi_\chi(m\log 2+n\log 3)|^2 \ge 0.
  $$

* In [OrdinateGramMatrix.lean](Analysis/OrdinateGramMatrix.lean),
  `infinite_form_hasSum` identifies the complex quadratic form with the
  sum of nonnegative squared amplitudes. `infinite_matrix_posSemidef`
  yields Mathlib's Hermitian matrix predicate. `character_matrix_posSemidef`
  applies to any finite family of real times, including repeated times.
  `zeta_word_matrix_posSemidef` applies to signed words at level one.
* `tensor_two_prime` concludes RH, Dirichlet GRH and the two determinant
  inequalities without analytic or arithmetic premises. The RH component
  applies the independent zeta Mellin converse to the tensor-derived bound.
  The character component applies the analogous determinant converse. The
  tensor comparison establishes the forward bounds via the field theorem.

## General interfaces and separate questions

The earlier reductions remain available for alternative inputs. The abstract
`Comparison` and `PrimeTarget` in `transfer` describe an alternative interface.
The verified tensor application uses the upstream finite comparison directly.
The generic `of_dedekind_theorem` accepts the statement now proved in the port.
`uniformContinuous_of_erh` and `character_gram` remain usable for arbitrary
summable families of strip zeros. The full character results above discharge
these hypotheses for the actual zeros with their analytic orders.

## Open in the local Lean project

* The translated distribution proof of strict positivity for distinct times.
* The site’s cyclic reconstruction and its multiplicity formula are paper results.
