# Rational-rank FMZ small-frequency bounds and the native prime array

## Status

This is a source-only audit of commit `c780cc3e833cca495ac207e46fb9b7bbb35a4c61`, parent `b79c543274c41ad6513c7b48ab04653c4edd8bcd`, titled **Bound critical FMZ small-frequency mass at the rational-rank exponent**. The actual diff and relevant consumers were inspected. No Lean jobs, source changes, remote mutations, or new verification were performed for this audit. It does not assert a separate exact-SHA verification receipt for `c780`; any verification claim belongs to the root's integrated checkpoint and its retained evidence.

The commit adds `RiemannResearch/Analysis/FMZLinearSpacing.lean`, exposes an existing lattice linear-growth lemma, imports the new module, and updates the theorem catalog. It adds a substantially stronger arithmetic small-frequency input. It does not itself add a whole-row FMZ rate for a growing dictionary, a Brownian coupling, or an Airy-sheet comparison theorem.

## 1. The new source theorems

For an angular frequency direction `α : Fin d → ℝ`, define
\[
D_\alpha(X)
=\sum_{\substack{k\in\mathbb Z^d\\0<|2\pi k\cdot\alpha|\le e^{-X}}}
  (1+\|k\|_\infty)^{-d-2}.
\]

Let `m` be the rational rank of the coordinates of `α`. The new bound is
\[
D_\alpha(X)=O(X^{-m-2}),
\]
provided every nonzero frequency satisfies the linear exponential lower bound
\[
|2\pi k\cdot\alpha|\ge e^{-M\|k\|_\infty}
\]
for some nonnegative `M`.

For a fixed vector of positive integer bases, the existing rational-spacing theorem supplies this lower bound unconditionally. Repeated bases, base 1, and multiplicative relations are allowed. Exact zero frequencies are excluded from `D`; the uniform-convergence proof explicitly handles rational rank zero.

For `d` distinct prime bases, the frequency map is injective and the conclusion is
\[
X^2D_p(X)=O(X^{-d}).
\]

This improves the older consequence in `FMZPrimeSmallFrequencyMass.eventually_distinct_prime_scaled_small_mass`, whose bound on the same scaled mass is
\[
O\big((1+\log X)^{2+2\delta}X^{-2\delta}\big),
\qquad \delta=d/(d+4).
\]

These are upper bounds. No matching lower bound or sharpness claim is added. In particular a rank-one discrete frequency image can have no nonzero frequencies in the indicated region once `X` is sufficiently large.

## 2. Exact constant and threshold exposed by the proof

In the injective-frequency theorem, the source chooses
\[
S_d=\sum_{k\in\mathbb Z^d}(1+\|k\|_\infty)^{-d-2},
\qquad
C_{d,M}=(12M)^{d+2}S_d+1.
\]

Equivalently, the Lean proof writes
`(4 * M) ^ (d + 2) * ((3 : ℝ) ^ (d + 2) * S) + 1`.

The inequality
\[
X^{d+2}D_v(X)\le C_{d,M}
\]
is proved for every
\[
X>2\log 2+1.
\]

The threshold is universal for this packing step. The public declaration packages the result as an existential constant and an eventual bound, so extracting a public explicit-constant consumer is still a separate implementation task.

For distinct prime bases, the proof instantiates the spacing constant with
\[
M=1+\sum_{i<d}\log p_i.
\]

For directions with relations, the adapted integer-coordinate proof also introduces the norm of a section into the original lattice and the constants from `FMZEndpointQuotient.compare_inverse_masses`. Their dependence on a varying dictionary is not quantified by the new public theorem.

## 3. Growing-dictionary consequence: mathematical inference, not formalized

The explicit proof suggests the following consumer for a varying distinct-prime dictionary:
\[
X^2D_{p(T)}(X)
\le
\frac{(12M_T)^{d_T+2}S_{d_T}+1}{X^{d_T}},
\qquad X>2\log2+1.
\]

**The following growth argument is an unformalized mathematical inference. It is not a declaration added by this commit or by this audit.**

On the native cubic schedule,
\[
n(T)=\lfloor(\log\log T)^{1/5}\rfloor,
\qquad m(T)=n(T)^3,
\qquad d_T=3n(T)m(T)=3n(T)^4.
\]
The existing elementary first-prime bound gives
\[
M_T\le1+d_T^2.
\]
Sup-norm shell counting gives
\[
S_d\le1+2^d.
\]
Indeed the shell of norm `r ≥ 1` has at most `(2r+1)^d` lattice points, hence contributes at most `2^d/(r+1)^2`; the sum of these reciprocal squares is at most one.

It follows that
\[
\log C_{d_T,M_T}=O(d_T\log(d_T+1)),
\]
and elementary growth comparisons yield
\[
\frac{C_{d_T,M_T}}{(\log T/4)^{d_T}}\longrightarrow0.
\]

Thus the explicit arithmetic estimate has ample room to control the very-small-frequency mass along the native schedule. The fixed-dictionary existential theorem cannot simply be substituted with a varying dictionary: a formal consumer must expose its constants and prove the displayed growth estimates.

Relevant existing schedule source:

- `RiemannResearch/Analysis/PrimePhasePassageSchedules.lean:29`, `rowCount`;
- `:34`, `dimension`;
- `:36`, `cutoff`;
- `:120`, `characterBudget_le`;
- `:253`, `fejer_mode_count_tendsto_zero`;
- `RiemannResearch/Analysis/PrimeOrbitMarginalTransfer.lean:18`, `cubic_schedule_limits`.

## 4. Consequences and limits for the FMZ-to-Airy route

`RiemannResearch/Analysis/FMZRealSignedEstimate.lean:19`, `eventually_real_signed_estimate`, separates the signed error into:

1. A clipped signed-frequency term;
2. A near-zero term;
3. A remaining critical-rate term.

After Cauchy–Schwarz on the critical Sobolev unit ball, the second term has the form
\[
A_\alpha\log T\sqrt{D_\alpha(\log T/4)}.
\]
For a fixed direction of rational rank `m`, the new bound makes this term
\[
O((\log T)^{-m/2}).
\]

The other terms remain. `FMZPrimeAdaptiveRate.lean` is unchanged by this commit. Its fixed-dictionary rate must not be silently upgraded to a whole-row rational-rank rate on the strength of the new small-frequency estimate alone.

The new `uniform_critical_tests_of_linear_spacing` theorem is uniform over the complete critical Sobolev unit ball for one fixed direction. It therefore allows height-dependent tests within that fixed ball. A growing number of prime coordinates needs additional control of constants and thresholds.

For native passage observables, an implementation must also account for:

- the smoothing and critical-energy costs of nonsmooth high-dimensional observables;
- the clipped signed-frequency contribution and the rest of the signed-row estimate;
- the distinction between signed FMZ normalization/centering and native sample-law comparison, including the prime-power bias;
- the Brownian coupling and its rate on the growing number of rows;
- the subsequent Brownian/Airy law limit and whichever marginal or joint statement is actually requested.

This commit supplies none of those missing probability providers. It also does not alter the separate empty-limit result for the actual occupation operator's GUE-scale compressions.

## 5. Exact declaration locations

All five main declarations are in `RiemannResearch/Analysis/FMZLinearSpacing.lean`.

| Line | Declaration | Scope |
| --- | --- | --- |
| 22 | `RiemannResearch.Analysis.FMZEndpointArithmetic.inverseMass_of_linear_spacing` | Injective additive frequency, positive spacing constant, and a linear exponential floor imply the dimension-plus-two inverse-mass bound. |
| 83 | `RiemannResearch.Analysis.FMZQuantitativeEndpoint.distinct_prime_inverseMass_power_bound` | Unconditional fixed distinct-prime inverse-mass bound with exponent `d+2`. |
| 100 | `RiemannResearch.Analysis.FMZQuantitativeEndpoint.real_inverseMass_rank_bound_of_linear_spacing` | Rational-rank bound under the spacing floor, including exact relations. |
| 131 | `RiemannResearch.Analysis.FMZQuantitativeEndpoint.uniform_critical_tests_of_linear_spacing` | Uniform critical-ball convergence for a fixed direction under the spacing floor; no RH or Selberg premise. |
| 168 | `RiemannResearch.Analysis.FMZQuantitativeEndpoint.integer_base_inverseMass_rank_bound` | Unconditional fixed positive-integer-base bound with rational-rank exponent. |

The auxiliary declaration made public is `RiemannResearch.Analysis.FMZEndpointQuotient.linear_norm_bound`, at `RiemannResearch/Analysis/FMZEndpointQuotient.lean:71`.

## Publication wording

An accurate feed summary is: **Arithmetic packing bounds critical small-frequency mass at the rational-rank exponent. The proof exposes constants that could support the native growing prime dictionary; that growing-dictionary consumer and the full Brownian/Airy transfer are separate obligations.**

Attach the final integrated checkpoint's evidence when available. This note supplies source analysis, not an independent verification receipt.
