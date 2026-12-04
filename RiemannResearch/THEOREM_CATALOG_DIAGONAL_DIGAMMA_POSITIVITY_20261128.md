# Diagonal digamma positivity reduction (2026-11-28)

Source: `RiemannResearch/RH/CenteredMeanDigammaNegativeMass.lean`.

## Kernel-checked declarations

- `diagonalHeadNonnegative n` means
  `0 <= sectionCoordinate (n + 1) k` for every `1 <= k <= n`.
- `digammaDiagonalNegativeMass_eq_zero_iff n` proves that this finite sign
  condition is equivalent to exact vanishing of `digammaNegativeMassHead n n`.
- `riemannHypothesis_of_diagonalHeadNonnegative` proves that the condition for
  every `n` implies the repository's standard `RiemannHypothesis` predicate.

The declarations contain no `sorry`, `admit`, new axiom, or unsafe escape.
Their foundational audit reports only the inherited standard dependencies.

## Open arithmetic input

The repository does **not** prove

```lean
∀ n : ℕ, diagonalHeadNonnegative n
```

This universal finite sign theorem would settle RH through the original mean
ladder and its digamma recurrence. High-precision external computation found
the condition through `n = 50`, but that evidence is not imported as a Lean
proof. Global section positivity is false: at stage 11 the complete period
has a negative coordinate at `k = 9856`, outside the diagonal head.

## Physical cardinal coordinates

With \(N=n+1\) columns, the cardinal basis interpolates all sites through
\(N\). The diagonal hypothesis at stage \(n\) uses sites through \(n\).
In `RH/PhysicalCardinalSchur.lean`, `section_inverseGram` identifies the
normalized head, and `section_nonneg_iff` gives its coordinatewise Schur test.
`gram_digamma`, `source_log` and `source_crt` retain the complete Gram and mean.

In `RH/PhysicalCardinalThree.lean`, `gram12_lower` and `inverse12_negative`
give opposite strict signs at positions (1,2) in physical numbering for the
Gram and its inverse. `first_three_positive` establishes positivity of the
actual normalized section at sites 1, 2 and 3 for every solve of size at
least 3. `crt_pair_cancellation` gives a positively weighted total for two
oppositely signed Cramer contributions at period 12. Extending the Schur
source sign to every required site and stage remains open.

## Rational residue trials and reflected signs

`RH/ParetoResidueCeiling.lean` proves `trial_error_le_ceiling` for any
integer coefficient list, common positive denominator and positive ceiling
scale. The prefix is rounded termwise and the complete tail is bounded by
its exact Pareto mass. `rawValue_succ` evaluates the signed numerator by
subtracting the resets at conductors dividing the new physical site.

In `RH/ParetoResidueTrialCertificates.lean`, exact upper bounds on the
complete squared errors at ranks 4, 6 and 10 are respectively
449594431/10100000000, 219573299/6700000000 and 214092929/9100000000.
Projection optimality gives the fixed heads 4, 5 and 6 at all later ranks.
In `RH/PhysicalCardinalResidueTrials.lean`, `reflected_trial_norm` yields the stronger heads 5, 9 and 11
at the same ranks. For any legal trial with squared error at most C,
the reflected test at site k requires 1+f(k)>0 and
C < (1+f(k))²/[k(k+1)].

`RH/PhysicalCardinalResidueTrialTwelve.lean` gives a denominator-1000
rank-12 trial with complete error at most 21/1000. It proves strict positivity
through site 14 at every rank at least 12 and diagonal-head nonnegativity
through n = 14. `RH/PhysicalCardinalResidueTrialForty.lean` gives a
denominator-1000 rank-40 trial with complete error at most 547/40000.
`first_seventeen_positive_from_forty` proves strict positivity through site
17 at every rank at least 40, and `reflected_head_seventeen_exists` packages
the exact length-17 instance of the open cofinal-head input. Because this
witness uses 40 conductors, it does not settle the diagonal signs at ranks
15 through 17.

`RH/PhysicalCardinalResidueTrialFifty.lean` gives a denominator-10000
rank-50 trial with complete error at most 13/1000.
`first_twenty_positive_from_fifty` proves strict positivity through site 20
at every rank at least 50, and `reflected_head_twenty_exists` packages the
exact length-20 instance of the open cofinal-head input. This higher-rank
witness likewise does not settle the missing low-rank diagonal signs.

The [rank-50 proof](RH/PhysicalCardinalResidueTrialFifty.lean) combines the
separately checked block sums and shares one exact reflected-test proof
between the two public results. The trial, numerical bound and theorem
statements are unchanged.

The denominator-100000 rank-120 trial in
`RH/PhysicalCardinalResidueTrialHundredTwenty.lean` has complete error at
most 13/1000. `first_twenty_one_positive_from_hundredTwenty` proves strict
positivity through site 21 at every rank at least 120, and
`reflected_head_twenty_one_exists` packages the exact length-21 instance.
Its 80,000-site prefix is checked in eight independent kernel-reduced blocks.

The first omitted sites 6, 10, 12, 15, 18, 21 and 22 fail the corresponding
tests with the listed allowances. `reflected_block_budget` bounds the cost of
passing every test in a block. For the last s² sites of a head of length H,
with integer s ≥ 2, telescoping the Pareto weights gives
(s-1)² C (H-s²+1)(H+1) < 4s². Thus any sequence of growing heads
certified by one trial per head requires limsup H²C ≤ 4.

`riemannHypothesis_of_unbounded_reflected_heads` is conditional on the
existence of passing trials for every head length. This existence is open.
`diagonalHeadNonnegative_through_fourteen` proves the diagonal condition
for n ≤ 14 (rank n+1). The universal diagonal sign condition remains open.
