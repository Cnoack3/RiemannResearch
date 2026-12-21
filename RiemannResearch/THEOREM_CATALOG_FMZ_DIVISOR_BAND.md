# FMZ proper-divisor cancellation

Namespace `RiemannResearch.Analysis.FMZArcMargin.Divisor`.
See [the band calculation](Analysis/FMZDivisorBand.md) for notation.

## Established

* [FMZDivisorPeel](Analysis/FMZDivisorPeel.lean) proves **low_exact**,
  **mixed_zero** and **low_range** for separated divisors.
  **sparse_support**, **part_limit**, **signedPart_limit** and **moving_peel**
  show that the selected contribution on actual shifted prime rows tends to zero,
  including the sum over any moving prefix of competing shifts. A diverging
  cutoff exists. No explicit rate is asserted.
* [FMZDivisorBand](Analysis/FMZDivisorBand.lean) proves **forced** even at
  repeated factors, **forced_band**, **band_range**, **band_prime_zero**,
  **credit_split**, **complementary_split**, **mask_exact**, **mask_error**,
  **centered_divisors** and **centered_error**. These are finite identities
  and inequalities. **positive_credit** is a numerical inequality for the
  proposed limit.

## Conditional research reductions

* **sum_estimates**, **from_shifts**, **band_limit**. Open in Lean —
  the four estimates for higher powers and the three short sums on the
  prime-divisor band. The paper proof uses Bombieri–Vinogradov, Goldston
  and Yıldırım's Lemma 2.1 and Mertens' first theorem.
* Open in Lean — replacing the truncated mask by the exact growing
  roughness restriction and proving invariance of the two weighted sums.
* **band_target**, **complement_to_minor**. Open — the lower bound on the
  remaining component. Open in Lean — the full signed transfer with
  vanishing error.
* **twins_of_threshold**. Open in Lean — the major limit for the chosen
  arcs. Open — frequent strict crossings of −0.73881. These are hypotheses,
  not conclusions of the counting implication.
