# Gaussian deletion at signed ordinates · 18 December 2026

Module `RiemannResearch.Analysis.GaussianDeletion`. All counts include the
analytic multiplicities of the actual nontrivial zeros. See §7 of
[Goldston–Lee–Schettler–Suriajaya](https://arxiv.org/abs/2503.15449)
for the convention on equal ordinates.

## Established finite and limiting results

* `reading_exact` subtracts one self-pair per signed label. The remainder is
  twice the weighted horizontal excess plus all pairs of distinct signed
  ordinates, including opposite signs.
* `separated_nonneg` and `repeated_floor` give a permanent lower bound
  $4g(x)^2$ from two labels at a positive ordinate $x$ and their negatives
  for nonnegative amplitudes. No spacing assumption enters.
* `separated_limit` and `reading_limit` send the precision to infinity
  at a fixed cutoff. Only ordered ties remain after removal of self-pairs.

* `scale_product` keeps the exact mixed-scale square remainder.
* `scale_recovery` proves that a bounded real discrepancy tends to zero
  if $f(T)-(2/5) f(T/5)+(1/7) f(T/7)$ tends to zero.

## Conditional research reduction

`absolute_iff` uses positive amplitudes tending to one at each fixed
ordinate and a constant $0<c<4$. The existence of readings below $c$ on
arbitrarily large cutoffs, each at some positive precision, is equivalent
to RH together with simplicity of every nontrivial zero.

**Open.** Prove this absolute inequality for the actual zeros. A density
estimate with error $o(N(T))$ does not supply it. The Gaussian prime-pair
estimate for PCC and the prime-to-zero transfer are separate analytic
questions outside the formalization.
