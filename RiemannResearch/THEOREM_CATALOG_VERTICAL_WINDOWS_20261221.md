# Vertical windows and multiplicity at zeta ordinates

Theorem catalog supplement, 21 December 2026. The target comes from Christian
Noack's Compact Orbit question about the strict vertical-window bound.
All declarations below live in `RiemannResearch.Analysis.VerticalWindows`.

## Established identities

In [VerticalWindowHistogram.lean](Analysis/VerticalWindowHistogram.lean),
$N(x)$ counts all positive zero occurrences through height $x$, including
analytic multiplicity. Write $m_y$ for the number of copies at ordinate $y$.
The convention on starts and ends matters.

$$
D_h(t)=N(t+h)-N(t),\qquad V_h(T)=\{t\in[0,T]: D_h(t)\ge2\}.
$$

The right end of the counting window can exceed $T$. The cutoff includes a
zero at $T$. Each copy at $y$ is counted on the half-open interval $[y-h,y)$.

* `delta_eq_card` counts precisely those labelled intervals containing a start.
* `eventually_fine` gives one small-width range for each fixed $T$.
  It handles the next zero after $T$, the left boundary and distinct-height gaps.
* `Fine.layer_eq` and `Fine.volume_layer` give the full occupancy histogram.
  For every predicate $P$ with $P(0)$ false, in the same range,

$$
|\{0\le t\le T:P(D_h(t))\}|=h\,\#\{0<y\le T:P(m_y)\}.
$$

In particular `volume_exact` yields $|V_h(T)|=h B(T)$ where $B(T)$ counts
distinct ordinates with $m_y\ge2$. A triple zero contributes one bad ordinate.
Under RH each ordinate identifies one root. Without RH, a reflected pair
also shares an ordinate. The numerical threshold is strict. One isolated
double zero already gives equality with $h$ when every other copy is isolated.
`bad_eq_zero_iff` and `Fine.lt_iff` make this integer test precise.

## A single width at each of unboundedly many heights

[VerticalWindowCofinality.lean](Analysis/VerticalWindowCofinality.lean)
proves the following facts without any Riemann hypothesis.

* `interval_subset` and `full_width_le` show that a repeated ordinate
  $h\le y\le T$ gives $[y-h,y)\subseteq V_h(T)$ for every such width.
  Other clusters cannot remove this contribution.
* `cluster` and `volume_unbounded` show that for fixed $d>0$, arbitrarily
  high intervals of length $d$ contain at least two copies. Otherwise
  telescoping would give $N(T)=O(T)$. Each such cluster contributes a length
  $d$ of starts to $V_{2d}$, and we can choose these intervals disjointly.
* `width_bounded` uses the dyadic Riemann–von Mangoldt lower estimate. Take
  $A\ge0$ such that $N(2u)-N(u)\ge2$ for $u\ge A$. If $2A\le h\le T$,
  every start $0\le t<h$ catches the dyadic block for $u=\max(A,t)$.
  Consequently $|V_h(T)|\ge h$.
* `width_forced` combines these two facts with monotonicity in the width
  and cutoff. For each $\varepsilon>0$, all sufficiently large $T$ force
  every successful $0<h\le T$ to satisfy $h<\varepsilon$.
* `eventually_cutoff_iff` identifies success at any one such width with
  criticality and simplicity through that very cutoff, for all large $T$.

Thus `one_width_iff` gives the exact equivalence

$$
\left[\forall A\ \exists T\ge A\ \exists h\in(0,T]:
    |V_h(T)|<h\right]
\iff
\left[\mathrm{RH}\ \land\ \text{all nontrivial zeta zeros are simple}\right].
$$

The restriction $h\le T$ is essential for this version. If $h>T\ge0$, even
the whole interval of starts has length less than $h$. In `cofinal_iff`,
the width is required to be arbitrarily small together with arbitrarily large
$T$. Conversely, global simplicity under RH gives the empty set at every fixed
cutoff for all sufficiently small widths. The all-cutoffs result includes
negative ordinates via the project's conjugation theorem.

## Quantitative bound and a finite certificate

[VerticalWindowBounds.lean](Analysis/VerticalWindowBounds.lean) uses the
number $S_0(T)$ of simple critical zeros. Let $s_y$ be the indicator that
one is present at $y$. By reflection, if $s_y=1$ and $m_y\ge2$, then
$m_y\ge3$. Hence `count_decomposition` has an explicit nonnegative remainder

$$
N(T)=2B(T)+S_0(T)+\sum_{0<y\le T}
\bigl(m_y-2\mathbf1_{m_y\ge2}-s_y\bigr).
$$

Using `Zeta23.ThmD.thmD₀_simple_mult_cumulative` from the Lean development of
[Alpöge and Furman, Theorem D](https://arxiv.org/abs/2608.13637),
`volume_upper` proves unconditionally, for each $\varepsilon>0$, all large
$T$ and all sufficiently small $h>0$ depending on $T$,

$$
|V_h(T)| < (1-\mathrm{GD}(1)+\varepsilon) N(T)h,\qquad
1-\mathrm{GD}(1)=\frac{\cot(1/\sqrt2)}{2\sqrt2}-\frac14
\approx0.16374964816029418.
$$

The Lean statement uses the exact constant. The decimal is explanatory.

**Explicit unconditional range.** For every $h>0$ and $T+h\le20.86$,
`finite_enclosure` confines bad starts to $(16.6-h,14.36)$. The project
proves that the first positive zero lies below $14.36$, at most one copy
occurs through $16.6$, and at most two through $20.86$. Hence
`finite_bound` and `finite_empty` give

$$
|V_h(T)|\le\max(h-2.24,0)<h,
\qquad V_h(T)=\varnothing\quad(0<h\le2.24).
$$

For $T\le22.467$, `empty_through_22467` gives a common sufficiently small
width range unconditionally via `PrimeRuns.simple_critical_through_22467_div_1000`.

**Conditional finite result.** `empty_through_224961` uses RH and the
rational-kernel theorem `GramTransport.simple_through_224961`. There is a
common range of small positive $h$ in which $V_h(T)$ is empty for every
$T\le22.4961$. No numerical library enters that proof.

## Conditional research reduction

* **Open.** Prove that successful widths $0<h\le T$ exist for unbounded
  cutoffs, using RH, GRH and ERH as allowed inputs. The equivalences do
  not supply these witnesses. GRH and ERH are unused in the results above.
* **Open.** Exclude even one multiple nontrivial zero under those assumptions.
  Even an estimate $B(T)=o(N(T))$ permits a fixed exceptional ordinate.

## Independent interval computation

`empty_of_spacing` is the Lean implication from pairwise spacing of labelled
copies up to $U$ to $V_h(T)=\varnothing$ whenever $0\le h$ and $T+h\le U$.
The following separate calculation checks the spacing premise numerically
at $U=12000$. It is external evidence. The Lean build imports none of it.

[FLINT's zero isolation routines](https://flintlib.org/doc/acb_dirichlet/zeta-zeros.html)
give 12,519 disjoint critical-line zero enclosures matching the total number
of occurrences. At 96 bits the least gap, between indices 6,709 and 6,710,
was enclosed by $0.037698497726140188376648\pm5.92\times10^{-25}$.
All gaps passed the strict rational comparison $3769849772614/10^{14}$.
This gives the finite test for $0<h\le0.03769849772614$ and $T+h\le12000$,
with the numerical premise checked outside Lean.

Reproduction with python-flint 0.9.0 follows.

```python
"""External audit of a sufficient condition for VerticalWindows.empty_of_spacing.

Run with python-flint 0.9.0. FLINT's Arb routines isolate zeros and
provide a separate total count with multiplicity. See
https://flintlib.org/doc/acb_dirichlet/zeta-zeros.html (zeros of the Riemann zeta function).
This is not a Lean proof or an input to the Lean build.
"""
from flint import acb, arb, ctx

def check():
    ctx.prec = 96
    end = 12000
    count = arb(end).zeta_nzeros().unique_fmpz()
    if count is None or count != 12519:
        raise ArithmeticError("inconclusive total count")
    print("cutoff", end, "count", count, flush=True)
    gap_bound = arb(3769849772614) / (10 ** 14)
    previous = None
    closest = None
    for start in range(1, int(count) + 1, 500):
        size = min(500, int(count) - start + 1)
        zeros = acb.zeta_zeros(start, size)
        if len(zeros) != size:
            raise ArithmeticError("incomplete zero block")
        for i, z in enumerate(zeros, start):
            if not (z.real == arb(1) / 2 and z.imag > 0 and z.imag < end):
                raise ArithmeticError(f"invalid zero {i}")
            if previous is not None:
                gap = z.imag - previous
                if not gap > gap_bound:
                    raise ArithmeticError(f"gap check failed at {i}: {gap}")
                if closest is None or gap < closest[0]:
                    closest = gap, i
                elif not gap > closest[0]:
                    raise ArithmeticError("ambiguous minimum gap")
            previous = z.imag
    print("minimum gap", closest[0], "ending at index", closest[1])
    print("all consecutive gaps exceed", gap_bound)

if __name__ == "__main__":
    check()
```
