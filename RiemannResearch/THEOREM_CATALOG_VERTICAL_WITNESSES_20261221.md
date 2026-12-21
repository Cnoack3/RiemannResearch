# Certified vertical windows beyond the second ordinate

Theorem catalog supplement, 21 December 2026. Christian Noack's target is
a successful width at each of unboundedly many heights. This builds on
[the first vertical-window criterion](THEOREM_CATALOG_VERTICAL_WINDOWS_20261221.md).
Declarations are in `RiemannResearch.Analysis.VerticalWindows`, except for
the two exact numerical readings in `XiEvenGridCertificate`.

## Conditional research reduction and finite result

**Open.** Supply unbounded positive cutoffs $T$ with some $0<h\le T$
and $|V_h(T)|<h$, assuming RH, GRH and ERH. The existing `one_width_iff`
would then give global simplicity. The calculation here uses RH alone.

**Proved under RH.** For every $0<T\le 25.83$ such a width exists.
For $0<h\le0.3961$ and $T+h\le25.83$, the set $V_h(T)$ is empty. At the
endpoint $T=25.83$ the proof uses a sufficiently small right buffer.
This extends the earlier Lean cutoff $22.4961$ by $3.3339$.
The upper bound of three copies through $25.83$ does not assert that a
third copy has been located.

## Signed moments at actual zeros

[VerticalWindowMoments.lean](Analysis/VerticalWindowMoments.lean) uses

$$
D_{s,n}(x)=\prod_{j=0}^{n-1} (x+(s-1/2+2j)^2),\quad x=\gamma^2.
$$

The weights in `inv_hasSum`, `lin_hasSum` and `cubic_hasSum` are rational
functions of $x$. Their sums use the multiplicity of every nontrivial zero
and both signs of every ordinate. The corresponding divided differences
of real logarithmic derivatives of the completed xi function are computed
using the project's even-node prime enclosures. All bounds are exact in
Lean. Wolfram Language was used separately to check the coefficients,
sign intervals and endpoint comparisons.

* `den_secant` proves the secant inequality for $D$ by induction on
  the number of factors. Thus for $b\ge0$, checking $x-A\ge bD(x)$
  at both endpoints suffices throughout a band (`lin_band`).
* `band_count` sums a piecewise constant lower bound against actual copies.
  In [VerticalWindowCounts.lean](Analysis/VerticalWindowCounts.lean),
  `nested` retains the extra contribution of any copies already located in
  an inner interval.

The two new exact computations are separated by reading.

1. [XiCubicSecondReading.lean](Analysis/XiCubicSecondReading.lean)
   proves `cubic_negative`. The 44 nodes start at $s=20$. The numerator is

$$
(x-14.12^2)(x-14.36^2)(x-22.1^2).
$$

The 28-node bound excludes $|\gamma|\le14.12$. A negative sum requires
a negative term, so `second_ordinate` produces $14.36<\gamma<22.1$.
The first zero is already known to be below $14.36$.

2. [XiThirdUpperReading.lean](Analysis/XiThirdUpperReading.lean)
   proves `linear_upper` for $K(x)=(x-14.12^2)/D_{44,32}(x)$.
   Its total is strictly below $M=58197/10^{122}$. One copy at positive
   height and its negative partner pay at least the following fractions
   of $M$.

| Positive height | Guaranteed fraction |
|---|---:|
| $(16.6,22.1]$ | $4788/10000$ |
| $(22.1,25.83]$ | $2609/10000$ |

There is at least one inner copy. Four copies through $25.83$ would
require at least three above $16.6$, as the prefix ending at $16.6$ has
only one. Their combined charge is at least
$(4788+2\cdot2609)/10000=5003/5000>1$.
This proves `at_most_three`.

## From three counts to one width

For the middle count there are two alternatives. A zero through $14.128$
uses enough of the 28-node total to leave room for at most one further
copy through $22.4961$. Otherwise the existing signed 56-node reading
is nonnegative at every zero. The secant inequality supplies a common
lower charge on $(16.6,22.4961]$ for each copy, including when two
copies lie at different heights. Thus `count_second` gives

$$
N(22.1)=N(22.4961)=2.
$$

[VerticalWindowWitness.lean](Analysis/VerticalWindowWitness.lean)
combines the counts in `three_brackets`. Only these brackets can contain
positive ordinates through the final height, with at most one copy per row.

| Interval | Number of copies |
|---|---:|
| $(14.12,14.36]$ | 1 |
| $(16.6,22.1]$ | 1 |
| $(22.4961,25.83]$ | 0 or 1 |

The smaller separating distance is $22.4961-22.1=0.3961$. In particular
$T=25.82$, $h=0.01$ is an explicit witness since $T+h=25.83$.
`empty_through_2583` handles explicit widths. `empty_full_cutoff`
handles a window reaching beyond $25.83$ by discreteness of the zeros.
`positive_width` and `simple_through_2583` give the finite conclusion.

## Arbitrarily high local blocks

[VerticalWindowRuns.lean](Analysis/VerticalWindowRuns.lean) proves
`five_local` under RH. For every real $A$ there are $A<u<v$ such that
$(u,v]$ contains at least five distinct positive ordinates, and

$$
V_h(v)\cap[u,v]=\varnothing
\quad\text{for all sufficiently small }h>0.
$$

The declaration `LocalBlock.simple` proves that every zero in that interval is simple. The restriction on the starts
matters. A fixed double zero below $u$ can still obstruct the full scan.

Let $D=N_d(T)$ count distinct roots and $B$ count repeated ordinates.
Under RH, $B+D\le N(T)$. Remove the repeated ordinates and the ones
through $A$. Place each remaining site in a group by the number of bad
sites strictly below it. There are at most $B+1$ groups. There cannot be
a repeated ordinate between two sites of the same group.
The pigeonhole estimate in `local_of_count` guarantees $k$ sites in a
single such interval if

$$
(k+1)D>kN(T)+N_d(A)+k.
$$

Consequently a cumulative distinct proportion strictly greater than
$k/(k+1)$ suffices. In particular the formalized Montgomery–Taylor
constant clears $5/6$. The proof of this strict comparison uses
$\sin x\ge x-x^3/6$ with $x=1/\sqrt 2$.
The source of the cumulative estimate is the imported proof of Theorem D
in [Alpöge–Furman](https://arxiv.org/abs/2608.13637). Historical context
for the multiplicity estimate is [Montgomery's 1973 paper, Corollary 2](https://public.websites.umich.edu/~hlm/paircor1.pdf).

## External Lean proofs and remaining obligations

The following specializations are conditional transfers. The external
records report replay in Lean and nanoda. Their developments are separate
from this repository.

* **Open locally.** Supply the distinct proportion
  $34302470793/40000000000$ using
  [Sofia de la Cerda's record](https://www.riemannzeta.fun/submissions/distinct-shared-gram-k24-r146-v2)
  and its [Lean source](https://github.com/josusanmartin/riemann/blob/894a360737011dfd2da0af62607e9d673dc302b7/submissions/distinct-shared-gram-k24-r146-v2/proof/Solution.lean).
  Since $7c-6=0.002932388775>0$, `six_of_record` gives six sites.
* **Open locally.** Supply the simple proportion
  $7151235688052/10^{13}$ from
  [N Thomson's record](https://www.riemannzeta.fun/submissions/sharp-dyads-ii-d24-simple)
  and its [Lean source](https://github.com/josusanmartin/riemann/blob/61a2941de2131abe414107c98bf5b02b2fda7990/submissions/sharp-dyads-ii-d24-simple/proof/Solution.lean).
  `volume_of_simple_record` yields
  $|V_h(T)|<(0.1424382155974+\varepsilon)N(T)h$ for every fixed
  $\varepsilon>0$, all sufficiently large $T$, and all sufficiently
  small positive $h$ at each such $T$.

The local results and the two external proportion transfers leave the
unbounded prefix problem open. A proof by the finite method needs new
lower and upper readings that continue to separate all successive
brackets with positive gaps at unbounded cutoffs.

## Starting from a published computation

[VerticalWindowShells.lean](Analysis/VerticalWindowShells.lean) gives a
second route to the same global target. For $U_n=2^n H$ require just one
width $0<h_n\le U_n$ on each shell with

$$
|V_{h_n}(2U_n)\cap[U_n-h_n,2U_n]|<h_n.
$$

The margin below $U_n$ retains the entire interval of starts of length
$h_n$ contributed by any multiple zero in $[U_n,2U_n]$. The widths need
not agree between shells. With a simple prefix through $H$, `tail_iff`
shows under RH that these tests are equivalent to the original unbounded
prefix criterion.

* **Proved under RH.** The base $H=25.83$ is supplied by the rational
  readings in this commit.
* **External finite input.** [Platt and Trudgian (2021)](https://doi.org/10.1112/blms.12460)
  report criticality and simplicity through $H=3\cdot10^{12}$.
  `published_range` transfers their finding into an empty-window theorem
  with a common sufficiently small width range. The calculation itself is
  an explicit hypothesis, `PlattTrudgianInput`, and is open locally.
* **Open.** Establish the inequalities on every dyadic shell above either
  base. In the published version the first interval runs from
  $3\cdot10^{12}$ to $6\cdot10^{12}$. A successful local block somewhere
  in each shell would still leave the rest of that shell unchecked.
